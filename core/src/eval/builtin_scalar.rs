// SPDX-License-Identifier: Apache-2.0
use super::{
    Diagnostic, EvaluationFailure, EvaluationResult, NUMERIC_CAUSE, Number, Span, Value,
    builtin_binding::{NumericArity, check_numeric_arguments},
    numeric::integer_argument,
    semantic_stop,
};
use crate::{number::WideSlots, syntax::ScalarBuiltin};
use feelite_decnum::{
    fixed_division::{CompactDivisionError, CompactDivisionKind, divide_fixed},
    fixed_modulo::{FixedModuloError, decimal_modulo},
    quantize::{RoundingMode, quantize_fixed},
};

const MIN_QUANTIZE_SCALE: i64 = -6111;
const MAX_QUANTIZE_SCALE: i64 = 6176;

#[derive(Clone, Copy)]
enum ParityTest {
    Odd,
    Even,
}

#[derive(Clone, Copy)]
enum ScalarOperation {
    Round(RoundingMode),
    Abs,
    Parity(ParityTest),
    Modulo,
    Divide,
    DivideRounded,
}

fn operation(builtin: ScalarBuiltin) -> ScalarOperation {
    use ScalarBuiltin as B;
    use ScalarOperation::{Abs, Divide, DivideRounded, Modulo, Parity, Round};
    match builtin {
        B::Decimal => Round(RoundingMode::HalfEven),
        B::RoundHalfUp => Round(RoundingMode::HalfUp),
        B::RoundHalfDown => Round(RoundingMode::HalfDown),
        B::RoundUp => Round(RoundingMode::AwayFromZero),
        B::RoundDown => Round(RoundingMode::TowardZero),
        B::Floor => Round(RoundingMode::Floor),
        B::Ceiling => Round(RoundingMode::Ceil),
        B::Abs => Abs,
        B::Odd => Parity(ParityTest::Odd),
        B::Even => Parity(ParityTest::Even),
        B::Modulo => Modulo,
        B::Div => Divide,
        B::Divround => DivideRounded,
    }
}

fn issue(span: Span, name: &str, code: &'static str, message: &str) -> EvaluationFailure {
    semantic_stop(
        Diagnostic::new(span, code, message)
            .at_operation(name)
            .with_cause(NUMERIC_CAUSE),
    )
}

const INVALID_DECIMAL_MESSAGE: &str = "the numeric operation has no valid decimal result";

pub(super) fn evaluate(
    slots: &mut WideSlots,
    scale: feelite_decnum::DecimalScale,
    builtin: ScalarBuiltin,
    name: &str,
    values: &[Value],
    span: Span,
) -> EvaluationResult<Value> {
    use ScalarOperation::{Abs, Divide, DivideRounded, Modulo, Parity, Round};
    let operation = operation(builtin);
    use NumericArity::{One, OneOrTwo, Two};
    let arity = match operation {
        Round(RoundingMode::HalfEven) | Divide | DivideRounded | Modulo => Two,
        Round(_) => OneOrTwo,
        Abs | Parity(_) => One,
    };
    check_numeric_arguments(span, name, arity, values)?;
    let integer_scale = match (operation, values) {
        (Round(_), [_, scale]) => integer_argument(span, name, scale),
        _ => Ok(None),
    }?;
    match (operation, values) {
        (Round(mode), [Value::Number(a)]) | (Round(mode), [Value::Number(a), Value::Number(_)]) => {
            let target = quantize_target(span, name, values.len() == 2, integer_scale)?;

            round(slots, span, name, mode, a, target).map(Value::Number)
        }
        (Abs, [Value::Number(a)]) => Ok(Value::Number(a.absolute(slots))),
        (Parity(test), [Value::Number(a)]) => parity(span, test, name, a).map(Value::Boolean),
        (Modulo, [Value::Number(a), Value::Number(b)]) => {
            modulo(slots, span, name, a, b).map(Value::Number)
        }
        (Divide | DivideRounded, [Value::Number(a), Value::Number(b)]) => {
            let kind = if matches!(operation, Divide) {
                CompactDivisionKind::Exact
            } else {
                CompactDivisionKind::HalfEven(scale)
            };
            fixed_division(slots, span, name, [a, b], kind).map(Value::Number)
        }
        _ => Err(issue(
            span,
            name,
            "INVALID_ARGUMENT",
            "this numeric argument does not accept null",
        )),
    }
}

fn quantize_target(
    span: Span,
    name: &str,
    explicit: bool,
    scale: Option<i64>,
) -> EvaluationResult<i64> {
    if !explicit {
        return Ok(0);
    }
    scale
        .filter(|value| (MIN_QUANTIZE_SCALE..=MAX_QUANTIZE_SCALE).contains(value))
        .map(|value| -value)
        .ok_or_else(|| {
            issue(
                span,
                name,
                "INVALID_ARGUMENT",
                "scale must be between -6111 and 6176",
            )
        })
}

fn round(
    slots: &mut WideSlots,
    span: Span,
    name: &str,
    mode: RoundingMode,
    input: &Number,
    target: i64,
) -> EvaluationResult<Number> {
    let result = quantize_fixed(input.exact_operand_ref(), target, mode);
    super::numeric::store_exact(slots, span, name, result)
}

fn parity(span: Span, test: ParityTest, name: &str, input: &Number) -> EvaluationResult<bool> {
    use feelite_decnum::fixed_index::{IntegerParity, integer_parity};

    match (integer_parity(input.exact_operand_ref()), test) {
        (IntegerParity::Odd, ParityTest::Odd) | (IntegerParity::Even, ParityTest::Even) => Ok(true),
        (IntegerParity::Even, ParityTest::Odd) | (IntegerParity::Odd, ParityTest::Even) => {
            Ok(false)
        }
        (IntegerParity::Fractional, _) => Err(issue(
            span,
            name,
            "INVALID_ARGUMENT",
            "parity is defined only for exact integers",
        )),
    }
}

fn modulo(
    slots: &mut WideSlots,
    span: Span,
    name: &str,
    a: &Number,
    b: &Number,
) -> EvaluationResult<Number> {
    let result = decimal_modulo(a.exact_operand_ref(), b.exact_operand_ref());
    let number = result.map_err(|error| match error {
        FixedModuloError::DivisionByZero => modulo_zero_divisor(span, name),
        FixedModuloError::CoefficientOverflow => super::numeric::range_overflow(span, name),
    })?;
    super::numeric::store_exact(slots, span, name, number)
}

fn modulo_zero_divisor(span: Span, name: &str) -> EvaluationFailure {
    issue(
        span,
        name,
        "DIVISION_BY_ZERO",
        "modulo is undefined for a zero divisor",
    )
}

fn zero_divisor(span: Span, name: &str) -> EvaluationFailure {
    issue(
        span,
        name,
        "DIVISION_BY_ZERO",
        "a zero divisor has no quotient",
    )
}

pub(super) fn fixed_division(
    slots: &mut WideSlots,
    span: Span,
    operation: &str,
    [a, b]: [&Number; 2],
    kind: CompactDivisionKind,
) -> EvaluationResult<Number> {
    let result =
        divide_fixed(a.exact_operand_ref(), b.exact_operand_ref(), kind).map_err(|error| {
            match error {
                CompactDivisionError::ZeroDivisor => zero_divisor(span, operation),
                CompactDivisionError::Unrepresentable => {
                    super::numeric::range_overflow(span, operation)
                }
                CompactDivisionError::NonTerminating => {
                    issue(span, operation, "INVALID_NUMBER", INVALID_DECIMAL_MESSAGE)
                }
            }
        })?;
    super::numeric::store_exact(slots, span, operation, result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::tests::FailureDiagnostic as _;

    const SITE: Span = Span {
        start: 0,
        end: 5,
        line: 1,
        column: 1,
    };

    fn n(text: &str) -> Value {
        let number = crate::number::literal::parse(text, crate::number::literal::TextStyle::Bare)
            .unwrap_or_else(|_| panic!("valid numeric test literal"));
        Value::Number(number)
    }

    #[test]
    fn modulo_preserves_values_and_zero_divisor_diagnostic() {
        use crate::{EvaluationOutcome, compile};
        for (expression, expected) in [
            ("modulo(99999999999999999999999999999999999998, 3)", "2"),
            ("modulo(0, 3)", "0"),
        ] {
            let value = compile(expression).unwrap().evaluate_value().unwrap();
            assert_eq!(
                value.as_number().unwrap().to_decimal_text().unwrap(),
                expected
            );
        }
        assert!(matches!(
            compile("modulo(99999999999999999999999999999999999998, 0)").unwrap().evaluate(),
            Ok(EvaluationOutcome::NullWithError(d))
                if d.code == "DIVISION_BY_ZERO" && d.operation.as_ref() == "modulo"
        ));
    }

    #[test]
    fn finite_divround_keeps_wide_values_and_rounds_half_even() {
        let env = crate::Environment::from_declarations_with_division(
            [],
            crate::DivisionMode::DivRound,
            0,
        )
        .unwrap();
        // (10^38 - 1) / 2 rounds from a tie to the even integer 5 * 10^37.
        let zeros = "0".repeat(37);
        for (source, expected) in [
            (
                format!("divround({},2)", "9".repeat(38)),
                format!("5{zeros}"),
            ),
            (format!("divround((1.{zeros}*3.{zeros}),1)"), "3".to_owned()),
        ] {
            let program = env.compile(&source).unwrap();
            crate::internal_numeric_tests::evaluation_outcomes::assert_value(
                &program,
                None,
                |value| {
                    assert_eq!(
                        value.as_number().unwrap().to_decimal_text().unwrap(),
                        expected,
                        "{source}"
                    );
                },
            );
        }
    }

    #[test]
    fn explicit_round_preserves_inline_and_wide_values() {
        // Both coefficients represent three; the second occupies four limbs.
        for text in ["3".to_owned(), format!("3.{}", "0".repeat(74))] {
            let value = crate::plain_decimal_expectations::internal_decimal(&text);
            let result = round(
                &mut WideSlots::default(),
                SITE,
                "round up",
                RoundingMode::AwayFromZero,
                value.as_number().unwrap(),
                0,
            )
            .unwrap_or_else(|error| panic!("{}", error.into_diagnostic()));
            assert_eq!(result.to_decimal_text().unwrap(), "3");
        }
    }

    #[test]
    fn explicit_round_preserves_the_independent_decimal_result() {
        for kept in [40, 60] {
            let value = crate::plain_decimal_expectations::internal_decimal(&format!(
                "0.{}055",
                "1".repeat(kept - 1)
            ));
            let result = round(
                &mut WideSlots::default(),
                SITE,
                "decimal",
                RoundingMode::HalfEven,
                value.as_number().unwrap(),
                quantize_target(SITE, "decimal", true, Some(kept as i64))
                    .unwrap_or_else(|error| panic!("{}", error.into_diagnostic())),
            )
            .unwrap_or_else(|error| panic!("{}", error.into_diagnostic()));
            assert_eq!(
                crate::plain_decimal_expectations::raw_numeric_text(&result),
                format!("0.{}", "1".repeat(kept))
            );
        }
    }

    // Parity requires an exact integer regardless of its representation or sign.
    #[test]
    fn fixed_parity_keeps_integrality_and_large_values() {
        for (source, expected) in [
            (
                "odd(((3.00 * 1.00000000000000000000) * 1.00000000000000000000) * 1.00000000000000000000)",
                Some(true),
            ),
            (
                "even(((3.00 * 1.00000000000000000000) * 1.00000000000000000000) * 1.00000000000000000000)",
                Some(false),
            ),
            ("even(10 ** 37)", Some(true)),
            ("odd(-11111111111111111111111111111111111111)", Some(true)),
            // Integer parity is determined by the units digit, regardless of width or sign.
            ("odd(11111111111111111111111111111111111)", Some(true)),
            ("even(-10000000000000000000000000000000000)", Some(true)),
            ("even(0.00)", Some(true)),
            ("odd(1.50)", None),
            ("even(-1.5)", None),
        ] {
            let result = crate::compile(source).unwrap().evaluate_value();
            match expected {
                Some(expected) => assert!(
                    matches!(result, Ok(Value::Boolean(value)) if value == expected),
                    "{source}: {result:?}"
                ),
                None => assert!(
                    matches!(&result, Err(crate::ValueEvaluationError::Diagnostic(d)) if d.code == "INVALID_ARGUMENT"),
                    "{source}: {result:?}"
                ),
            }
        }
    }
    #[test]
    fn fixed_parity_accepts_integer_cohorts() {
        for text in ["3.00", "0", "11111111111111111111111111111111111111"] {
            let value = n(text);
            assert!(parity(SITE, ParityTest::Odd, "odd", value.as_number().unwrap()).is_ok());
        }
    }
}

#[cfg(test)]
#[test]
fn pure_scalar_kernels_keep_values_and_zero_divisor_errors() {
    use super::tests::FailureDiagnostic as _;
    let span = super::tests::source_span("0");
    let eleven = Number::from_i64(11);
    let three = Number::from_i64(3);
    let zero = Number::from_i64(0);
    assert_eq!(
        Number::from_i64(-11)
            .absolute(&mut WideSlots::default())
            .compare(&eleven),
        0
    );
    assert_eq!(
        modulo(&mut WideSlots::default(), span, "modulo", &eleven, &three)
            .unwrap_or_else(|e| panic!("{}", e.into_diagnostic()))
            .compare(&Number::from_i64(2)),
        0
    );
    assert_eq!(
        modulo(&mut WideSlots::default(), span, "modulo", &eleven, &zero)
            .unwrap_err()
            .into_diagnostic()
            .code,
        "DIVISION_BY_ZERO"
    );
    let eight = Number::from_i64(8);
    let two = Number::from_i64(2);
    for kind in [
        CompactDivisionKind::Exact,
        CompactDivisionKind::HalfEven(feelite_decnum::DecimalScale::DEFAULT),
    ] {
        let value = fixed_division(&mut WideSlots::default(), span, "div", [&eight, &two], kind)
            .unwrap_or_else(|e| panic!("{}", e.into_diagnostic()));
        assert_eq!(value.compare(&Number::from_i64(4)), 0);
        assert_eq!(
            fixed_division(
                &mut WideSlots::default(),
                span,
                "div",
                [&eight, &zero],
                kind
            )
            .unwrap_err()
            .into_diagnostic()
            .code,
            "DIVISION_BY_ZERO"
        );
    }
}
