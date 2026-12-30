// SPDX-License-Identifier: Apache-2.0
use super::failure::EvaluationFailure;
use super::failure::EvaluationResult;
use super::failure::semantic_stop;
use crate::Diagnostic;
use crate::Number;
use crate::Span;
use crate::number::WideSlots;
use feelite_decnum::fixed_index::{FixedI64, fixed_i64};
use feelite_decnum::{
    DecimalScale,
    fixed_division::CompactDivisionKind,
    fixed_exact::{ExactDecimal, FixedExactDecimal, FixedExactOperation, exact_arithmetic},
    positive_decimal::PositiveDecimal,
    rounded_power::{
        PowerExponent, PowerPrecision, PowerWorkspace, RoundedPower, integer_power_stage_bound,
        narrow_positive_integer_power,
    },
};

pub(super) const NUMERIC_CAUSE: &str = "DMN-1.6/numeric-semantics";

/// Check a selector's fixed-width integer domain before evaluating its body.
pub(super) fn integer_argument(
    span: Span,
    name: &str,
    value: &crate::Value,
) -> EvaluationResult<Option<i64>> {
    let crate::Value::Number(number) = value else {
        return Ok(None);
    };
    match fixed_i64(number.exact_operand_ref()) {
        FixedI64::Integer(value) => Ok(Some(value)),
        FixedI64::Range => Ok(None),
        FixedI64::Fractional => Err(EvaluationFailure::SubsetStop(
            Diagnostic::new(
                span,
                "SUBSET_UNSUPPORTED",
                "this subset does not convert fractional arguments to integers",
            )
            .at_operation(name),
        )),
    }
}

#[derive(Debug, PartialEq, Eq)]
enum PowerDomainError {
    InvalidExponent,
    ZeroNegative,
    ZeroZero,
}

fn power_issue(span: Span, code: &'static str, message: &str) -> Diagnostic {
    Diagnostic::new(span, code, message)
        .at_operation("**")
        .with_cause(NUMERIC_CAUSE)
}

impl PowerDomainError {
    fn failure(self, span: Span) -> EvaluationFailure {
        let (code, message) = match self {
            Self::InvalidExponent => (
                "INVALID_ARGUMENT",
                "power requires an integer exponent in [-999999999, 999999999]",
            ),
            Self::ZeroNegative => (
                "DIVISION_BY_ZERO",
                "a negative power of zero would divide by zero",
            ),
            Self::ZeroZero => {
                return EvaluationFailure::SubsetStop(
                    Diagnostic::new(
                        span,
                        "SUBSET_UNSUPPORTED",
                        "this subset leaves the value of 0**0 undefined",
                    )
                    .at_operation("**"),
                );
            }
        };
        semantic_stop(power_issue(span, code, message))
    }
}

#[derive(Clone, Copy)]
enum IntegerExponent {
    Zero,
    Nonzero {
        magnitude: PowerExponent,
        inverse: bool,
    },
}

fn integer_power_exponent(exponent: &Number) -> Result<IntegerExponent, PowerDomainError> {
    match fixed_i64(exponent.exact_operand_ref()) {
        FixedI64::Integer(0) => Ok(IntegerExponent::Zero),
        FixedI64::Integer(value) => {
            let magnitude = u32::try_from(value.unsigned_abs())
                .ok()
                .and_then(PowerExponent::new)
                .ok_or(PowerDomainError::InvalidExponent)?;
            Ok(IntegerExponent::Nonzero {
                magnitude,
                inverse: value < 0,
            })
        }
        FixedI64::Fractional | FixedI64::Range => Err(PowerDomainError::InvalidExponent),
    }
}

#[derive(Clone, Copy)]
pub(super) struct PowerOperands {
    base: PositiveDecimal,
    power: PowerExponent,
    scale: DecimalScale,
    inverse: bool,
    negative: bool,
}

impl PowerOperands {
    pub(super) fn stage_bound(self, precision: PowerPrecision) -> (usize, u128) {
        integer_power_stage_bound(self.base, self.power, self.inverse, precision)
    }
}

pub(super) enum PowerStage {
    Complete(Number),
    Refine,
}

pub(super) fn finish_integer_power(
    slots: &mut WideSlots,
    span: Span,
    request: PowerOperands,
    precision: PowerPrecision,
) -> EvaluationResult<PowerStage> {
    let mut workspace = PowerWorkspace::new(precision);
    let result = feelite_decnum::rounded_power::fixed_integer_power_stage(
        request.base,
        request.power,
        request.scale,
        request.inverse,
        &mut workspace,
    );
    let value = match result {
        RoundedPower::Value(coefficient, exponent) => {
            Number::from_fixed(slots, coefficient, exponent, request.negative)
        }
        RoundedPower::Overflow => return Err(range_overflow(span, "**")),
        RoundedPower::NeedsMorePrecision => return Ok(PowerStage::Refine),
    };
    Ok(PowerStage::Complete(value))
}

pub(super) enum PowerRequest {
    Ready(Option<Number>),
    Certify(PowerOperands),
}

pub(super) fn prepare_power(
    slots: &mut WideSlots,
    span: Span,
    base: Option<&Number>,
    exponent: Option<&Number>,
    scale: DecimalScale,
) -> EvaluationResult<PowerRequest> {
    let Some(exponent) = exponent else {
        return Ok(PowerRequest::Ready(None));
    };
    let exponent = integer_power_exponent(exponent).map_err(|error| error.failure(span))?;
    let Some(base) = base else {
        return Ok(PowerRequest::Ready(None));
    };
    let (power, inverse) = match exponent {
        IntegerExponent::Zero if base.exact_operand_ref().is_zero() => {
            return Err(PowerDomainError::ZeroZero.failure(span));
        }
        IntegerExponent::Zero => return Ok(PowerRequest::Ready(Some(Number::from_u64(1)))),
        IntegerExponent::Nonzero { magnitude, inverse } => (magnitude, inverse),
    };
    if !inverse
        && let Some(exact) = narrow_positive_integer_power(base.exact_operand_ref(), power, scale)
    {
        return match exact {
            Ok(value) => {
                let number = store_exact(slots, span, "**", ExactDecimal::Narrow(value))?;
                Ok(PowerRequest::Ready(Some(number)))
            }
            Err(_) => Err(range_overflow(span, "**")),
        };
    }
    let operand = base.exact_operand();
    let Some(base) = PositiveDecimal::magnitude(operand) else {
        return if inverse {
            Err(PowerDomainError::ZeroNegative.failure(span))
        } else {
            Ok(PowerRequest::Ready(Some(Number::from_u64(0))))
        };
    };
    Ok(PowerRequest::Certify(PowerOperands {
        base,
        power,
        scale,
        inverse,
        negative: operand.negative && power.get() & 1 != 0,
    }))
}

pub(super) fn division_kind(mode: crate::DivisionMode, scale: DecimalScale) -> CompactDivisionKind {
    match mode {
        crate::DivisionMode::Div => CompactDivisionKind::Exact,
        crate::DivisionMode::DivRound => CompactDivisionKind::HalfEven(scale),
        crate::DivisionMode::Floor => CompactDivisionKind::Floor,
        crate::DivisionMode::Ceil => CompactDivisionKind::Ceil,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Arithmetic {
    Plus,
    Minus,
    Multiply,
    Divide(CompactDivisionKind),
}

impl Arithmetic {
    pub(super) fn text(self) -> &'static str {
        match self {
            Self::Plus => "+",
            Self::Minus => "-",
            Self::Multiply => "*",
            Self::Divide(_) => "/",
        }
    }
}

pub(super) fn arithmetic(
    slots: &mut WideSlots,
    span: Span,
    op: Arithmetic,
    a: &Number,
    b: &Number,
) -> EvaluationResult<Number> {
    use FixedExactOperation::{Add, Multiply, Subtract};
    match op {
        Arithmetic::Plus => fixed_stored_operation(slots, span, op.text(), Add, a, b),
        Arithmetic::Minus => fixed_stored_operation(slots, span, op.text(), Subtract, a, b),
        Arithmetic::Multiply => fixed_stored_operation(slots, span, op.text(), Multiply, a, b),
        Arithmetic::Divide(kind) => {
            super::builtin_scalar::fixed_division(slots, span, op.text(), [a, b], kind)
        }
    }
}

#[cold]
pub(super) fn range_overflow(span: Span, operation: &str) -> EvaluationFailure {
    semantic_stop(
        Diagnostic::new(
            span,
            "NUMBER_OVERFLOW",
            crate::number::NUMERIC_RANGE_MESSAGE,
        )
        .at_operation(operation)
        .with_cause(NUMERIC_CAUSE),
    )
}

pub(super) fn store(
    slots: &mut WideSlots,
    span: Span,
    operation: &str,
    value: FixedExactDecimal,
) -> EvaluationResult<Number> {
    match crate::number::decimal_text::stored_number(value) {
        Some(storage) => Ok(storage.place(slots)),
        None => Err(range_overflow(span, operation)),
    }
}

#[inline]
pub(super) fn store_exact(
    slots: &mut WideSlots,
    span: Span,
    operation: &str,
    value: ExactDecimal,
) -> EvaluationResult<Number> {
    let storage = match value {
        ExactDecimal::Narrow(numeric) => crate::number::decimal_text::stored_narrow_number(numeric),
        ExactDecimal::Wide(numeric) => crate::number::decimal_text::stored_number(numeric),
    }
    .ok_or_else(|| range_overflow(span, operation))?;
    Ok(storage.place(slots))
}

pub(super) fn fixed_stored_operation(
    slots: &mut WideSlots,
    span: Span,
    operation: &str,
    op: FixedExactOperation,
    a: &Number,
    b: &Number,
) -> EvaluationResult<Number> {
    let result = exact_arithmetic(op, a.exact_operand_ref(), b.exact_operand_ref())
        .map_err(|_| range_overflow(span, operation))?;
    store_exact(slots, span, operation, result)
}

#[cfg(test)]
#[test]
fn fixed_multiplication_preserves_value_across_normalization() {
    use feelite_decnum::Uint256;
    let from_words = |hi, lo, exponent, negative| {
        Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            Uint256([lo, hi, 0, 0]),
            exponent,
            negative,
        )
    };

    let span = Span {
        start: 0,
        end: 1,
        line: 1,
        column: 1,
    };
    let exponent = 0;
    let three = from_words(5, 7766279631452241920, exponent, false);
    let four = from_words(5421010862427522170, 687399551400673279, exponent, false);
    // Independently squared integers: (10^20)^2 and (10^38-1)^2.
    for (operand, expected) in [
        (&three, "10000000000000000000000000000000000000000"),
        (
            &four,
            "9999999999999999999999999999999999999800000000000000000000000000000000000001",
        ),
    ] {
        let actual = fixed_stored_operation(
            &mut WideSlots::default(),
            span,
            "*",
            FixedExactOperation::Multiply,
            operand,
            operand,
        )
        .map_err(crate::eval::tests::FailureDiagnostic::into_diagnostic)
        .unwrap();
        let expected = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            Uint256(crate::plain_decimal_expectations::coefficient_words(
                expected.bytes(),
            )),
            0,
            false,
        );
        assert_eq!(actual.compare(&expected), 0);
    }
}

#[cfg(test)]
#[test]
fn boundary_u128_coefficients_cancel_to_one() {
    use feelite_decnum::Uint256;
    let from_words = |hi, lo, exponent, negative| {
        Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            Uint256([lo, hi, 0, 0]),
            exponent,
            negative,
        )
    };

    let span = Span {
        start: 0,
        end: 1,
        line: 1,
        column: 1,
    };
    for value in [10u128.pow(38), 10u128.pow(38) + 1, u128::MAX] {
        let previous = value - 1;
        let a = from_words((value >> 64) as u64, value as u64, 0, false);
        let b = from_words((previous >> 64) as u64, previous as u64, 0, false);

        let result = fixed_stored_operation(
            &mut WideSlots::default(),
            span,
            "-",
            FixedExactOperation::Subtract,
            &a,
            &b,
        )
        .map_err(crate::eval::tests::FailureDiagnostic::into_diagnostic)
        .unwrap();
        assert_eq!(result.compare(&Number::from_i64(1)), 0);
    }
}

#[cfg(test)]
#[test]
fn exact_alignment_subtraction_preserves_the_lowest_public_quantum() {
    use feelite_decnum::Uint256;
    let from_words = |hi, lo, exponent, negative| {
        Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            Uint256([lo, hi, 0, 0]),
            exponent,
            negative,
        )
    };

    let span = Span {
        start: 0,
        end: 1,
        line: 1,
        column: 1,
    };
    let left = from_words(0, 1, 0, false);
    let right = from_words(5421010862427522170, 687399551400673279, -38, false);

    let n = fixed_stored_operation(
        &mut WideSlots::default(),
        span,
        "-",
        FixedExactOperation::Subtract,
        &left,
        &right,
    )
    .map_err(crate::eval::tests::FailureDiagnostic::into_diagnostic)
    .unwrap();
    assert_eq!(n.compare(&from_words(0, 1, -38, false)), 0);
}

#[cfg(test)]
// the exact aligned sum or difference needs more than 256 normalized
// coefficient bits.
#[test]
fn add_sub_reject_out_of_range_coefficients() {
    let b = crate::compile("2.00 ** 40")
        .unwrap()
        .evaluate_value()
        .unwrap();
    let b = b.as_number().unwrap();
    let span = Span {
        start: 0,
        end: 18,
        line: 1,
        column: 1,
    };
    {
        let a = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256([u64::MAX; 4]),
            -76,
            false,
        );
        for operator in [Arithmetic::Plus, Arithmetic::Minus] {
            let Err(EvaluationFailure::SemanticStop(d)) =
                arithmetic(&mut WideSlots::default(), span, operator, &a, b)
            else {
                panic!("256-bit operand, {operator:?}: expected coefficient overflow");
            };
            assert_eq!(d.code, "NUMBER_OVERFLOW");
            assert_eq!(d.operation.as_ref(), operator.text());
            assert_eq!(d.span, span);
        }
    }
}

#[cfg(test)]
#[test]
fn addition_and_subtraction_require_numeric_operands_for_numeric_results() {
    use crate::EvaluationOutcome;
    for (expression, expected) in [("7+2", "9"), ("7-2", "5")] {
        let program = crate::compile(expression).unwrap();
        assert!(
            matches!(
                program.evaluate(),
                Ok(EvaluationOutcome::Value(value)) if value.as_number().unwrap().to_decimal_text().unwrap() == expected
            ),
            "{expression}"
        );
    }
    for (expression, operation) in [("[7]+[2]", "+"), ("[7]-[2]", "-")] {
        let outcome = crate::compile(expression).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::NullWithError(error)
                if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == operation),
            "{expression}: {outcome:?}"
        );
    }
}

#[cfg(test)]
#[test]
fn prepared_arithmetic_depends_on_value_and_rounding_mode() {
    use crate::{Declaration, DivisionMode, Environment, EvaluationOutcome, Shape, Value};

    let env = Environment::from_declarations_with_division(
        [Declaration::new("x", Shape::any())],
        DivisionMode::DivRound,
        19,
    )
    .unwrap();
    let original = Number::from_i64(3);
    let input = env.prepare_input([("x", Value::Number(original))]).unwrap();
    for (expr, expected) in [
        ("x+1", "4"),
        ("x-1", "2"),
        ("1-x", "-2"),
        ("x*2.0", "6"),
        ("2.0*x", "6"),
        ("x/2.00", "1.5"),
        ("(x+1)/2.00", "2"),
        ("6.00000000/x", "2"),
        ("x/x", "1"),
        ("x/7", "0.4285714285714285714"),
        ("-x", "-3"),
        ("-(x/2.00)", "-1.5"),
    ] {
        let result = env
            .compile(expr)
            .unwrap()
            .evaluate_prepared(&input)
            .unwrap();
        let EvaluationOutcome::Value(Value::Number(n)) = result else {
            panic!("{expr}: {result:?}");
        };
        assert_eq!(n.to_decimal_text().unwrap(), expected, "{expr}");
    }
}

#[cfg(test)]
#[test]
fn null_base_still_checks_both_exponent_edges_before_returning_null() {
    let unit = format!("0.{}1", "0".repeat(37));
    for source in ["null ** 999999999", "null ** (-999999999)"] {
        let program = crate::compile(source).unwrap();
        assert!(matches!(program.evaluate_value(), Ok(crate::Value::Null)));
    }
    for exponent in [
        format!("999999999 + {unit}"),
        format!("-999999999 - {unit}"),
    ] {
        let program = crate::compile(&format!("null ** ({exponent})")).unwrap();
        assert!(matches!(
            program.evaluate(),
            Ok(crate::EvaluationOutcome::NullWithError(d)) if d.code == "INVALID_ARGUMENT"
                && d.operation.as_ref() == "**"
        ));
    }
}

#[cfg(test)]
#[test]
fn rounded_power_handles_nonrepresentable_exact_reciprocals() {
    let span = Span {
        start: 0,
        end: 1,
        line: 1,
        column: 1,
    };
    use super::tests::FailureDiagnostic as _;
    let exponent = Number::from_i64(-1);
    let certify = |base: &Number, scale| {
        let PowerRequest::Certify(operands) = prepare_power(
            &mut WideSlots::default(),
            span,
            Some(base),
            Some(&exponent),
            DecimalScale::new(scale).unwrap(),
        )
        .unwrap_or_else(|error| panic!("{}", error.into_diagnostic())) else {
            panic!("nonzero power requires certification");
        };
        let PowerStage::Complete(number) = finish_integer_power(
            &mut WideSlots::default(),
            span,
            operands,
            PowerPrecision::INITIAL,
        )
        .unwrap_or_else(|error| panic!("{}", error.into_diagnostic())) else {
            panic!("reciprocal certifies at the initial precision");
        };
        number.to_decimal_text().unwrap()
    };
    assert_eq!(certify(&Number::from_i64(3), 12), "0.333333333333");

    // The exact reciprocal 5^255 * 10^-255 cannot fit a 256-bit
    // coefficient, but is much smaller than half of one scale-38 unit.
    let base = Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256([0, 0, 0, 1 << 63]),
        0,
        false,
    );
    assert_eq!(certify(&base, 38), "0");
}

#[cfg(test)]
#[test]
fn power_domain_classifies_before_evaluation() {
    use PowerDomainError::InvalidExponent;

    for exponent in [1_000_000_000, -1_000_000_000] {
        assert!(matches!(
            integer_power_exponent(&Number::from_i64(exponent)),
            Err(InvalidExponent)
        ));
    }
    let half = Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256([5, 0, 0, 0]),
        -1,
        false,
    );
    assert!(matches!(
        integer_power_exponent(&half),
        Err(InvalidExponent)
    ));

    let one = Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256([10, 0, 0, 0]),
        -1,
        false,
    );
    assert!(
        matches!(integer_power_exponent(&one), Ok(IntegerExponent::Nonzero {
        magnitude, inverse: false
    }) if magnitude.get() == 1)
    );
}

#[cfg(test)]
// an inconclusive stage returns a refinement request.
#[test]
fn power_stage_requests_refinement_when_endpoints_disagree() {
    use super::tests::FailureDiagnostic as _;
    use feelite_decnum::{Uint256, fixed_exact::FixedExactDecimal};
    // Exact ceil(sqrt(1.05)*10^77), whose true square is just above
    // the halfway point. A real 78-digit enclosure straddles the tie.
    let base = FixedExactDecimal {
        coefficient: Uint256([
            0x5e4497698308ef9e,
            0xb9ddc7a70cff400e,
            0xac1b7192f5d9231e,
            0xe28bafa0b058a4fa,
        ]),
        exponent: -77,
        negative: false,
    };
    let request = PowerOperands {
        base: PositiveDecimal::new(base).unwrap(),
        power: PowerExponent::new(2).unwrap(),
        scale: DecimalScale::new(1).unwrap(),
        inverse: false,
        negative: false,
    };
    let span = Span {
        start: 0,
        end: 4,
        line: 1,
        column: 1,
    };
    let first = PowerPrecision::new(78).unwrap();
    let PowerStage::Refine = finish_integer_power(&mut WideSlots::default(), span, request, first)
        .unwrap_or_else(|error| panic!("{}", error.into_diagnostic()))
    else {
        panic!("the enclosure straddles the rounding tie")
    };
    let next = first.doubled();
    let PowerStage::Complete(settled) =
        finish_integer_power(&mut WideSlots::default(), span, request, next)
            .unwrap_or_else(|error| panic!("{}", error.into_diagnostic()))
    else {
        panic!("expected the refined enclosure to certify the value")
    };
    assert_eq!(settled.to_decimal_text().unwrap(), "1.1");
}
