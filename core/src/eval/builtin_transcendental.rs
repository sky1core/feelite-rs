// SPDX-License-Identifier: Apache-2.0
use super::builtin_binding::{NumericArity, check_numeric_arguments};
use super::*;
use crate::syntax::TranscendentalBuiltin as Operation;
use feelite_decnum::{
    DecimalScale,
    fixed_exact::FixedExactDecimal,
    fixed_exp_log::{PositiveDecimal, decimal_exp, decimal_log},
    fixed_sqrt::{NonnegativeRadicand, decimal_sqrt},
};

pub(super) fn evaluate(
    scale: DecimalScale,
    operation: Operation,
    name: &str,
    span: Span,
    args: &[Value],
) -> EvaluationResult<Value> {
    let issue = |code, message, cause| {
        semantic_stop(
            Diagnostic::new(span, code, message)
                .at_operation(name)
                .with_cause(cause),
        )
    };
    check_numeric_arguments(span, name, NumericArity::One, args)?;
    let Value::Number(input) = &args[0] else {
        let message = match operation {
            Operation::Sqrt => "this numeric argument does not accept null",
            Operation::Log => "log needs a numeric value; null is not accepted",
            Operation::Exp => "exp needs a numeric value; null is not accepted",
        };
        return Err(issue("INVALID_ARGUMENT", message, NUMERIC_CAUSE));
    };
    let operand = input.exact_operand();
    let number = match operation {
        Operation::Sqrt => {
            let radicand = NonnegativeRadicand::new(operand).ok_or_else(|| {
                issue(
                    "INVALID_ARGUMENT",
                    "sqrt is defined only for values at least zero",
                    NUMERIC_CAUSE,
                )
            })?;

            sqrt(span, name, radicand, scale)?
        }
        Operation::Log => {
            let positive = PositiveDecimal::new(operand).ok_or_else(|| {
                issue(
                    "INVALID_ARGUMENT",
                    "log is defined only for values greater than zero",
                    NUMERIC_CAUSE,
                )
            })?;

            decimal_log(positive, scale)
        }
        Operation::Exp => exp(span, name, operand, scale)?,
    };
    numeric::store(span, name, number).map(Value::Number)
}

fn sqrt(
    span: Span,
    name: &str,
    radicand: NonnegativeRadicand,
    scale: DecimalScale,
) -> EvaluationResult<FixedExactDecimal> {
    decimal_sqrt(radicand.without_padding(), scale)
        .map_err(|_| super::numeric::range_overflow(span, name))
}

fn exp(
    span: Span,
    name: &str,
    operand: FixedExactDecimal,
    scale: DecimalScale,
) -> EvaluationResult<FixedExactDecimal> {
    decimal_exp(operand, scale).map_err(|_| {
        semantic_stop(
            Diagnostic::new(span, OVERFLOW.0, OVERFLOW.1)
                .at_operation(name)
                .with_cause(NUMERIC_CAUSE),
        )
    })
}

const OVERFLOW: (&str, &str) = ("NUMBER_OVERFLOW", crate::number::NUMERIC_RANGE_MESSAGE);

#[cfg(test)]
#[test]
fn power_sqrt_preserves_intermediates_and_final_publication()
-> Result<(), Box<dyn std::error::Error>> {
    use crate::{Declaration, DivisionMode, Environment, EvaluationOutcome, Shape, compile};

    let env = Environment::from_declarations_with_division(
        [Declaration::new("x", Shape::any())],
        DivisionMode::DivRound,
        19,
    )?;
    let x = compile("2.00**126")?.evaluate_value()?;
    let input = env.prepare_input([("x", x)])?;
    let sqrt = "sqrt(x*x+x)";

    for source in [
        format!("floor({sqrt}) = x"),
        format!("decimal({sqrt}-x,1) = 0.5"),
        format!("{sqrt} * 0 = 0"),
        format!("{sqrt} > x"),
    ] {
        let actual = env.compile(&source)?.evaluate_prepared_value(&input)?;
        assert_eq!(actual.as_bool(), Some(true), "{source}");
    }
    let terminal = env.compile(sqrt)?.evaluate_prepared(&input)?;
    let EvaluationOutcome::NullWithError(diagnostic) = terminal else {
        panic!("{sqrt}: expected final precision error, got {terminal:?}");
    };
    assert_eq!(diagnostic.code, "NUMBER_OVERFLOW");
    assert_eq!(diagnostic.operation.as_ref(), "sqrt");
    assert_eq!(
        diagnostic.span,
        Span {
            start: 0,
            end: sqrt.len(),
            line: 1,
            column: 1
        }
    );

    let square = env.compile("sqrt(x*x)")?.evaluate_prepared_value(&input)?;
    let root = square.as_number().expect("valid retained square");
    assert_eq!(
        root.to_decimal_text()?,
        "85070591730234615865843651857942052864"
    );

    for x in [
        compile("2.00**124")?.evaluate_value()?,
        Value::new_number("34028236692093846346337460743176821146")?,
    ] {
        let input = env.prepare_input([("x", x)])?;
        for source in [
            "sqrt(x*x*floor(100,-1)) = x*10",
            "string(sqrt(x*x*floor(100,-1)))",
        ] {
            let program = env.compile(source)?;
            assert!(matches!(
                program.evaluate_prepared_value(&input),
                Err(crate::ValueEvaluationError::Diagnostic(d))
                    if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "*"
                        && &source[d.span.start..d.span.end] == "x*x*floor(100,-1)"
            ));
        }
    }

    let input = env.prepare_input([(
        "x",
        Value::new_number("99999999999999999999999999999999999999")?,
    )])?;
    let program = env.compile("string(sqrt(x*x*0.01)*10)")?;
    crate::internal_numeric_tests::evaluation_outcomes::assert_value(
        &program,
        Some(&input),
        |value| {
            assert_eq!(
                value.as_str(),
                Some("99999999999999999999999999999999999999")
            );
        },
    );
    Ok(())
}

#[cfg(test)]
// pre-cancellation precedes a negative-radicand diagnostic.
#[test]
fn sqrt_boundary_cancellation_precedes_the_domain_error() {
    let program = crate::compile("sqrt(-1)").unwrap();
    let (runtime, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_context(None, &runtime),
        Err(RuntimeFailure::Stopped(crate::EvaluationStop::Cancelled))
    ));
}

#[cfg(test)]
#[test]
fn numeric_kernels_preserve_fixed_values() {
    for (source, expected) in [
        ("sqrt(0)", "0"),
        ("sqrt(4)", "2"),
        ("exp(0)", "1"),
        ("log(1)", "0"),
        ("2**9", "512"),
        ("1 + 2 - 1", "2"),
        ("6 * 2 / 3", "4"),
        ("modulo(9, 2)", "1"),
        ("decimal(1.25,1)", "1.2"),
    ] {
        let result = crate::compile(source).unwrap().evaluate();
        assert!(
            matches!(result, Ok(EvaluationOutcome::Value(ref value))
            if value.as_number().unwrap().to_decimal_text().unwrap() == expected),
            "{source}: {result:?}"
        );
    }
}

#[cfg(test)]
#[test]
fn log_of_extreme_intermediates_preserves_integer_part() -> Result<(), Box<dyn std::error::Error>> {
    let tiny = format!("0.{}1", "0".repeat(37));
    for (operand, expected) in [
        ("ceiling(1,-75)".to_string(), "173"),
        (format!("{tiny}*{tiny}"), "-175"),
    ] {
        let source = format!("decimal(log({operand}),0)");
        let actual = crate::compile(&source)?.evaluate_value()?;
        assert_eq!(actual.as_number().unwrap().to_decimal_text()?, expected);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn exp_reports_upper_magnitude_overflow() {
    use super::tests::FailureDiagnostic as _;
    let span = crate::compile("0").unwrap().root.span;
    let scale = DecimalScale::DEFAULT;
    let Err(overflow) = exp(span, "exp", Number::from_i64(100).exact_operand(), scale) else {
        panic!("expected exp overflow");
    };
    assert_eq!(overflow.into_diagnostic().code, "NUMBER_OVERFLOW");
}
