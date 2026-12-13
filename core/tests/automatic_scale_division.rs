// SPDX-License-Identifier: Apache-2.0
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use rounded_slash::compile_rounded as compile;

use feelite::{EvaluationOutcome, Value};
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

fn tiny_power(n: usize) -> String {
    let tiny = format!("0.{}1", "0".repeat(37));
    std::iter::repeat_n(tiny, n).collect::<Vec<_>>().join(" * ")
}

// A normalized 256-bit overflow is rejected by rounded slash before integer power can consume it.
#[test]
fn rounded_power_cannot_consume_an_overwidth_rounded_quotient() {
    let supported = format!("(1 / (3 * {})) ** -1", tiny_power(1));
    let result = compile(&supported).unwrap().evaluate().unwrap();
    let EvaluationOutcome::Value(Value::Number(n)) = result else {
        panic!("supported inverse was refused: {result:?}");
    };
    assert_eq!(n.to_decimal_text(128).unwrap(), "0");

    let producer = format!("1 / (3 * {})", tiny_power(3));
    for exponent in ["-1", "1.000", "1"] {
        let source = format!("({producer}) ** {exponent}");
        let result = compile(&source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::NullWithError(d) = result else {
            panic!("expected producer overflow before power ({exponent}): {result:?}");
        };
        assert_eq!(&*d.code, "NUMBER_OVERFLOW");
        assert_eq!(&*d.operation, "/");
        assert_eq!(&*d.cause, "DMN-1.6/numeric-semantics");
        assert_eq!(d.span.start..d.span.end, 0..producer.len() + 2);
    }
}

// Admitted calculations retain the exact value or report 256-bit overflow without returning a partial value.
#[test]
fn rounded_division_preserves_values_and_numeric_overflow_across_evaluation_outcomes() {
    let supported = tiny_power(1);
    let overwidth = tiny_power(3);
    for (source, overflow) in [
        (
            format!("(1 / (3 * {supported})) / (1 / ({supported}))"),
            false,
        ),
        (
            format!("(1 / (3 * {overwidth})) / (1 / ({overwidth}))"),
            true,
        ),
        (format!("1 / (3 * {})", tiny_power(4)), true),
    ] {
        let program = compile(&source).unwrap();
        evaluation_outcomes::assert_outcome(&program, None, |outcome| {
            if overflow {
                let EvaluationOutcome::NullWithError(error) = outcome else {
                    panic!("{source}: {outcome:?}");
                };
                assert_eq!(error.code, "NUMBER_OVERFLOW", "{source}");
                assert_eq!(error.operation.as_ref(), "/", "{source}");
                if source.starts_with("1 / ") {
                    assert_eq!(error.cause.as_ref(), "DMN-1.6/numeric-semantics");
                    assert_eq!(error.span.start..error.span.end, 0..source.len());
                }
            } else {
                let EvaluationOutcome::Value(Value::Number(number)) = outcome else {
                    panic!("{source}: {outcome:?}");
                };
                // The nested division has exact mathematical value 1/3.
                let quantum = 10u128.pow(19);
                let coefficient = quantum / 3;
                assert_eq!(
                    number.to_decimal_text(78).unwrap(),
                    format!("0.{coefficient:019}")
                );
            }
        });
    }
}

#[test]
fn bounded_finite_quotients_preserve_half_even_values_across_evaluation_outcomes() {
    use feelite::{DivisionMode, Environment};
    let env = Environment::from_declarations_with_division([], DivisionMode::DivRound, 0).unwrap();
    let maximum = 10u128.pow(38) - 1;
    // maximum/2 is exactly halfway: the odd integer below rounds to the even one above.
    let rounded = (maximum / 2 + 1).to_string();
    let zeros = "0".repeat(37);
    for (source, expected) in [
        (format!("({maximum})/2"), rounded.clone()),
        (format!("(1.{zeros}*3.{zeros})/1"), "3".to_owned()),
        (format!("mean([0,{maximum}])"), rounded.clone()),
        (format!("median([0,{maximum}])"), rounded),
    ] {
        let program = env.compile(&source).unwrap();
        evaluation_outcomes::assert_value(&program, None, |value| {
            assert_eq!(
                value.as_number().unwrap().to_decimal_text(78).unwrap(),
                expected,
                "{source}"
            );
        });
    }
}

// The half-even result itself cannot be stored in 256 bits, even if a later consumer would hide it.
#[test]
fn rounded_division_rejects_inexact_overwidth_before_its_consumer() {
    use feelite::{DivisionMode, Environment, EvaluationOutcome};

    let env = Environment::from_declarations_with_division([], DivisionMode::DivRound, 38).unwrap();
    for (expr, operation) in [
        ("count([divround((10**37)*(10**4),3)])", "divround"),
        ("count([((10**37)*(10**4))/3])", "/"),
        ("count([divround((10**37)*(10**36),2**112)])", "divround"),
        ("count([((10**37)*(10**36))/(2**112)])", "/"),
    ] {
        let outcome = env.compile(expr).unwrap().evaluate().unwrap();
        let EvaluationOutcome::NullWithError(e) = outcome else {
            panic!("expected {operation} to refuse a wide rounded result: {expr}: {outcome:?}");
        };
        assert_eq!(e.code, "NUMBER_OVERFLOW", "{expr}");
        assert_eq!(e.operation.as_ref(), operation, "{expr}");
    }
}

// Reject insufficient work separately from representability.
#[test]
fn rounded_slash_preserves_quotient() {
    let program = compile("9999999999999999999/7").unwrap();
    evaluation_outcomes::assert_value(&program, None, |value| {
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(80).unwrap(),
            "1428571428571428571.2857142857142857143"
        );
    });
}

#[test]
fn fixed_division_publishes_the_exact_or_half_even_result() {
    use feelite::{DivisionMode, Environment};
    let exact = Environment::from_declarations_with_division([], DivisionMode::Div, 19).unwrap();
    let rounded =
        Environment::from_declarations_with_division([], DivisionMode::DivRound, 19).unwrap();
    for (env, source, expected) in [
        (&exact, "1 / 4", "0.25"),
        (&rounded, "1 / 4", "0.25"),
        (&rounded, "1 / 3", "0.3333333333333333333"),
        (&rounded, "divround(-36, 7)", "-5.1428571428571428571"),
    ] {
        let program = env.compile(source).unwrap();
        evaluation_outcomes::assert_outcome(&program, None, |outcome| {
            let EvaluationOutcome::Value(Value::Number(number)) = outcome else {
                panic!("{source}: {outcome:?}");
            };
            assert_eq!(number.to_decimal_text(41).unwrap(), expected);
        });
    }
}
