// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;
use feelite::{Environment, EvaluationContext, RuntimeFailure, Value, compile};

// Prepared decimal operands preserve exact integer power results.
#[test]
fn power_preserves_its_value_and_honors_cancellation() {
    let env = Environment::new(["x"]).unwrap();
    let expected = (1u32 << 9).to_string();
    for (host, source) in [
        // 2^100 mod 7 = 2, since 2^3 mod 7 = 1.
        ("2.00**100", "(modulo(x,7))**9.000"),
        ("(2.00**100)-((2.00**100)-9)", "2**x"),
    ] {
        let x = compile(host).unwrap().evaluate_value().unwrap();
        let input = env.prepare_input([("x", x)]).unwrap();
        let program = env.compile(source).unwrap();
        evaluation_outcomes::assert_value(&program, Some(&input), |value| {
            assert_eq!(
                value.as_number().unwrap().to_decimal_text().unwrap(),
                expected,
                "{source}"
            );
        });
        let (context, cancel) = EvaluationContext::cancellable();
        cancel.cancel();
        assert!(matches!(
            program.evaluate_with_context(Some(&input), &context),
            Err(RuntimeFailure::Cancelled)
        ));
    }
}

// Reject noninteger or out-of-range exponents even for zero/one/null bases.
#[test]
fn invalid_exponents_are_rejected_before_base_shortcuts() {
    use feelite::EvaluationOutcome;

    let env = Environment::new(["x"]).unwrap();
    for base in ["0", "1", "-2", "2", "null"] {
        let program = env.compile(&format!("({base}) ** x")).unwrap();
        for exponent in [
            "0.5",
            "-0.5",
            "0.00000000000000000000000000000000000001",
            "1.0000000000000000000000000000000000001",
            "1000000000",
            "-1000000000",
        ] {
            let input = env
                .prepare_input([("x", Value::new_number(exponent).unwrap())])
                .unwrap();
            let outcome = program.evaluate_prepared(&input).unwrap();
            assert!(
                matches!(outcome, EvaluationOutcome::NullWithError(d)
                if d.code == "INVALID_ARGUMENT" && d.operation.as_ref() == "**"),
                "{base} ** {exponent}"
            );
        }
    }
}

#[test]
fn narrow_powers_and_fixed_arithmetic_are_exact() {
    for (source, expected) in [
        ("(8 + 2) * 5 / 2 - 3", "22"),
        ("2 ** 10", "1024"),
        ("123456.789 ** 3", "1881676371789154.860897069"),
    ] {
        let result = compile(source).unwrap().evaluate();
        assert!(
            matches!(result, Ok(feelite::EvaluationOutcome::Value(feelite::Value::Number(number)))
            if number.to_decimal_text().unwrap() == expected),
            "{source}"
        );
    }
}

#[test]
fn power_preserves_results_across_coefficient_and_scale_widths() {
    let env = Environment::new(Vec::<&str>::new()).unwrap();
    for (source, expected) in [
        ("2097151 ** 6", "85070348341609514058038700726445670401"),
        ("5 ** 42", "227373675443232059478759765625"),
        ("5 ** 43", "1136868377216160297393798828125"),
        ("1 ** 128", "1"),
        ("1 ** 129", "1"),
        ("(-1) ** 127", "-1"),
        (
            "9999999999999999999 ** 2",
            "99999999999999999980000000000000000001",
        ),
        ("4294967295 ** 2", "18446744065119617025"),
        ("4294967296 ** 2", "18446744073709551616"),
        (
            "1844674407370955161.5 ** 2 - 3402823669209384634264811192843491082",
            "0.25",
        ),
        (
            "1844674407370955161.6 ** 2 - 3402823669209384634633746074317682114",
            "0.56",
        ),
        ("(-12) ** 3", "-1728"),
        ("(-12) ** 4", "20736"),
        ("1.5 ** 2", "2.25"),
        ("1.50 ** 2", "2.25"),
        ("2.0 ** 3", "8"),
        ("(-1.50) ** 1", "-1.5"),
        ("0.1 ** 19", "0.0000000000000000001"),
        ("0.1 ** 20", "0"),
    ] {
        let value = env.compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source}"
        );
    }
    for (scale, source, expected) in [
        (0, "1.5 ** 2", "2"),
        (38, "0.1 ** 38", "0.00000000000000000000000000000000000001"),
        (38, "0.1 ** 39", "0"),
    ] {
        let env = Environment::from_declarations_with_automatic_rounding_scale([], scale).unwrap();
        let value = env.compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source} at scale {scale}"
        );
    }
    for source in ["10 ** 38", "(10000000000000000001 ** 2) * 0"] {
        assert!(
            matches!(
                env.compile(source).unwrap().evaluate().unwrap(),
                feelite::EvaluationOutcome::NullWithError(d)
                    if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "**"
            ),
            "{source}"
        );
    }
}

#[test]
fn compounded_returns_preserve_financial_values_and_publication_errors() {
    use feelite::EvaluationOutcome;
    for (source, expected) in [
        ("count(for i in 1..360 return 1000 * 1.004167 ** i)", "360"),
        ("count(for i in 1..1000 return 1.05 ** i)", "1000"),
        ("1.05 ** 360", "42476396.408680020395604159"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source}"
        );
    }
    // One result exceeds public precision and one exceeds the operation's explicit magnitude
    // range.
    for source in ["1.05 ** 1000", "2 ** 255"] {
        assert!(
            matches!(compile(source).unwrap().evaluate(),
            Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW"),
            "{source}"
        );
    }
}

#[test]
fn integer_powers_follow_checked_integer_arithmetic() {
    for base in -12i128..=12 {
        for exponent in 0..=12 {
            if base == 0 && exponent == 0 {
                continue;
            }
            let expected = base.checked_pow(exponent).unwrap();
            let source = format!("({base})**{exponent}");
            let value = compile(&source).unwrap().evaluate_value().unwrap();
            assert_eq!(
                value.as_number().unwrap().to_decimal_text().unwrap(),
                expected.to_string(),
                "{source}"
            );
        }
    }
}

// a zero divisor is invalid, and positive 10^38 is outside the public
// range.
#[test]
fn power_precision_and_division_domain_follow_numeric_contract() {
    assert!(
        matches!(compile("(2**100)/0").unwrap().evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(e)) if e.code == "DIVISION_BY_ZERO")
    );
    assert!(
        matches!(compile("10**38").unwrap().evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(e)) if e.code == "NUMBER_OVERFLOW")
    );
    for (source, expected) in [
        ("2**100", (1u128 << 100).to_string()),
        ("0.2**256", "0".to_owned()),
        ("(-1)**-3", "-1".to_owned()),
        ("1**999999999", "1".to_owned()),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected
        );
    }
}
