// SPDX-License-Identifier: Apache-2.0

use feelite::{EvaluationOutcome, Value, compile};

fn decimal(source: &str) -> String {
    match compile(source).unwrap().evaluate().unwrap() {
        EvaluationOutcome::Value(Value::Number(number)) => number.to_decimal_text().unwrap(),
        other => panic!("{source}: {other:?}"),
    }
}

// A caller-supplied scale is distinct from the automatic scale and must
// be in -6111..=6176.
#[test]
fn requested_quantum_is_limited_to_the_decimal_scale_range() {
    for operation in [
        "decimal",
        "floor",
        "ceiling",
        "round up",
        "round down",
        "round half up",
        "round half down",
    ] {
        assert_eq!(
            decimal(&format!("{operation}(1.25,6176)")),
            "1.25",
            "{operation}"
        );
        for scale in [
            "6177",
            "-6112",
            "10000",
            "-10000",
            "2147483648",
            "9223372036854775807",
            "-9223372036854775807",
        ] {
            let source = format!("{operation}(1.25,{scale})");
            assert!(
                matches!(compile(&source).unwrap().evaluate().unwrap(),
                EvaluationOutcome::NullWithError(error) if error.code == "INVALID_ARGUMENT"),
                "{source}"
            );
        }
    }
    for operation in ["decimal", "round down", "round half up", "round half down"] {
        assert_eq!(
            decimal(&format!("{operation}(1.25,-6111)")),
            "0",
            "{operation}"
        );
    }
}

// Nonintegral scales are unsupported. Integral scales outside the range
// return InvalidArgument.
#[test]
fn scale_integrality_is_checked_before_exponent_representation() {
    for value in ["9223372036854775808.5", "-9223372036854775809.5"] {
        let source = format!("floor(1.25,{value})");
        assert!(
            matches!(compile(&source).unwrap().evaluate().unwrap(),
            EvaluationOutcome::Invalid { error, .. } if error.code == "SUBSET_UNSUPPORTED"),
            "{source}"
        );
    }
    for value in ["9223372036854775808", "-9223372036854775808"] {
        let source = format!("floor(1.25,{value})");
        assert!(
            matches!(compile(&source).unwrap().evaluate().unwrap(),
            EvaluationOutcome::NullWithError(error) if error.code == "INVALID_ARGUMENT"),
            "{source}"
        );
    }
}

#[test]
fn scalar_functions_preserve_rounding_and_exact_values() {
    let env = feelite::Environment::from_declarations_with_automatic_rounding_scale([], 2).unwrap();
    for (source, expected) in [
        ("decimal(2.5,0)", "2"),
        ("decimal(1,2)", "1"),
        ("floor(-1.25,1)", "-1.3"),
        ("ceiling(-1.25)", "-1"),
        ("round up(-5.1)", "-6"),
        ("round down(-5.9)", "-5"),
        ("round half up(-5.5,0)", "-6"),
        ("round half down(-5.5,0)", "-5"),
        ("abs(-1.200)", "1.2"),
        ("modulo(-5,3)", "1"),
        ("modulo(5,-3)", "-1"),
        ("div(1,8)", "0.125"),
        ("divround(1,3)", "0.33"),
    ] {
        let value = env.compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source}"
        );
    }
}

#[test]
fn divround_uses_the_environment_quantum_for_finite_ties() {
    for (source, scale, expected) in [
        ("divround(1.20,1)", 1, "1.2"),
        ("divround(1,8)", 2, "0.12"),
        ("divround(3,8)", 2, "0.38"),
        ("divround(-5,2)", 0, "-2"),
        ("divround(0.002,8)", 2, "0"),
    ] {
        let env = feelite::Environment::from_declarations_with_automatic_rounding_scale([], scale)
            .unwrap();
        let value = env.compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source}"
        );
    }
}

// The requested scale must be an integer in -6111..=6176 even for zero.
#[test]
fn scalar_quantize_handles_zero_without_changing_the_scale_domain() {
    for (scale, expected) in [
        ("-6112", "INVALID_ARGUMENT"),
        ("6177", "INVALID_ARGUMENT"),
        ("9223372036854775808", "INVALID_ARGUMENT"),
        ("-9223372036854775809", "INVALID_ARGUMENT"),
        ("9223372036854775808.5", "SUBSET_UNSUPPORTED"),
        ("-9223372036854775809.5", "SUBSET_UNSUPPORTED"),
    ] {
        let source = format!("floor(0,{scale})");
        assert_eq!(
            match compile(&source).unwrap().evaluate_value() {
                Err(feelite::ValueEvaluationError::Diagnostic(d)) => d.code,
                other => panic!("expected a semantic error, got {other:?}"),
            },
            expected,
            "{source}"
        );
    }
    for scale in ["-6111", "6176", "0.00"] {
        assert_eq!(decimal(&format!("floor(0,{scale})")), "0");
    }
    assert_eq!(decimal("floor(1.9)"), "1");
}

// Exact division requires a terminating quotient.
#[test]
fn scalar_function_domains_preserve_diagnostic_code_and_operation() {
    for (source, name, code) in [
        ("floor(null)", "floor", "INVALID_ARGUMENT"),
        ("ceiling(null)", "ceiling", "INVALID_ARGUMENT"),
        ("round up(null)", "round up", "INVALID_ARGUMENT"),
        ("round down(null)", "round down", "INVALID_ARGUMENT"),
        ("round half up(null)", "round half up", "INVALID_ARGUMENT"),
        (
            "round half down(null)",
            "round half down",
            "INVALID_ARGUMENT",
        ),
        ("decimal(null,1)", "decimal", "INVALID_ARGUMENT"),
        ("floor(1,0.5)", "floor", "SUBSET_UNSUPPORTED"),
        ("floor(1,6177)", "floor", "INVALID_ARGUMENT"),
        ("odd(1.5)", "odd", "INVALID_ARGUMENT"),
        ("div(1,3)", "div", "INVALID_NUMBER"),
        ("abs()", "abs", "INVALID_ARITY"),
        ("abs(false)", "abs", "TYPE_MISMATCH"),
        ("abs([5])", "abs", "SUBSET_UNSUPPORTED"),
    ] {
        let feelite::ValueEvaluationError::Diagnostic(error) =
            compile(source).unwrap().evaluate_value().unwrap_err()
        else {
            panic!("expected a semantic error")
        };
        assert_eq!(
            (error.code.as_ref(), error.operation.as_ref()),
            (code, name),
            "{source}"
        );
    }
}

#[test]
fn scalar_parity_accepts_integers_beyond_i64() {
    for source in [
        "odd(11111111111111111111111111111111111)",
        "even(-10000000000000000000000000000000000)",
    ] {
        assert!(
            matches!(
                compile(source).unwrap().evaluate_value(),
                Ok(Value::Boolean(true))
            ),
            "{source}"
        );
    }
}
