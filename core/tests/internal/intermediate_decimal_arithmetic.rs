// SPDX-License-Identifier: Apache-2.0
use super::plain_numeric_assert;
#[path = "../support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{Environment, EvaluationOutcome, Program, RuntimeFailure, Value};
use rounded_slash::compile_rounded as compile;

const POWER: i128 = 1 << 100;

fn exact_text(numerator: i128, denominator: i128, scale: usize) -> String {
    assert!([1, 2, 4].contains(&denominator));
    let sign = if numerator < 0 { "-" } else { "" };
    let integer = (numerator / denominator).abs();
    let mut remainder = (numerator % denominator).abs();
    let point = if scale == 0 { "" } else { "." };
    let mut result = format!("{sign}{integer}{point}");
    for _ in 0..scale {
        remainder *= 10;
        result.push(char::from(b'0' + (remainder / denominator) as u8));
        remainder %= denominator;
    }
    assert_eq!(remainder, 0);
    result
}

fn outcome(compiler: &Program, input: &feelite::PreparedInput) -> Result<Value, String> {
    match compiler.evaluate_prepared(input) {
        Ok(EvaluationOutcome::Value(value @ Value::Number(_))) => Ok(value),
        Err(RuntimeFailure::Diagnostic(d)) => Err(format!("{}: {}", d.code, d.message)),
        other => Err(format!("{other:?}")),
    }
}

fn exact_input(padding: usize) -> Value {
    let text = format!("0.5{}", "0".repeat(padding));
    plain_numeric_assert::number_from_arithmetic(&text)
}

#[test]
fn normalized_power_and_wide_inputs_preserve_exact_arithmetic() {
    let power = compile("2.00 ** 100").unwrap().evaluate_value().unwrap();
    plain_numeric_assert::check(
        &power,
        &POWER.to_string(),
        Ok("1267650600228229401496703205376"),
        "integral power",
    );
    let env = rounded_slash::rounded_environment(["x", "z"]);
    let expressions = ["z+x", "x+z", "z-x", "x-z", "z*x", "x*z", "z/x", "x/z"];
    let mut failures = Vec::new();
    for pad in [0usize, 50, 74, 100, 111] {
        let input = env
            .prepare_input([("x", exact_input(pad)), ("z", power.clone())])
            .unwrap();
        let expected = [
            exact_text(POWER * 2 + 1, 2, 1),
            exact_text(POWER * 2 + 1, 2, 1),
            exact_text(POWER * 2 - 1, 2, 1),
            exact_text(1 - POWER * 2, 2, 1),
            exact_text(POWER, 2, 0),
            exact_text(POWER, 2, 0),
            exact_text(POWER * 2, 1, 0),
            "0".to_owned(),
        ];
        for (expr, expected) in expressions.into_iter().zip(expected) {
            let actual = outcome(&env.compile(expr).unwrap(), &input);
            if let Ok(value) = actual {
                plain_numeric_assert::equal_exact(&value, &expected, &format!("pad={pad} {expr}"));
            } else {
                failures.push(format!(
                    "pad={pad} {expr}: expected {expected:?}, got {actual:?}"
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn normalized_power_preserves_nested_operations_and_numeric_signs() {
    let env = rounded_slash::rounded_environment(["x"]);
    let wide = env.prepare_input([("x", exact_input(100))]).unwrap();
    let mixed = env.prepare_input([("x", exact_input(50))]).unwrap();
    let mut failures = Vec::new();
    for (source, input, expected) in [
        ("(2.00**100)/x", &wide, exact_text(POWER * 2, 1, 0)),
        ("((2.00**100)*x)/2", &mixed, exact_text(POWER, 4, 0)),
        ("((2.00**100)+x)/2", &mixed, exact_text(POWER * 2 + 1, 4, 2)),
        ("-(2.00**100)", &wide, exact_text(-POWER, 1, 0)),
        ("-((2.00**100)+x)", &mixed, exact_text(-POWER * 2 - 1, 2, 1)),
        ("-x", &mixed, exact_text(-1, 2, 51)),
    ] {
        let actual = outcome(&env.compile(source).unwrap(), input);
        if let Ok(value) = actual {
            plain_numeric_assert::equal_exact(&value, &expected, source);
        } else {
            failures.push(format!("{source}: expected {expected:?}, got {actual:?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// Binary addition is supported. Unary plus is excluded.
#[test]
fn unary_plus_remains_excluded_upstream_syntax() {
    let env = Environment::new(["x"]).unwrap();
    assert_eq!(
        env.compile("+(2.00**100)").err().unwrap().code,
        "SYNTAX_ERROR"
    );
}
