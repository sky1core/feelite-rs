// SPDX-License-Identifier: Apache-2.0
use super::plain_numeric_assert;
use feelite::{Environment, EvaluationContext, EvaluationOptions, EvaluationStop, RuntimeFailure};

// Normalized storage preserves exact values when admitted, and cancellation never supplies a
// value.
#[test]
fn normalized_exact_arithmetic_preserves_values_and_honors_cancellation() {
    let env = Environment::new(["x"]).unwrap();
    let source = format!("0.5{}", "0".repeat(111));
    let x = plain_numeric_assert::number_from_arithmetic(&source);
    let input = env.prepare_input([("x", x)]).unwrap();
    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    for (expression, expected) in [
        ("-x", "-0.5"),
        ("x+0", "0.5"),
        ("x+x", "1"),
        ("x-0.25", "0.25"),
        ("x*1", "0.5"),
        ("x*3", "1.5"),
    ] {
        let program = env.compile(expression).unwrap();
        super::evaluation_outcomes::assert_value(&program, Some(&input), |value| {
            plain_numeric_assert::check(value, expected, Ok(expected), expression);
        });
        assert!(matches!(
            program.evaluate_with_options(Some(&input), &cancelled, EvaluationOptions::default()),
            Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
        ));
    }
}
