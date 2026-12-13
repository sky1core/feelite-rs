// SPDX-License-Identifier: Apache-2.0

use feelite::{
    Environment, EvaluationContext, EvaluationOptions, EvaluationOutcome, RuntimeFailure, Value,
};

#[test]
fn public_string_preserves_complete_large_utf8() {
    let expected = "a😀".repeat(12_000);
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("string(x)").unwrap();
    let text = Value::new_string(expected.as_bytes()).unwrap();
    let input = env.prepare_input([("x", text)]).unwrap();
    let context = EvaluationContext::new();
    let cap = EvaluationOptions::default();
    let EvaluationOutcome::Value(result) = program
        .evaluate_with_options(Some(&input), &context, cap)
        .unwrap()
    else {
        panic!("complete UTF-8 string must fit");
    };
    assert_eq!(result.as_str(), Some(expected.as_str()));
}

// Rendering enforces the output byte limit even when each input string fits.
#[test]
fn public_string_refuses_utf8_output_over_the_cap() {
    let text = "a😀".repeat(4_000);
    let string = Value::new_string(text.as_bytes()).unwrap();
    let value = Value::new_list(vec![string.clone(), string.clone(), string]).unwrap();
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("string(x)").unwrap();
    let input = env.prepare_input([("x", value)]).unwrap();
    let context = EvaluationContext::new();

    let ample = EvaluationOptions::default();
    let EvaluationOutcome::Value(result) = program
        .evaluate_with_options(Some(&input), &context, ample)
        .unwrap()
    else {
        panic!("complete UTF-8 list rendering must fit");
    };
    assert_eq!(
        result.as_str(),
        Some(format!("[ {text}, {text}, {text} ]").as_str())
    );

    let lowered = EvaluationOptions {
        max_string_bytes: 32_768,
        ..Default::default()
    };
    assert!(
        matches!(program.evaluate_with_options(Some(&input), &context, lowered),
            Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"
                && d.operation.as_ref() == "string")
    );
}
