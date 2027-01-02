// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, RuntimeFailure, Value, ValueEvaluationError};

#[test]
fn public_string_preserves_complete_large_utf8() {
    let expected = "a😀".repeat(12_000);
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("string(x)").unwrap();
    let text = Value::new_string(expected.as_bytes()).unwrap();
    let input = env.prepare_input([("x", text)]).unwrap();
    let result = program.evaluate_prepared_value(&input).unwrap();
    assert_eq!(result.as_str(), Some(expected.as_str()));
}

// Rendering enforces the output byte limit even when each input string fits.
#[test]
fn public_string_refuses_utf8_output_over_the_cap() {
    let env = Environment::new(["x"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            memory_bytes: 63_000,
            ..Default::default()
        });
    let program = env.compile("string(x)").unwrap();
    for (count, fits) in [(4_000, true), (4_400, false)] {
        let text = "a😀".repeat(count);
        let string = Value::new_string(text.as_bytes()).unwrap();
        let value = Value::new_list(vec![string.clone(), string.clone(), string]).unwrap();
        let input = env.prepare_input([("x", value)]).unwrap();

        if fits {
            let result = program.evaluate_prepared_value(&input).unwrap();
            assert_eq!(
                result.as_str(),
                Some(format!("[ {text}, {text}, {text} ]").as_str())
            );
        } else {
            assert!(matches!(
                program.evaluate_prepared_value(&input),
                Err(ValueEvaluationError::Runtime(RuntimeFailure::Diagnostic(d)))
                    if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "string"
            ));
        }
    }
}
