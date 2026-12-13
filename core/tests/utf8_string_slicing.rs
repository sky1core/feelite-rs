// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

use feelite::{Environment, Value};

// Substring operations preserve UTF-8 text.
#[test]
fn substring_operations_preserve_the_exact_utf8_slice() {
    let environment = Environment::new(["x"]).unwrap();
    let text = "🐎é".repeat(256);
    let input = environment
        .prepare_input([(
            "x",
            Value::new_string(format!("{text}#{text}").as_bytes()).unwrap(),
        )])
        .unwrap();
    for source in [
        r#"substring(x, 1, 512)"#,
        r##"substring before(x, "#")"##,
        r##"substring after(x, "#")"##,
    ] {
        let program = environment.compile(source).unwrap();
        evaluation_outcomes::assert_value(&program, Some(&input), |value| {
            assert_eq!(value.as_str(), Some(text.as_str()));
        });
    }
}
