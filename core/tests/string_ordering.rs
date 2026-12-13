// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, EvaluationOutcome, Value};

#[test]
fn string_ordering_compares_both_sides_of_a_long_common_prefix() {
    const BYTES: usize = 48 * 1024;
    // Distinct values share a long prefix and differ only at the final byte.
    let left = "x".repeat(BYTES);
    let right = format!("{}y", "x".repeat(BYTES - 1));
    let env = Environment::new(["a", "b"]).unwrap();
    let input = env
        .prepare_input([
            ("a", Value::new_string(left.as_bytes()).unwrap()),
            ("b", Value::new_string(right.as_bytes()).unwrap()),
        ])
        .unwrap();
    for source in [
        "a < b",
        "a <= b",
        "b > a",
        "b >= a",
        "before(a,b)",
        "after(b,a)",
        "min([a,b])",
        "max([a,b])",
    ] {
        let p = env.compile(source).unwrap();
        let outcome = p.evaluate_prepared(&input).unwrap();
        match source {
            "min([a,b])" => assert!(matches!(
                outcome,
                EvaluationOutcome::Value(Value::String(text)) if text.as_ref() == left
            )),
            "max([a,b])" => assert!(matches!(
                outcome,
                EvaluationOutcome::Value(Value::String(text)) if text.as_ref() == right
            )),
            _ => assert!(
                matches!(outcome, EvaluationOutcome::Value(Value::Boolean(true))),
                "{source}"
            ),
        }
    }
}

// Extrema over elements of different kinds have no order.
#[test]
fn extrema_reject_elements_of_different_kinds() {
    for source in [r#"max([4,"x"])"#, r#"min(4,"x")"#] {
        let outcome = feelite::compile(source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::NullWithError(d) = outcome else {
            panic!("{source}: expected an argument error, got {outcome:?}");
        };
        assert_eq!(d.code, "INVALID_ARGUMENT", "{source}");
    }
}
