// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

use feelite::{Environment, EvaluationContext, EvaluationOutcome, Value};

#[test]
fn nested_reverse_checks_logical_size_without_rescanning_descendants() {
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("count(reverse(x))").unwrap();
    for leaves in [1, 127, 4096] {
        let inner = Value::new_list(vec![Value::Null; leaves]).unwrap();
        let outer = Value::new_list(vec![inner]).unwrap();
        let input = env.prepare_input([("x", outer)]).unwrap();
        evaluation_outcomes::assert_value(&program, Some(&input), |value| {
            assert_eq!(value.as_number().unwrap().to_decimal_text().unwrap(), "1");
        });
    }
}

#[test]
fn get_entries_preserves_expanded_rows() {
    let env = Environment::new(["input"]).unwrap();
    let program = env.compile("get entries(input)").unwrap();
    let keys = ["alpha", "beta", "gamma"];
    let input = Value::new_context(
        keys.iter()
            .map(|&key| feelite::Entry {
                name: key.into(),
                value: Value::Null,
            })
            .collect(),
    )
    .unwrap();
    let input = env.prepare_input([("input", input)]).unwrap();
    let EvaluationOutcome::Value(value) = program.evaluate_prepared(&input).unwrap() else {
        panic!("get entries did not return a value");
    };
    let rows = value.as_list().unwrap();
    assert_eq!(rows.len(), keys.len());
    for (row, key) in rows.iter().zip(keys) {
        assert_eq!(row.get("key").and_then(Value::as_str), Some(key));
        assert!(row.get("value").is_some_and(Value::is_null));
    }
}

// A rejected argument may require signature checks. The function body is not evaluated after
// the signature fails.
#[test]
fn invalid_collection_arguments_preserve_type_diagnostics() {
    let env = Environment::new(["text", "items"]).unwrap();
    let make = |text_size, rows| {
        env.prepare_input([
            (
                "text",
                Value::new_string("x".repeat(text_size).as_bytes()).unwrap(),
            ),
            (
                "items",
                Value::new_list(vec![Value::Boolean(false); rows]).unwrap(),
            ),
        ])
        .unwrap()
    };
    let small = make(8, 8);
    let input = make(16_384, 4_096);
    for input in [&small, &input] {
        let observe = |expression| {
            env.compile(expression)
                .unwrap()
                .evaluate_prepared(input)
                .unwrap()
        };
        for expression in [
            "string join([false,text])",
            "ends with(text,false)",
            "substring(text,false)",
        ] {
            let result = observe(expression);
            assert!(
                matches!(result,
            EvaluationOutcome::NullWithError(d) if d.code == "TYPE_MISMATCH"),
                "{expression}"
            );
        }
        let result = observe("union(items,false)");
        assert!(matches!(result,
        EvaluationOutcome::Invalid { error, .. } if error.code == "SUBSET_UNSUPPORTED"));
        for expression in [r#"starts with(text,"x")"#, r#"ends with(text,"x")"#] {
            let result = observe(expression);
            assert!(matches!(
                result,
                EvaluationOutcome::Value(Value::Boolean(true))
            ));
        }
    }
}

// Lookup admits key comparison work before returning the field.
#[test]
fn context_lookup_preserves_results_for_short_and_long_keys() {
    let env = Environment::new(["x", "key"]).unwrap();
    let program = env.compile("get value(x, key)").unwrap();
    let key = "a".repeat(16_384);
    let row = feelite::Entry {
        name: key.as_str().into(),
        value: Value::from(7),
    };
    let input = env
        .prepare_input([
            ("x", Value::new_context(vec![row]).unwrap()),
            ("key", Value::new_string(key.as_bytes()).unwrap()),
        ])
        .unwrap();
    evaluation_outcomes::assert_outcome(&program, Some(&input), |outcome| {
        assert!(matches!(outcome, EvaluationOutcome::Value(Value::Number(n))
            if n.to_decimal_text().unwrap() == "7"));
    });

    let small_key = "a";
    let small_input = env
        .prepare_input([
            (
                "x",
                Value::new_context(vec![feelite::Entry {
                    name: small_key.into(),
                    value: Value::from(7),
                }])
                .unwrap(),
            ),
            ("key", Value::new_string(small_key.as_bytes()).unwrap()),
        ])
        .unwrap();
    evaluation_outcomes::assert_outcome(&program, Some(&small_input), |outcome| {
        assert!(matches!(outcome, EvaluationOutcome::Value(Value::Number(n))
            if n.to_decimal_text().unwrap() == "7"));
    });
}

#[test]
fn constructed_entry_layout_preserves_kind_and_projection() {
    let context = EvaluationContext::new();
    let run = |source| {
        feelite::compile(source)
            .unwrap()
            .evaluate_with_context(None, &context)
            .unwrap()
    };
    assert!(matches!(
        run("context(get entries({alpha: 2})).alpha"),
        EvaluationOutcome::Value(Value::Number(n)) if n.to_decimal_text().unwrap() == "2"
    ));
    let EvaluationOutcome::Value(result) = run("get entries({alpha: 2}).key") else {
        panic!("entry records must remain context leaves in a member projection");
    };
    assert_eq!(result.as_list().unwrap()[0].as_str(), Some("alpha"));
}

#[test]
fn concatenated_layout_preserves_nested_member_values() {
    let value = feelite::compile("concatenate([[{a:2}], []], [{a:3}]).a")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"[[2],[],3]");
}

// Nulls add neither text nor separators.
#[test]
fn joined_text_skips_nulls_and_preserves_empty_strings() {
    let expression = r#"string join(concatenate([null,"é",null], ["x",null]), ":")"#;
    let program = feelite::compile(expression).unwrap();
    assert_eq!(program.evaluate_value().unwrap().as_str(), Some("é:x"));
}

// Result bytes include nested values and count each occurrence independently, even when it was
// read from the same binding.
#[test]
fn evaluation_memory_counts_new_rows_with_shared_children() {
    use feelite::RuntimeFailure;

    let env = Environment::new(["x"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            memory_bytes: 100 << 10,
            ..Default::default()
        });
    let input = env
        .prepare_input([("x", Value::new_string("a".repeat(1000).as_bytes()).unwrap())])
        .unwrap();
    let context = EvaluationContext::new();
    let once = env.compile("{z:x}").unwrap();
    assert!(matches!(
        once.evaluate_with_context(Some(&input), &context),
        Ok(EvaluationOutcome::Value(_))
    ));
    assert!(
        env.compile("for i in 1..800 return {z:x}")
            .unwrap()
            .evaluate_prepared_value(&input)
            .is_ok()
    );
    let twice = env.compile("[{z:x},{z:x}]").unwrap();
    let value = twice.evaluate_prepared_value(&input).unwrap();
    assert_eq!(value.as_list().unwrap().len(), 2);
    assert!(matches!(
        env.compile("for i in 1..3000 return {z:x}").unwrap().evaluate_with_context(Some(&input), &context),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"
    ));
}
