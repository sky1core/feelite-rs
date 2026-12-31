// SPDX-License-Identifier: Apache-2.0
#[path = "support/throughput.rs"]
mod throughput;
use feelite::{
    Entry, Environment, EvaluationContext, EvaluationOutcome, RuntimeFailure, Value, compile,
};
use throughput::wide_lookup;

fn entry(name: &str, value: Value) -> Entry {
    Entry {
        name: name.into(),
        value,
    }
}

fn context(rows: Vec<Entry>) -> Value {
    Value::new_context(rows).unwrap()
}

fn entry_record(key: &str, value: Value) -> Value {
    context(vec![
        entry("key", Value::String(key.into())),
        entry("value", value),
    ])
}

fn value(outcome: EvaluationOutcome) -> Value {
    let EvaluationOutcome::Value(value) = outcome else {
        panic!("expected a value, got {outcome:?}");
    };
    value
}

fn evaluate(source: &str) -> EvaluationOutcome {
    compile(source).unwrap().evaluate().unwrap()
}

fn assert_invalid_argument(outcome: EvaluationOutcome, operation: &str) {
    assert!(
        matches!(&outcome, EvaluationOutcome::NullWithError(error)
            if error.code == "INVALID_ARGUMENT" && error.operation.as_ref() == operation),
        "{outcome:?}"
    );
}

fn assert_unsupported(outcome: EvaluationOutcome, operation: &str) {
    assert!(
        matches!(&outcome, EvaluationOutcome::Invalid { error, .. }
            if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == operation),
        "{outcome:?}"
    );
}

#[test]
fn get_value_matches_only_the_complete_key() {
    let prefix = "a".repeat(511);
    let key = format!("{prefix}e");
    let rows = context(vec![
        entry(&format!("{prefix}b"), Value::Boolean(false)),
        entry(&key, Value::Boolean(true)),
    ]);
    let env = Environment::new(["x", "key"]).unwrap();
    let p = env.compile("get value(x,key)").unwrap();
    for (name, expected) in [
        (&*key, b"true".as_slice()),
        (&*prefix, b"null"),
        ("absent", b"null"),
    ] {
        let input = env
            .prepare_input([("x", rows.clone()), ("key", Value::String(name.into()))])
            .unwrap();
        let output = value(p.evaluate_prepared(&input).unwrap());
        assert_eq!(output.to_json(usize::MAX).unwrap(), expected);
    }
}

#[test]
fn get_entries_turns_context_keys_into_strings_and_keeps_values() {
    let source = "get entries({long_context_key:true})";
    let p = compile(source).unwrap();
    let output = value(p.evaluate().unwrap());
    assert_eq!(
        output.to_json(usize::MAX).unwrap(),
        br#"[{"key":"long_context_key","value":true}]"#
    );
    let name = "x".repeat(80_000);
    let rows = context(vec![entry(&name, Value::Boolean(true))]);
    let env = Environment::new(["rows"]).unwrap();
    let input = env.prepare_input([("rows", rows)]).unwrap();
    let output = env
        .compile("get entries(rows)")
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    assert_eq!(
        output.as_list().unwrap()[0].get("key").unwrap().as_str(),
        Some(name.as_str())
    );
}

#[test]
fn lookup_and_projection_find_long_and_short_keys() {
    let env = Environment::new(["x", "many"]).unwrap();
    for (prefix, count) in [
        ("a".to_owned(), 3),
        ("a".to_owned(), 129),
        ("a".repeat(190), 129),
    ] {
        let root = context(
            (0..count)
                .map(|i| entry(&format!("{prefix}{i:04}"), Value::Boolean(i + 1 == count)))
                .collect(),
        );
        let many = Value::new_list(vec![root.clone(), root.clone()]).unwrap();
        let input = env.prepare_input([("x", root), ("many", many)]).unwrap();
        let last = format!("{prefix}{:04}", count - 1);
        for (source, expected) in [
            (format!(r#"get value(x,"{last}")"#), b"true".as_slice()),
            (format!("many.{last}"), b"[true,true]".as_slice()),
        ] {
            let output = value(
                env.compile(&source)
                    .unwrap()
                    .evaluate_prepared(&input)
                    .unwrap(),
            );
            assert_eq!(output.to_json(usize::MAX).unwrap(), expected, "{source}");
        }
    }
}

#[test]
fn context_put_replaces_a_nested_value_with_a_scalar() {
    assert_eq!(
        value(evaluate(r#"context put({flag:{nested:null}},"flag",true)"#))
            .to_json(usize::MAX)
            .unwrap(),
        br#"{"flag":true}"#
    );
}

#[test]
fn nested_put_replaces_the_leaf_for_short_and_long_keys() {
    let env = Environment::new(["root", "keys"]).unwrap();
    let p = env.compile("context put(root,keys,true)").unwrap();
    for (key, depth) in [("a".to_owned(), 1), ("a".repeat(768), 6)] {
        let root = (0..depth).fold(Value::Null, |child, _| context(vec![entry(&key, child)]));
        let keys = Value::new_list(vec![Value::String(key.as_str().into()); depth]).unwrap();
        let input = env
            .prepare_input([("root", root.clone()), ("keys", keys)])
            .unwrap();
        let output = value(p.evaluate_prepared(&input).unwrap());
        let leaf = |mut v: Value| {
            for _ in 0..depth {
                let [row] = v.as_entries().unwrap() else {
                    panic!("each ancestor must have exactly one row");
                };
                assert_eq!(row.name.as_ref(), key);
                v = row.value.clone();
            }
            v
        };
        assert!(leaf(root).is_null());
        assert_eq!(leaf(output).as_bool(), Some(true));
    }
}

#[test]
fn extending_context_preserves_existing_short_and_long_keys() {
    let env = Environment::new(["x"]).unwrap();
    let p = env.compile(r#"context put(x,"z",true)"#).unwrap();
    for existing in ["a".to_owned(), "a".repeat(1024)] {
        let input = env
            .prepare_input([("x", context(vec![entry(&existing, Value::Null)]))])
            .unwrap();
        let result = value(p.evaluate_prepared(&input).unwrap());
        assert_eq!(
            result.to_json(usize::MAX).unwrap(),
            format!(r#"{{"{existing}":null,"z":true}}"#).as_bytes()
        );
    }
}

#[test]
fn context_merge_preserves_key_order_and_uses_last_value() {
    let prefix = "a".repeat(256);
    let a = format!("{prefix}a");
    let b = format!("{prefix}b");
    let first = context(vec![entry(&b, Value::Null), entry(&a, Value::Null)]);
    let second = context(vec![entry(&b, Value::Boolean(true))]);
    let env = Environment::new(["x", "y"]).unwrap();
    let input = env.prepare_input([("x", first), ("y", second)]).unwrap();
    let output = value(
        env.compile("context merge([x,y])")
            .unwrap()
            .evaluate_prepared(&input)
            .unwrap(),
    );
    assert_eq!(
        output.to_json(usize::MAX).unwrap(),
        format!(r#"{{"{b}":true,"{a}":null}}"#).as_bytes()
    );
    assert_invalid_argument(evaluate("context merge([null])"), "context merge");
}

#[test]
fn context_from_entries_preserves_rows_and_rejects_bad_record_shapes() {
    let output = value(evaluate(
        r#"context([{key:"b",value:null},{key:"a",value:true}])"#,
    ));
    assert_eq!(
        output.to_json(usize::MAX).unwrap(),
        br#"{"b":null,"a":true}"#
    );
    for source in [
        "context([null])",
        r#"context([{key:"a"}])"#,
        "context([{key:null,value:null}])",
    ] {
        assert_invalid_argument(evaluate(source), "context");
    }
}

#[test]
fn context_from_entries_rejects_an_unsupported_key() {
    assert_unsupported(
        evaluate(r#"context([{key:"bad-key",value:false}])"#),
        "context",
    );
}

#[test]
fn an_incomplete_entry_record_is_reported_before_its_key_is_checked() {
    for key in ["ok", "", "bad-key"] {
        for record in [
            format!(r#"{{key:"{key}"}}"#),
            format!(r#"{{key:"{key}",extra:0}}"#),
            format!(r#"{{extra:0,key:"{key}"}}"#),
        ] {
            assert_invalid_argument(evaluate(&format!("context([{record}])")), "context");
        }
    }
    for record in [
        r#"{key:"bad-key",value:1,extra:0}"#,
        r#"{extra:0,value:1,key:"bad-key"}"#,
        r#"{value:1,extra:0,key:"bad-key"}"#,
    ] {
        assert_unsupported(evaluate(&format!("context([{record}])")), "context");
    }
}

#[test]
fn context_from_entries_rejects_a_duplicate_key() {
    for source in [
        r#"context([{key:"a",value:false},{key:"a",value:true}])"#,
        r#"context([{key:"a",value:true},{key:"a",value:true}])"#,
    ] {
        assert_invalid_argument(evaluate(source), "context");
    }
}

#[test]
fn a_later_invalid_row_does_not_publish_a_partial_context() {
    for (source, operation) in [
        (r#"context([{key:"a",value:true},null])"#, "context"),
        ("context merge([{a:true},null])", "context merge"),
    ] {
        assert_invalid_argument(evaluate(source), operation);
    }
}

#[test]
fn invalid_entry_rows_keep_their_diagnostics_before_valid_rows() {
    let env = Environment::new(["rows"]).unwrap();
    let p = env.compile("context(rows)").unwrap();
    for (bad, invalid_key) in [
        (entry_record("-", Value::Null), true),
        (
            context(vec![entry("key", Value::String("ok".into()))]),
            false,
        ),
    ] {
        for count in [0, 2_047] {
            let rows = std::iter::once(bad.clone())
                .chain((0..count).map(|i| entry_record(&format!("k{i:04}"), Value::Null)))
                .collect();
            let input = env
                .prepare_input([("rows", Value::new_list(rows).unwrap())])
                .unwrap();
            let outcome = p.evaluate_prepared(&input).unwrap();
            if invalid_key {
                assert_unsupported(outcome, "context");
            } else {
                assert_invalid_argument(outcome, "context");
            }
        }
    }
}

#[test]
fn context_builtins_preserve_shallow_and_shared_nested_values() {
    let env = Environment::new(["xs"]).unwrap();
    let nested = context(vec![
        entry(&"a".repeat(8_192), Value::Boolean(true)),
        entry("key", Value::String("x".repeat(16_384).into())),
    ]);
    let run = |source, record: Value, count| {
        let xs = Value::new_list(vec![record; count]).unwrap();
        let input = env.prepare_input([("xs", xs)]).unwrap();
        value(
            env.compile(source)
                .unwrap()
                .evaluate_prepared(&input)
                .unwrap(),
        )
    };

    for count in [1, 8] {
        let output = run(
            "context merge(xs)",
            context(vec![entry("selected", Value::Null)]),
            count,
        );
        assert_eq!(output.to_json(usize::MAX).unwrap(), br#"{"selected":null}"#);
    }
    let output = run(
        "context merge(xs)",
        context(vec![entry("selected", nested.clone())]),
        8,
    );
    assert_eq!(
        output.get("selected").unwrap().to_json(usize::MAX).unwrap(),
        nested.to_json(usize::MAX).unwrap()
    );

    let output = run("context(xs)", entry_record("selected", Value::Null), 1);
    assert_eq!(output.to_json(usize::MAX).unwrap(), br#"{"selected":null}"#);
    let output = run("context(xs)", entry_record("selected", nested.clone()), 1);
    assert_eq!(
        output.get("selected").unwrap().to_json(usize::MAX).unwrap(),
        nested.to_json(usize::MAX).unwrap()
    );
}

#[test]
fn context_put_preserves_rows_and_checks_result_memory() {
    let source =
        r#"{o:{original:false},p:context put(o,"original",true),q:context put(o,"inserted",true)}"#;
    assert_eq!(
        value(evaluate(source)).to_json(usize::MAX).unwrap(),
        br#"{"o":{"original":false},"p":{"original":true},"q":{"original":false,"inserted":true}}"#
    );
    let chunk = Value::new_string(&vec![b'x'; 60_000]).unwrap();
    let original = context(vec![
        entry("original", Value::Boolean(false)),
        entry("retained", Value::new_list(vec![chunk; 10]).unwrap()),
    ]);
    let env =
        Environment::new(["rows"])
            .unwrap()
            .with_evaluation_limits(feelite::EvaluationLimits {
                memory_bytes: 64,
                ..Default::default()
            });
    let input = env.prepare_input([("rows", original)]).unwrap();
    for source in [
        r#"context put(rows,"inserted",rows.retained)"#,
        r#"context put(rows,"original",rows.retained)"#,
    ] {
        let result = env.compile(source).unwrap().evaluate_prepared(&input);
        assert!(matches!(result, Err(RuntimeFailure::Diagnostic(error))
            if error.code == "RESOURCE_LIMIT" && error.operation.as_ref() == "context put"));
    }
}

#[test]
fn context_put_preserves_existing_rows_and_appends_new_key() {
    let original = context(
        (0..256)
            .map(|i| entry(&format!("key_{i}"), Value::Null))
            .collect(),
    );
    let env = Environment::new(["x"]).unwrap();
    let input = env.prepare_input([("x", original.clone())]).unwrap();
    let p = env.compile(r#"context put(x,"new_key",true)"#).unwrap();
    let output = value(p.evaluate_prepared(&input).unwrap());
    let rows = output.as_entries().unwrap();
    assert_eq!(rows.len(), 257);
    for (actual, original) in rows.iter().zip(original.as_entries().unwrap()) {
        assert_eq!(actual.name, original.name);
        assert!(actual.value.is_null());
    }
    assert_eq!(&*rows.last().unwrap().name, "new_key");
    assert_eq!(rows.last().unwrap().value.as_bool(), Some(true));
}

// A list of keys replaces the selected existing nested value.
#[test]
fn context_put_replaces_an_existing_nested_leaf() {
    let result = value(evaluate(r#"context put({a:{b:0}},["a","b"],1)"#));
    assert_eq!(result.to_json(usize::MAX).unwrap(), br#"{"a":{"b":1}}"#);
}

#[test]
fn context_put_distinguishes_invalid_child_and_cancellation() {
    assert_invalid_argument(
        evaluate(r#"context put({a:null},["a","b"],null)"#),
        "context put",
    );
    let (runtime, signal) = EvaluationContext::cancellable();
    signal.cancel();
    let p = compile(r#"context put({a:{}},["a","b"],null)"#).unwrap();
    assert!(matches!(
        p.evaluate_with_context(None, &runtime),
        Err(RuntimeFailure::Cancelled)
    ));
}

#[test]
fn context_put_rejects_invalid_selectors_and_children() {
    let env = Environment::new(["c"]).unwrap();
    let wide = context(
        (0..2_048)
            .map(|i| entry(&format!("k{i:04}"), Value::Null))
            .collect(),
    );
    let input = env.prepare_input([("c", wide)]).unwrap();
    let run = |source| {
        env.compile(source)
            .unwrap()
            .evaluate_prepared(&input)
            .unwrap()
    };
    assert_eq!(
        value(run(r#"get value(context put(c,"k0000",0),"k0000")"#))
            .to_json(usize::MAX)
            .unwrap(),
        b"0"
    );
    for source in [r#"context put(c,"-",0)"#, r#"context put(c,["-","x"],0)"#] {
        assert_unsupported(run(source), "context put");
    }
    assert_invalid_argument(run(r#"context put(c,["k0000","x"],0)"#), "context put");
}

// A throughput refusal publishes no partial value.
fn assert_throughput_refusal(result: Result<EvaluationOutcome, RuntimeFailure>, operation: &str) {
    assert!(
        matches!(&result, Err(RuntimeFailure::Diagnostic(error))
            if error.code == "RESOURCE_LIMIT" && error.operation.as_ref() == operation),
        "{result:?}",
    );
}

#[test]
fn lookup_returns_the_exact_last_value_after_shared_prefixes_and_many_rows() {
    let env = Environment::new(["rows", "key"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            data_units: 1 << 20,
            ..Default::default()
        });
    let program = env.compile("get value(rows,key)").unwrap();
    let prefix = "a".repeat(511);
    let rows = context(
        (b'b'..=b'e')
            .map(|tail| {
                entry(
                    &format!("{prefix}{}", char::from(tail)),
                    Value::from(i64::from(tail)),
                )
            })
            .collect(),
    );
    for (key, expected) in [
        (format!("{prefix}e"), b"101".as_slice()),
        ("short".into(), b"null"),
    ] {
        let input = env
            .prepare_input([("rows", rows.clone()), ("key", Value::String(key.into()))])
            .unwrap();
        assert_eq!(
            value(program.evaluate_prepared(&input).unwrap())
                .to_json(usize::MAX)
                .unwrap(),
            expected
        );
    }

    let rows = context(
        (0..=64)
            .map(|i| entry(&format!("row{i}"), Value::Boolean(i == 64)))
            .collect(),
    );
    let input = env
        .prepare_input([("rows", rows), ("key", Value::String("row64".into()))])
        .unwrap();
    assert_eq!(
        value(program.evaluate_prepared(&input).unwrap()).as_bool(),
        Some(true)
    );
    let (wide, key) = wide_lookup(18_000);
    let input = env
        .prepare_input([
            ("rows", wide),
            ("key", Value::new_string(key.as_bytes()).unwrap()),
        ])
        .unwrap();
    assert_throughput_refusal(program.evaluate_prepared(&input), "get value");
}

#[test]
fn ordered_context_merge_refuses_when_the_input_exceeds_throughput() {
    let env = Environment::new(["xs"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            data_units: 1 << 16,
            ..Default::default()
        });
    let merge = env.compile("context merge(xs)").unwrap();
    let prefix = "a".repeat(256);
    let a = format!("{prefix}a");
    let b = format!("{prefix}b");
    let first = context(vec![entry(&b, Value::Null), entry(&a, Value::Null)]);
    let second = context(vec![entry(&b, Value::Boolean(true))]);
    let input = env
        .prepare_input([("xs", Value::new_list(vec![first, second]).unwrap())])
        .unwrap();
    assert_eq!(
        merge
            .evaluate_prepared_value(&input)
            .unwrap()
            .get(&b)
            .unwrap()
            .as_bool(),
        Some(true)
    );
    let row = context(vec![entry(
        "key",
        Value::new_string(&vec![b'x'; 60_000]).unwrap(),
    )]);
    let input = env
        .prepare_input([("xs", Value::new_list(vec![row; 9]).unwrap())])
        .unwrap();
    let repeated = env
        .compile("for i in 1..1200 return context merge(xs) instance of string")
        .unwrap();
    assert_throughput_refusal(repeated.evaluate_prepared(&input), "context merge");
}

#[test]
fn context_operations_preserve_exactly_one_selected_row() {
    let env = Environment::new(["xs"]).unwrap();
    let merge = env.compile("context merge(xs)").unwrap();
    let from = env.compile("context(xs)").unwrap();
    let deep = context(vec![
        entry(&"a".repeat(8_192), Value::Boolean(true)),
        entry("key", Value::String("x".repeat(16_384).into())),
    ]);
    for payload in [Value::Null, deep] {
        let selected = context(vec![entry("selected", payload.clone())]);
        let record = context(vec![
            entry("key", Value::String("selected".into())),
            entry("value", payload),
        ]);
        for (program, rows) in [
            (&merge, vec![selected.clone(), selected.clone()]),
            (&from, vec![record]),
        ] {
            let input = env
                .prepare_input([("xs", Value::new_list(rows).unwrap())])
                .unwrap();
            assert_eq!(
                value(program.evaluate_prepared(&input).unwrap())
                    .to_json(usize::MAX)
                    .unwrap(),
                selected.to_json(usize::MAX).unwrap()
            );
        }
    }
}

// An entry list with a duplicate key does not produce a context.
#[test]
fn repeated_entry_key_is_invalid_even_when_the_first_value_is_null() {
    let program =
        feelite::compile(r#"context([{key:"same",value:null},{key:"same",value:true}])"#).unwrap();
    let outcome = program.evaluate().unwrap();
    assert!(
        matches!(&outcome, EvaluationOutcome::NullWithError(error)
            if error.code == "INVALID_ARGUMENT" && error.operation.as_ref() == "context"),
        "{outcome:?}",
    );
}

#[test]
fn context_put_appends_the_new_entry_after_the_existing_row() {
    let program = compile(r#"context put({a:true},"b",false)"#).unwrap();
    assert_eq!(
        value(program.evaluate().unwrap())
            .to_json(usize::MAX)
            .unwrap(),
        br#"{"a":true,"b":false}"#
    );
}

#[test]
fn cancelled_context_put_does_not_report_the_invalid_child() {
    let (runtime, signal) = EvaluationContext::cancellable();
    let program = compile(r#"context put({a:null},["a","b"],null)"#).unwrap();
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_context(None, &runtime),
        Err(RuntimeFailure::Cancelled)
    ));
}

#[test]
fn context_merge_retains_insertion_order_on_replacement() {
    let first = "a_long_key_whose_bytes_are_already_owned";
    let second = "another_long_shared_name";
    let before = context(vec![
        entry(first, Value::Null),
        entry(second, Value::Boolean(false)),
    ]);
    let replacement = context(vec![entry(first, Value::Boolean(true))]);
    let env = Environment::new(["x", "y"]).unwrap();
    let input = env
        .prepare_input([("x", before), ("y", replacement)])
        .unwrap();
    let outcome = env
        .compile("context merge([x,y])")
        .unwrap()
        .evaluate_prepared(&input)
        .unwrap();
    let EvaluationOutcome::Value(value) = outcome else {
        panic!("context merge must produce a context");
    };
    assert_eq!(
        value.to_json(usize::MAX).unwrap(),
        br#"{"a_long_key_whose_bytes_are_already_owned":true,"another_long_shared_name":false}"#
    );
}

#[test]
fn context_entries_keep_source_order() {
    let source = r#"context([{key:"z",value:false},{value:true,key:"a"},{key:"m",value:null}])"#;
    let value = compile(source).unwrap().evaluate_value().unwrap();
    let [first, second, third] = value.as_entries().unwrap() else {
        panic!("expected three rows");
    };
    assert_eq!(first.name.as_ref(), "z");
    assert_eq!(first.value.as_bool(), Some(false));
    assert_eq!(second.name.as_ref(), "a");
    assert_eq!(second.value.as_bool(), Some(true));
    assert_eq!(third.name.as_ref(), "m");
    assert!(matches!(third.value, Value::Null));
}

#[test]
fn get_entries_checks_generated_memory() {
    let program = compile("get entries({aa:true})").unwrap();
    assert_eq!(
        program
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        br#"[{"key":"aa","value":true}]"#
    );
    let env = Environment::new(["xs"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            memory_bytes: 512,
            ..Default::default()
        });
    let item_rows = context(
        (0..33334)
            .map(|i| entry(&format!("k{i}"), Value::Null))
            .collect(),
    );
    let byte_rows = context(
        (0..16)
            .map(|i| {
                entry(
                    &format!("k{i:02}"),
                    Value::new_string(&vec![b'a'; 65532]).unwrap(),
                )
            })
            .collect(),
    );
    for rows in [item_rows, byte_rows] {
        let input = env.prepare_input([("xs", rows)]).unwrap();
        let result = env
            .compile("get entries(xs)")
            .unwrap()
            .evaluate_prepared(&input);
        assert!(
            matches!(&result, Err(RuntimeFailure::Diagnostic(d))
            if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "get entries"),
            "{result:?}"
        );
    }
}
