// SPDX-License-Identifier: Apache-2.0
#[path = "support/throughput.rs"]
mod throughput;
use throughput::wide_lookup;
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

use feelite::{Entry, Environment, EvaluationContext, EvaluationOutcome, Value};

fn render(value: &Value) -> String {
    match value {
        Value::Null => "null".to_owned(),
        Value::Boolean(b) => format!("b:{b}"),
        Value::Number(n) => format!("n:{}", n.to_decimal_text().unwrap()),
        Value::List(rows) => format!(
            "[{}]",
            rows.as_slice()
                .iter()
                .map(render)
                .collect::<Vec<_>>()
                .join(",")
        ),
        _ => panic!("an unexpected value shape"),
    }
}

// Prepared projections, filters and conditions use the same field values.
#[test]
fn prepared_projection_and_filter_handle_large_contexts() {
    let env = Environment::new(["x"]).unwrap();
    let mut entries: Vec<_> = (0..90_000)
        .map(|i| Entry {
            name: format!("k{i:05}").into(),
            value: Value::Null,
        })
        .collect();
    entries.push(Entry {
        name: "target".into(),
        value: Value::Boolean(true),
    });
    let input = env
        .prepare_input([("x", Value::new_context(entries).unwrap())])
        .unwrap();
    let context = EvaluationContext::new();
    let cases = [
        ("x.k00000", "null"),
        ("x.target", "b:true"),
        (r#"get value(x,"target")"#, "b:true"),
        ("[x].target", "[b:true]"),
        ("count([x][item.target])", "n:1"),
        ("if x.target then abs(1) else 2", "n:1"),
    ];
    for (src, expected) in cases {
        let program = env.compile(src).unwrap();
        let outcome = program
            .evaluate_with_context(Some(&input), &context)
            .unwrap();
        assert!(
            matches!(outcome, EvaluationOutcome::Value(ref v) if render(v) == expected),
            "{src}"
        );
    }
}

// An absent field projects to null in each context list element.
// The output row limit applies even when there are no keys.
#[test]
fn empty_context_projection_admits_the_actual_output_work() {
    let env = Environment::new(["records"]).unwrap();
    let program = env.compile("records.x").unwrap();
    let empty = Value::new_context(Vec::new()).unwrap();
    let flat = Value::new_list(vec![empty; 129]).unwrap();
    for depth in [1, 2] {
        let input = if depth == 1 {
            flat.clone()
        } else {
            Value::new_list(vec![flat.clone(), flat.clone()]).unwrap()
        };
        let prepared = env.prepare_input([("records", input)]).unwrap();
        let nulls = |input: &Value| {
            input
                .as_list()
                .is_some_and(|rows| rows.len() == 129 && rows.iter().all(Value::is_null))
        };
        evaluation_outcomes::assert_value(&program, Some(&prepared), |result| {
            if depth == 1 {
                assert!(nulls(result));
            } else {
                assert!(
                    result
                        .as_list()
                        .is_some_and(|rows| rows.len() == 2 && rows.iter().all(nulls))
                );
            }
        });
    }
}

// A context lookup stops at the field without traversing any field's payload.
#[test]
fn member_projection_does_not_depend_on_unselected_payloads() {
    let env = Environment::new(["records"]).unwrap();
    let runtime = EvaluationContext::new();
    let input = |n| {
        env.prepare_input([(
            "records",
            Value::new_list(vec![
                Value::new_context(vec![
                    Entry {
                        name: "payload".into(),
                        value: Value::new_list(vec![Value::Null; n]).unwrap(),
                    },
                    Entry {
                        name: "x".into(),
                        value: Value::Boolean(true),
                    },
                ])
                .unwrap(),
            ])
            .unwrap(),
        )])
        .unwrap()
    };
    let short = input(1);
    let long = input(16_384);
    for (expression, expected) in [("records.x", "[b:true]"), ("records.missing", "[null]")] {
        let program = env.compile(expression).unwrap();
        for input in [&short, &long] {
            let result = program
                .evaluate_with_context(Some(input), &runtime)
                .unwrap();
            assert!(matches!(result, EvaluationOutcome::Value(v) if render(&v) == expected));
        }
    }
}

// Non-null scalar receivers are unsupported in filters and iteration.
#[test]
fn a_scalar_from_nested_filters_is_refused_by_the_construct_that_reads_it() {
    for (input, operation) in [
        ("[[1]] [1] [1] [1]", "["),
        ("for x in [1] [1] return x", "for"),
    ] {
        let actual = feelite::compile(input).unwrap().evaluate().unwrap();
        let EvaluationOutcome::Invalid { error, .. } = actual else {
            panic!("scalar source was not rejected: {actual:?}");
        };
        assert_eq!(error.code, "SUBSET_UNSUPPORTED");
        assert_eq!(error.operation.as_ref(), operation);
    }
}

#[test]
fn nested_filters_keep_their_value_without_copying_source_spans() {
    let depth = 56;
    let source = format!(
        "{}1{}{}",
        "[".repeat(depth),
        "]".repeat(depth),
        "[1]".repeat(depth)
    );
    let value = feelite::compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(render(&value), "n:1");
}

#[test]
fn context_lookup_and_projections_select_the_last_full_key() {
    let prefix = "k".repeat(128);
    let key = format!("{prefix}127");
    let rows = Value::new_context(
        (0..128)
            .map(|index| Entry {
                name: format!("{prefix}{index:03}").into(),
                value: Value::Boolean(index == 127),
            })
            .collect(),
    )
    .unwrap();
    let list = Value::new_list(vec![rows.clone(), rows.clone()]).unwrap();
    let env = Environment::new(["x", "xs", "key"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            data_units: 1 << 20,
            ..Default::default()
        });
    let input = env
        .prepare_input([
            ("x", rows),
            ("xs", list),
            ("key", Value::String(key.clone().into())),
        ])
        .unwrap();
    for (source, expected) in [
        ("get value(x,key)".to_owned(), b"true".as_slice()),
        (format!("x.{key}"), b"true"),
        (format!("xs.{key}"), b"[true,true]"),
    ] {
        let program = env.compile(&source).unwrap();
        let output = program.evaluate_prepared(&input).unwrap();
        let EvaluationOutcome::Value(output) = output else {
            panic!("expected a value for {source}: {output:?}");
        };
        assert_eq!(output.to_json(usize::MAX).unwrap(), expected, "{source}");
    }
    let (wide, key) = wide_lookup(18_000);
    let input = env
        .prepare_input([
            ("x", wide.clone()),
            ("xs", Value::new_list(vec![wide.clone(), wide]).unwrap()),
            ("key", Value::new_string(key.as_bytes()).unwrap()),
        ])
        .unwrap();
    for source in [
        "get value(x,key)".to_owned(),
        format!("x.{key}"),
        format!("xs.{key}"),
    ] {
        let result = env.compile(&source).unwrap().evaluate_prepared(&input);
        assert!(
            matches!(&result, Err(feelite::RuntimeFailure::Diagnostic(error))
                if error.code == "RESOURCE_LIMIT"),
            "{source}: {result:?}"
        );
    }
}
