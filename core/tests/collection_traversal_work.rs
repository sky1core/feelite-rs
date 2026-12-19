// SPDX-License-Identifier: Apache-2.0
use feelite::{
    Environment, EvaluationContext, EvaluationOutcome, EvaluationStop, RuntimeFailure, Value,
};

fn evaluate(source: &str, input: Value) -> Value {
    let env = Environment::new(["x"]).unwrap();
    let input = env.prepare_input([("x", input)]).unwrap();
    let program = env.compile(source).unwrap();
    let result = program.evaluate_with_context(Some(&input), &EvaluationContext::new());
    let Ok(EvaluationOutcome::Value(value)) = result else {
        panic!("{source}: {result:?}");
    };
    value
}

fn assert_number(source: &str, value: &Value, expected: &str) {
    assert_eq!(
        value.as_number().unwrap().to_decimal_text().unwrap(),
        expected,
        "{source}"
    );
}

#[test]
fn collection_builders_handle_nested_small_and_large_values() {
    for n in [10, 99_000] {
        let nested = Value::new_list(vec![Value::Null; n]).unwrap();
        let input = Value::new_list(vec![nested]).unwrap();
        for (source, expected) in [
            ("count(reverse(x))", "1"),
            ("count(append(x,null))", "2"),
            ("count(x[not(item instance of number)])", "1"),
        ] {
            assert_number(source, &evaluate(source, input.clone()), expected);
        }

        let booleans = Value::new_list(vec![Value::Boolean(false); n]).unwrap();
        assert_eq!(evaluate("x", booleans).as_list().unwrap().len(), n);
    }
}

// Pre-cancellation prevents evaluation independently of collection size.
#[test]
fn large_flat_reverse_and_filter_keep_counts_and_cancel_independently() {
    const COUNT: usize = 99_000;
    let list = Value::new_list(vec![Value::Boolean(true); COUNT]).unwrap();
    let env = Environment::new(["x"]).unwrap();
    let input = env.prepare_input([("x", list.clone())]).unwrap();
    for source in ["count(reverse(x))", "count(x[item])"] {
        assert_number(source, &evaluate(source, list.clone()), "99000");
        let program = env.compile(source).unwrap();
        let (context, signal) = EvaluationContext::cancellable();
        signal.cancel();
        assert!(matches!(
            program.evaluate_with_context(Some(&input), &context),
            Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
        ));
    }
}

#[test]
fn concatenate_large_arity_retains_the_empty_result() {
    const N: usize = 10_000;
    let source = format!("count(concatenate({}))", vec!["[]"; N].join(","));
    assert_number(&source, &evaluate(&source, Value::Null), "0");
}

// Every concatenate argument must be a list.
#[test]
fn concatenate_checks_the_last_variadic_argument() {
    let repeated = vec!["[]"; 999].join(",");
    let source = |tail| format!("concatenate({repeated},{tail})");
    let accepted = feelite::compile(&source("[]"))
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(accepted.to_json().unwrap(), b"[]");
    let rejected = feelite::compile(&source("false"))
        .unwrap()
        .evaluate()
        .unwrap();
    assert!(matches!(rejected, EvaluationOutcome::Invalid { error, .. }
        if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "concatenate"));
}

// Cancellation and expiry are checked at evaluation boundaries.
#[test]
fn boolean_list_evaluation_reports_cancellation_and_expiry() {
    use feelite::{EvaluationStop, RuntimeFailure};

    let env = Environment::new(["x"]).unwrap();
    let list = Value::new_list(vec![Value::Boolean(true); 80_000]).unwrap();
    let input = env.prepare_input([("x", list)]).unwrap();
    let program = env.compile("all(x)").unwrap();
    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    let expired = EvaluationContext::new().with_deadline(std::time::Instant::now());
    for (context, expected) in [
        (cancelled, EvaluationStop::Cancelled),
        (expired, EvaluationStop::DeadlineExceeded),
    ] {
        assert!(matches!(
            program.evaluate_with_context(Some(&input), &context),
            Err(RuntimeFailure::Stopped(stop)) if stop == expected
        ));
    }
}

// A non-Boolean/non-null item is a type mismatch.
#[test]
fn boolean_calls_reject_a_non_boolean_at_the_end() {
    let prefix = vec!["true"; 1023].join(",");
    for (source, operation) in [
        (format!("all({prefix},1)"), "all"),
        (format!("any([{prefix},1])"), "any"),
    ] {
        let program = feelite::compile(&source).unwrap();
        assert!(
            matches!(program.evaluate().unwrap(), EvaluationOutcome::NullWithError(error)
            if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == operation)
        );
    }
}

// Flatten must traverse nested list cursors without manufacturing rows for empty containers.
#[test]
fn flatten_keeps_only_leaves_across_a_deep_cursor_chain() {
    for (inner, expected) in [("", "[]"), ("1,2", "[1,2]")] {
        let expr = format!("flatten({}{inner}{})", "[".repeat(96), "]".repeat(96));
        let value = feelite::compile(&expr).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json().unwrap(), expected.as_bytes());
    }
}

#[test]
fn distinct_values_of_repeated_nulls_succeeds_at_default_limits() {
    assert_number(
        "distinct repeated nulls",
        &evaluate(
            "count(distinct values(for i in 1..1500 return null))",
            Value::Null,
        ),
        "1",
    );
}

#[test]
fn distinct_values_of_unique_numbers_succeeds_at_default_limits() {
    assert_number(
        "distinct unique numbers",
        &evaluate(
            "count(distinct values(for i in 1..2000 return i))",
            Value::Null,
        ),
        "2000",
    );
}

#[test]
fn union_of_repeated_nulls_and_empty_list_succeeds_at_default_limits() {
    assert_number(
        "union repeated nulls",
        &evaluate(
            "count(union(for i in 1..2000 return null, []))",
            Value::Null,
        ),
        "1",
    );
}

#[test]
fn large_distinct_and_union_preserve_the_first_occurrence() {
    let rows = Value::new_list((0..4096).rev().map(Value::from).collect()).unwrap();
    for source in ["distinct values(x)", "union([], x, [0], x)"] {
        let result = evaluate(source, rows.clone());
        let items = result.as_list().unwrap();
        assert_eq!(items.len(), 4096, "{source}");
        for (i, item) in items.iter().enumerate() {
            assert_number(source, item, &(4095 - i).to_string());
        }
    }
}

#[test]
fn duplicate_heavy_distinct_and_union_preserve_a_single_null() {
    let rows = Value::new_list(vec![Value::Null; 16384]).unwrap();
    for source in ["distinct values(x)", "union(x, [], x)"] {
        let result = evaluate(source, rows.clone());
        assert!(matches!(result.as_list(), Some([Value::Null])), "{source}");
    }
}

#[test]
fn distinct_and_union_compare_nested_values_and_retain_the_first_key_order() {
    let left = r#"{z:[1.00,{k:-0.0}],a:"α"}"#;
    let equal = r#"{a:"α",z:[1,{k:0}]}"#;
    let different = r#"{a:"α",z:[1,{k:"0"}]}"#;
    let expected =
        r#"[{"z":[1,{"k":0}],"a":"α"},{"a":"α","z":[1,{"k":"0"}]},[0,1],[1,0],null,false,0]"#;
    for source in [
        format!(
            "distinct values([{left},{equal},{different},[0,1],[1,0],null,false,0,[0.0,1],null])"
        ),
        format!("union([{left}],[],[{equal},{different},[0,1],[1,0]],[null,false,0,[0.0,1],null])"),
    ] {
        let result = evaluate(&source, Value::Null);
        assert_eq!(result.to_json().unwrap(), expected.as_bytes(), "{source}");
    }
}

#[test]
fn collection_order_and_scalar_index_misses() {
    for (source, expected) in [
        ("concatenate([1,2,1],[2,3])", b"[1,2,1,2,3]".as_slice()),
        ("index of([1,2,1],3)", b"[]".as_slice()),
        ("index of([true,true,true],true)", b"[1,2,3]".as_slice()),
    ] {
        let value = feelite::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json().unwrap(), expected, "{source}");
    }
}

#[test]
fn boolean_list_operations_handle_many_identical_elements() {
    for (source, input, expected) in [("all(x)", true, true), ("any(x)", false, false)] {
        let values = Value::new_list(vec![Value::Boolean(input); 100]).unwrap();
        assert_eq!(evaluate(source, values).as_bool(), Some(expected));
    }
}

// A generated list that exceeds the value size limit returns an error, not a partially
// populated list.
#[test]
fn growing_collection_result_fails_without_partial_output() {
    let row = "for i in 1..100 return i";
    let source = format!("concatenate({row},{row},{row})");
    let program = feelite::compile(&source).unwrap();
    let value = program.evaluate_value().unwrap();
    assert_eq!(value.as_list().unwrap().len(), 300);
    let env = Environment::new(["rows"]).unwrap();
    let input = env
        .prepare_input([("rows", Value::new_list(vec![Value::Null; 33334]).unwrap())])
        .unwrap();
    assert!(matches!(
        env.compile("concatenate(rows,rows,rows)").unwrap().evaluate_prepared(&input),
        Err(RuntimeFailure::Diagnostic(d))
            if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "concatenate"
    ));
}

// An out-of-range integer position is an ordinary error, but a fractional position is outside
// the subset.
#[test]
fn sublist_distinguishes_fractional_and_unrepresentable_positions() {
    let wide = "(18446744073709551616*18446744073709551616*18446744073709551616)";
    for position in ["-9223372036854775808".to_owned(), format!("-{wide}")] {
        let source = format!("sublist([1],{position})");
        assert!(matches!(
            feelite::compile(&source).unwrap().evaluate(),
            Ok(EvaluationOutcome::NullWithError(d))
                if d.code == "INVALID_ARGUMENT" && d.operation.as_ref() == "sublist"
        ));
    }
    let source = format!("sublist([1],{wide}*0.1)");
    assert!(matches!(
        feelite::compile(&source).unwrap().evaluate(),
        Ok(EvaluationOutcome::Invalid { error, .. })
            if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "sublist"
    ));
    let value = feelite::compile("sublist([1,2,3],-3.000)")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json().unwrap(), b"[1,2,3]");
}
