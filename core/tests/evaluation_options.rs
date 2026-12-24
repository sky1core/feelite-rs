// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

use feelite::{
    CompileOptions, Entry, Environment, EvaluationContext, EvaluationOutcome, RuntimeFailure,
    Value, ValueBuildError, compile, compile_with_options,
};

#[test]
fn compile_options_only_control_source_id() {
    let CompileOptions { source_id } = CompileOptions {
        source_id: b"rule-42",
    };
    let program = compile_with_options(b"1", CompileOptions { source_id }).unwrap();
    assert_eq!(program.source_ref().source_id(), "rule-42");
}

#[test]
fn input_identity_and_cancellation_are_invocation_local() {
    let environment = Environment::new(["x"]).unwrap();
    let foreign = Environment::new(["x"]).unwrap().prepare_input([]).unwrap();
    let own = environment
        .prepare_input([("x", Value::new_string(b"1234").unwrap())])
        .unwrap();
    let program = environment.compile("x").unwrap();
    assert!(matches!(
        program.evaluate_with_context(Some(&foreign), &EvaluationContext::new()),
        Err(RuntimeFailure::EnvironmentMismatch)
    ));
    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_context(Some(&own), &cancelled),
        Err(RuntimeFailure::Cancelled)
    ));
    assert_eq!(
        program.evaluate_prepared_value(&own).unwrap().as_str(),
        Some("1234")
    );
    let fresh = EvaluationContext::new();
    assert!(matches!(
        compile("false or true")
            .unwrap()
            .evaluate_with_context(None, &fresh),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
}

#[test]
fn fixed_string_limit_applies_before_input_preparation() {
    let environment = Environment::new(["x"]).unwrap();
    let text = "a".repeat(64 * 1024);
    let input = environment
        .prepare_input([("x", Value::new_string(text.as_bytes()).unwrap())])
        .unwrap();
    let program = environment.compile("string length(x)").unwrap();
    evaluation_outcomes::assert_value(&program, Some(&input), |value| {
        assert_eq!(value.to_json().unwrap(), b"65536");
    });
    let oversized = text + "a";
    assert!(matches!(
        Value::new_string(oversized.as_bytes()),
        Err(ValueBuildError::ResourceLimit)
    ));
}

// A single list must fit its item limit; evaluation work has an independent limit.
#[test]
fn repeated_membership_returns_true() {
    let program = compile("(true in [true]) and (true in [true])").unwrap();
    evaluation_outcomes::assert_value(&program, None, |value| {
        assert_eq!(value.as_bool(), Some(true));
    });
}

#[test]
fn repeated_membership_lists_fit_the_item_limit_individually() {
    let env = Environment::new(["xs"]).unwrap();
    let xs = Value::new_list(vec![Value::Boolean(true); 60_000]).unwrap();
    let input = env.prepare_input([("xs", xs)]).unwrap();
    for source in ["true in xs", "(true in xs) and (true in xs)"] {
        let program = env.compile(source).unwrap();
        evaluation_outcomes::assert_value(&program, Some(&input), |value| {
            assert_eq!(value.as_bool(), Some(true), "{source}");
        });
    }
}

// A type test returns a Boolean when admitted and a resource refusal when the operation limit is too low.
#[test]
fn instance_of_preserves_null_and_nonnull_results() {
    for (source, expected) in [
        ("null instance of Null", true),
        ("null instance of number", false),
        ("1 instance of number", true),
        ("1 instance of Null", false),
    ] {
        let program = compile(source).unwrap();
        evaluation_outcomes::assert_value(&program, None, |value| {
            assert_eq!(value.as_bool(), Some(expected), "{source}");
        });
    }
}

fn evaluate(source: &str) -> Result<EvaluationOutcome, RuntimeFailure> {
    compile(source).unwrap().evaluate()
}

#[test]
fn looking_up_a_key_in_empty_contexts_does_not_read_its_contents() {
    let env = Environment::new(["rows", "key"]).unwrap();
    let empty = Value::new_context(vec![]).unwrap();
    let rows = Value::new_list(vec![empty; 8192]).unwrap();
    let key = "k".repeat(60_000);
    let input = env
        .prepare_input([
            ("rows", rows),
            ("key", Value::new_string(key.as_bytes()).unwrap()),
        ])
        .unwrap();
    for (source, len) in [
        (format!("rows.{key}"), 8192),
        (
            "for i in 1..12000 return get value({},key)".to_owned(),
            12_000,
        ),
    ] {
        let result = env
            .compile(&source)
            .unwrap()
            .evaluate_prepared_value(&input)
            .unwrap();
        let values = result.as_list().unwrap();
        assert_eq!(values.len(), len);
        assert!(values.iter().all(|v| matches!(v, Value::Null)));
    }
}

#[test]
fn repeated_long_key_puts_are_limited_at_default_throughput() {
    let key = "k".repeat(60_000);
    for keys in [format!("\"{key}\""), format!("[\"{key}\"]")] {
        let source = format!(
            "{{k:{keys},r:count(for i in 1..12000 return count(get entries(context put({{}},k,true))))}}.r"
        );
        assert!(matches!(
            evaluate(&source),
            Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "context put"
        ));
    }
}

#[test]
fn repeated_replace_limits_pattern_reads_without_a_match() {
    let spaces = " ".repeat(48_000);
    let source =
        format!(r#"{{p:"{spaces}z", n:count(for i in 1..10000 return replace("a",p,"","x"))}}.n"#);
    assert!(matches!(
        evaluate(&source),
        Err(RuntimeFailure::Diagnostic(d))
            if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "replace"
    ));
}

#[test]
fn regex_backtracking_is_refused_at_default_limits() {
    for (pattern, expected) in [("^(a|a)*b$", false), ("^a*$", true)] {
        let source = format!(r#"matches("{}", "{pattern}")"#, "a".repeat(16));
        assert!(matches!(
            evaluate(&source),
            Ok(EvaluationOutcome::Value(Value::Boolean(value))) if value == expected
        ));
    }
    let source = format!(r#"matches("{}", "^(a|a)*b$")"#, "a".repeat(30));
    assert!(matches!(
        evaluate(&source),
        Err(RuntimeFailure::Diagnostic(d))
            if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "matches"
    ));
}

#[test]
fn regex_dot_obeys_line_breaks_and_flags() {
    for (source, expected) in [
        (r#"matches("\ra",".")"#, "true"),
        (r#"matches("\ta",".")"#, "true"),
        (r#"matches("\r",".")"#, "false"),
        (r#"matches("\n",".")"#, "false"),
        (r#"matches("a\rb","a.b")"#, "false"),
        (r#"matches("a\rb","a.b","imx")"#, "false"),
        (r#"matches("a\rb","a.b","s")"#, "true"),
        (r#"matches("\n",".","s")"#, "true"),
        (r#"replace("a\rb","a.b","X")"#, r#""a\rb""#),
        (r#"replace("a\rb","a.b","X","s")"#, r#""X""#),
        (r#"split("\r\r\r","[^\n]{3}|\r")"#, r#"["",""]"#),
        (r#"split("\r\r\r","[^\n\r]{3}|\r")"#, r#"["","","",""]"#),
        (r#"split("\r\r\r","...|\r")"#, r#"["","","",""]"#),
    ] {
        let Ok(EvaluationOutcome::Value(value)) = evaluate(source) else {
            panic!("expected a value: {source}");
        };
        assert_eq!(value.to_json().unwrap(), expected.as_bytes(), "{source}");
    }
}

#[test]
fn nested_regex_errors_keep_call_span_and_operation() {
    for (call, operation) in [
        (r#"matches("\r","(")"#, "matches"),
        (r#"split("\r\r\r","(")"#, "split"),
        (r#"replace("\r\r\r","(","x")"#, "replace"),
    ] {
        for source in [
            format!("if {call} then 1 else 2"),
            format!("[{call}]"),
            format!("{{a: {call}}}.a"),
            format!("{{f: function() {call}, a: f()}}.a"),
            format!("for i in [1] return {call}"),
        ] {
            let start = source.find(call).unwrap();
            let result = evaluate(&source);
            let Ok(EvaluationOutcome::NullWithError(error)) = result else {
                panic!("expected an invalid pattern: {source}: {result:?}");
            };
            assert_eq!(error.code, "INVALID_ARGUMENT");
            assert_eq!(error.cause.as_ref(), "XPath2.0/FORX0002");
            assert_eq!(error.operation.as_ref(), operation);
            assert_eq!(
                (error.span.start, error.span.end),
                (start, start + call.len())
            );
        }
    }
}

#[test]
fn supported_regex_results_preserve_item_and_text_values() {
    let parts = compile(r#"split("a,a,a",",")"#)
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(parts.to_json().unwrap(), br#"["a","a","a"]"#);
    let value = compile(r#"replace("abc",".","xy")"#)
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.as_str(), Some("xyxyxy"));
}

#[test]
fn numeric_string_values_are_exact() {
    for (source, expected) in [
        ("string(1+2)", "3".to_owned()),
        ("string(3)", "3".to_owned()),
        ("string((2**100)+1)", ((1u128 << 100) + 1).to_string()),
    ] {
        evaluation_outcomes::assert_value(&compile(source).unwrap(), None, |value| {
            assert_eq!(value.as_str(), Some(expected.as_str()))
        });
    }
}

#[test]
fn fixed_limits_refuse_without_a_partial_result() {
    let normal = "count(for i in 1..100 return i > 0)";
    assert_eq!(
        compile(normal)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        b"100"
    );
    let env = Environment::new(["xs"]).unwrap();
    let rows = Value::new_list(vec![Value::Boolean(false); 1_500]).unwrap();
    let rows = env.prepare_input([("xs", rows)]).unwrap();
    let constant_body_rows = env
        .compile("some x in xs satisfies (some y in xs satisfies false)")
        .unwrap();
    assert!(matches!(constant_body_rows.evaluate_prepared(&rows),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"
            && d.message.as_ref() == "evaluated expression limit exceeded"));

    let program = env.compile("count(concatenate(xs,xs))").unwrap();
    for (items, fits) in [(45_000, true), (60_000, false)] {
        let list = Value::new_list(vec![Value::Null; items]).unwrap();
        let input = env.prepare_input([("xs", list)]).unwrap();
        if fits {
            evaluation_outcomes::assert_value(&program, Some(&input), |value| {
                assert_eq!(value.to_json().unwrap(), b"90000");
            });
        } else {
            assert!(matches!(program.evaluate_prepared(&input),
                Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "concatenate"));
        }
    }

    let repeated_wide_power = "count(for i in 1..1000 return 0.1 ** 536870912)";
    assert!(matches!(
        evaluate(repeated_wide_power),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "**"
    ));

    let tiny = format!("0.{}1", "0".repeat(37));
    let items = (0..512)
        .map(|i| {
            if i % 2 == 0 {
                Value::new_number(&tiny).unwrap()
            } else {
                Value::from(i)
            }
        })
        .collect();
    let input = env
        .prepare_input([("xs", Value::new_list(items).unwrap())])
        .unwrap();
    for operation in ["stddev", "mean"] {
        let program = env.compile(&format!("{operation}(xs) > 0")).unwrap();
        evaluation_outcomes::assert_value(&program, Some(&input), |value| {
            assert_eq!(value.as_bool(), Some(true));
        });
    }
}

#[test]
fn compile_uses_fixed_source_and_tree_depth_limits() {
    let small = format!("{}2{}", "abs(".repeat(32), ")".repeat(32));
    assert_eq!(
        compile(&small)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        b"2"
    );
    for source in [
        format!("/*{}*/1", "x".repeat(66_000)),
        format!("{}2{}", "abs(".repeat(180), ")".repeat(180)),
    ] {
        assert!(matches!(compile(&source), Err(d) if d.code == "COMPILE_LIMIT"));
    }
}

#[test]
fn nonrecursive_calls_are_not_subject_to_a_separate_depth_limit() {
    let mut fields = vec!["f0:function() 1".to_owned()];
    for i in 1..=150 {
        fields.push(format!("f{i}:function() f{}()", i - 1));
    }
    fields.push("result:f150()".to_owned());
    let source = format!("{{{}}}.result", fields.join(","));
    assert_eq!(
        compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        b"1"
    );
}

#[test]
fn equality_pairs_corresponding_values() {
    let env = Environment::new(["xs"]).unwrap();
    let prefix = "a".repeat(296);
    let values = (0..3000)
        .map(|index| Value::String(format!("{prefix}{index:04}").into()))
        .collect::<Vec<_>>();
    let input = env
        .prepare_input([("xs", Value::new_list(values).unwrap())])
        .unwrap();
    for source in ["xs = xs", "is(xs,xs)"] {
        let result = env.compile(source).unwrap().evaluate_prepared(&input);
        assert!(
            matches!(result, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn empty_capture_replacement_produces_empty_text() {
    let program = compile(r#"replace("aaaa", "(a)()", "$2$2")"#).unwrap();
    assert_eq!(program.evaluate_value().unwrap().as_str(), Some(""));
}

#[test]
fn context_keys_count_toward_the_value_byte_limit() {
    let env = Environment::new(["x"]).unwrap();
    let entries = (0..16)
        .map(|i| Entry {
            name: format!("k{i}{}_", "k".repeat(64_000)).into(),
            value: Value::Null,
        })
        .collect();
    let input = env
        .prepare_input([("x", Value::new_context(entries).unwrap())])
        .unwrap();
    let existing = env
        .compile("count(get entries(context put(x,get entries(x)[1].key,null)))")
        .unwrap();
    evaluation_outcomes::assert_value(&existing, Some(&input), |value| {
        assert_eq!(value.to_json().unwrap(), b"16");
    });
    let new_key = env
        .compile(r#"count(get entries(context put(x,get entries(x)[1].key+"z",null)))"#)
        .unwrap();
    assert!(matches!(new_key.evaluate_prepared(&input),
        Err(RuntimeFailure::Diagnostic(error))
        if error.code == "RESOURCE_LIMIT" && error.operation.as_ref() == "context put"));
}

#[test]
fn regex_generated_values_cannot_exceed_their_limits() {
    assert_eq!(
        compile(r#"count(split("a,a,a",","))"#)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        b"3"
    );

    let env = Environment::new(["x"]).unwrap();
    let program = env.compile(r#"replace(x,".","xxxx")"#).unwrap();
    for (count, fits) in [(16_000, true), (16_500, false)] {
        let text = "a".repeat(count);
        let input = env
            .prepare_input([("x", Value::new_string(text.as_bytes()).unwrap())])
            .unwrap();
        if fits {
            evaluation_outcomes::assert_value(&program, Some(&input), |value| {
                assert_eq!(value.as_str(), Some("xxxx".repeat(count).as_str()));
            });
        } else {
            assert!(matches!(program.evaluate_prepared(&input),
                Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "replace"));
        }
    }
}

#[test]
fn split_does_not_consume_an_oversized_intermediate_string() {
    let source = r#"split("éxé", "x")"#;
    assert_eq!(
        compile(source)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        "[\"é\",\"é\"]".as_bytes()
    );
    let env = Environment::new(["x"]).unwrap();
    let text = "éxé".repeat(7_000);
    let input = env
        .prepare_input([("x", Value::new_string(text.as_bytes()).unwrap())])
        .unwrap();
    let program = env.compile(r#"split(x+x,"x")"#).unwrap();
    assert!(matches!(program.evaluate_prepared(&input),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "+"));
}
