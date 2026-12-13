// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

use feelite::{
    CompileOptions, Environment, EvaluationContext, EvaluationOptions, EvaluationOutcome,
    EvaluationStop, RuntimeFailure, Value, compile,
};

#[test]
fn option_structs_have_exactly_these_fields() {
    let CompileOptions {
        source_id: _,
        max_source_bytes: _,
        max_depth: _,
    } = CompileOptions::default();
    let EvaluationOptions {
        max_steps: _,
        max_string_bytes: _,
        max_call_depth: _,
        max_items: _,
        max_value_bytes: _,
        max_operation_units: _,
    } = EvaluationOptions::default();
}

// Option and input identity errors remain distinct. Resource limits and cancellation can stop evaluation before work starts.
#[test]
fn options_identity_and_cancellation_are_invocation_local() {
    let environment = Environment::new(["x"]).unwrap();
    let foreign = Environment::new(["x"]).unwrap().prepare_input([]).unwrap();
    let own = environment
        .prepare_input([("x", Value::new_string(b"1234").unwrap())])
        .unwrap();
    let p = environment.compile("x").unwrap();
    let context = EvaluationContext::new();
    let invalid = EvaluationOptions {
        max_value_bytes: -1,
        ..EvaluationOptions::default()
    };
    assert!(matches!(
        p.evaluate_with_options(Some(&own), &context, invalid),
        Err(RuntimeFailure::InvalidOptions)
    ));
    assert!(matches!(
        p.evaluate_with_options(Some(&foreign), &context, EvaluationOptions::default()),
        Err(RuntimeFailure::EnvironmentMismatch)
    ));
    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert!(matches!(
        p.evaluate_with_options(Some(&own), &cancelled, EvaluationOptions::default()),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
    let fresh = EvaluationContext::new();
    assert_eq!(
        p.evaluate_prepared_value(&own).unwrap().as_str(),
        Some("1234")
    );
    let expr = compile("false or true").unwrap();
    assert!(matches!(
        expr.evaluate_with_options(None, &fresh, EvaluationOptions::default()),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
}

// Already-prepared values must also fit lower per-evaluation limits.
#[test]
fn prepared_values_are_checked_against_the_evaluations_lower_limits() {
    let environment = Environment::new(["x"]).unwrap();
    let input = environment
        .prepare_input([("x", Value::new_string(b"already prepared").unwrap())])
        .unwrap();
    // The expression returns a number, so only entry, not its output, can
    // reject the prepared string against the string-byte limit.
    let program = environment.compile("string length(x)").unwrap();
    let too_short = EvaluationOptions {
        max_string_bytes: 1,
        ..Default::default()
    };
    assert!(matches!(
        program.evaluate_with_options(Some(&input), &EvaluationContext::new(), too_short),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"
    ));
    evaluation_outcomes::assert_value(&program, Some(&input), |value| {
        assert_eq!(value.as_number().unwrap().to_decimal_text(8).unwrap(), "16");
    });
}

// A single list must fit its item limit; evaluation work has an independent limit.
#[test]
fn repeated_membership_returns_true() {
    let program = compile("(true in [true]) and (true in [true])").unwrap();
    evaluation_outcomes::assert_value(&program, None, |value| {
        assert_eq!(value.as_bool(), Some(true));
    });
}

// The value size limit applies to each value, not to everything one evaluation builds.
#[test]
fn repeated_membership_lists_fit_the_item_limit_individually() {
    let least_items = |source: &str| {
        let program = compile(source).unwrap();
        let permits = |max_items| match program.evaluate_with_options(
            None,
            &EvaluationContext::new(),
            EvaluationOptions {
                max_items,
                ..Default::default()
            },
        ) {
            Ok(EvaluationOutcome::Value(value)) => {
                assert_eq!(value.as_bool(), Some(true), "{source}");
                true
            }
            Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT" => false,
            other => panic!("{source}: {other:?}"),
        };
        let (mut lower, mut upper) = (1, 100_000);
        assert!(permits(upper), "{source}");
        while lower < upper {
            let middle = lower + (upper - lower) / 2;
            if permits(middle) {
                upper = middle;
            } else {
                lower = middle + 1;
            }
        }
        lower
    };
    assert_eq!(
        least_items("(true in [true]) and (true in [true])"),
        least_items("true in [true]"),
    );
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

fn regex_options(
    source: &str,
    opts: EvaluationOptions,
) -> Result<EvaluationOutcome, RuntimeFailure> {
    compile(source)
        .unwrap()
        .evaluate_with_options(None, &EvaluationContext::new(), opts)
}

#[test]
fn repeated_long_key_puts_are_limited_at_default_throughput() {
    let key = "k".repeat(60_000);
    for keys in [format!("\"{key}\""), format!("[\"{key}\"]")] {
        let source = format!(
            "{{k:{keys},r:count(for i in 1..12000 return count(get entries(context put({{}},k,true))))}}.r"
        );
        assert!(matches!(
            regex_options(&source, Default::default()),
            Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "context put"
        ));
    }
}

#[test]
fn regex_backtracking_is_refused_at_default_limits() {
    for (pattern, expected) in [("^(a|a)*b$", false), ("^a*$", true)] {
        let source = format!(r#"matches("{}", "{pattern}")"#, "a".repeat(16));
        assert!(matches!(
            regex_options(&source, EvaluationOptions::default()),
            Ok(EvaluationOutcome::Value(Value::Boolean(value))) if value == expected
        ));
    }
    let source = format!(r#"matches("{}", "^(a|a)*b$")"#, "a".repeat(30));
    assert!(matches!(
        regex_options(&source, EvaluationOptions::default()),
        Err(RuntimeFailure::Diagnostic(d))
            if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "matches"
    ));
}

// Differing carriage-return interpretations make the regex operation unsupported.
#[test]
fn regex_cr_equivalence_requires_matching_results() {
    for source in [r#"matches("\ra",".")"#, r#"matches("\ta",".")"#] {
        assert!(
            matches!(
                regex_options(source, Default::default()),
                Ok(EvaluationOutcome::Value(Value::Boolean(true)))
            ),
            "{source}"
        );
    }
    // Both examples consume all CRs. The explicit classes are independent
    // controls for the two possible meanings of the default-mode dot.
    let split = r#"split("\r\r\r","...|\r")"#;
    for (reference, expected) in [
        (r#"split("\r\r\r","[^\n]{3}|\r")"#, r#"["",""]"#),
        (r#"split("\r\r\r","[^\n\r]{3}|\r")"#, r#"["","","",""]"#),
    ] {
        let Ok(EvaluationOutcome::Value(value)) = regex_options(reference, Default::default())
        else {
            panic!("explicit control must be admitted: {reference}");
        };
        assert_eq!(value.to_json().unwrap(), expected.as_bytes());
    }
    for source in [r#"matches("\r",".")"#, r#"matches("a\rb","a.b")"#, split] {
        let result = regex_options(source, Default::default());
        assert!(
            matches!(result, Ok(EvaluationOutcome::Invalid {error,..})
            if error.code == "SUBSET_UNSUPPORTED" && error.span.start == 0 && error.span.end == source.len()),
            "{source}"
        );
    }
}

// The diagnostic for carriage-return disagreement points to the regex call, including a nested call.
#[test]
fn nested_unproven_cr_equivalence_keeps_actual_call_span_and_operation() {
    for (call, operation) in [
        (r#"matches("\r",".")"#.to_owned(), "matches"),
        (r#"split("\r\r\r","...|\r")"#.to_owned(), "split"),
        (
            format!(r#"replace("\r\r\r","...|\r","{}")"#, "x".repeat(64)),
            "replace",
        ),
    ] {
        for source in [
            format!("if {call} then 1 else 2"),
            format!("[{call}]"),
            format!("{{a: {call}}}.a"),
            format!("{{f: function() {call}, a: f()}}.a"),
            format!("for i in [1] return {call}"),
        ] {
            let start = source.find(&call).unwrap();
            let result = regex_options(&source, Default::default());
            let Ok(EvaluationOutcome::Invalid { error, .. }) = result else {
                panic!("expected a CR equivalence refusal: {source}: {result:?}");
            };
            assert_eq!(error.code, "SUBSET_UNSUPPORTED");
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

// Each individual configured limit can refuse the evaluation without publishing a partial
// result; no internal tariff is fixed.
#[test]
fn configured_limits_refuse_without_a_partial_result() {
    let context = EvaluationContext::new();
    for (source, options) in [
        (
            "[1,2,3,4,5,6,7,8]",
            EvaluationOptions {
                max_steps: 1,
                ..Default::default()
            },
        ),
        (
            "count([1,2,3,4,5,6,7,8])",
            EvaluationOptions {
                max_items: 1,
                ..Default::default()
            },
        ),
        (
            "[123]",
            EvaluationOptions {
                max_value_bytes: 1,
                ..Default::default()
            },
        ),
        (
            r#"string([1,2])"#,
            EvaluationOptions {
                max_string_bytes: 1,
                ..Default::default()
            },
        ),
        (
            "{f:function() 1,g:function() f(),h:function() g(),j:function() h(),result:j()}.result",
            EvaluationOptions {
                max_call_depth: 1,
                ..Default::default()
            },
        ),
    ] {
        let program = compile(source).unwrap();
        assert!(
            matches!(program.evaluate_with_options(None, &context, options),
            Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"),
            "{source}"
        );
    }

    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("string length(x)").unwrap();
    let input = env
        .prepare_input([("x", Value::String("a".repeat(8192).into()))])
        .unwrap();
    let options = EvaluationOptions {
        max_operation_units: 1,
        ..Default::default()
    };
    assert!(
        matches!(program.evaluate_with_options(Some(&input), &context, options),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT")
    );
    evaluation_outcomes::assert_value(&program, Some(&input), |value| {
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(8).unwrap(),
            "8192"
        );
    });
    let repeated_wide_power = "count(for i in 1..1000 return 0.1 ** 536870912)";
    let mut wide = vec![("**", repeated_wide_power.to_owned())];
    for (operation, n, body) in [
        ("stddev", 16, "stddev([tiny,1])"),
        ("mean", 18, "mean([tiny,1])"),
        (
            "stddev",
            14,
            "stddev(for i in 1..10000 return if modulo(i,2)=0 then tiny else i)",
        ),
    ] {
        use std::fmt::Write as _;
        let mut expression = "{a0:0.1".to_owned();
        for i in 1..=n {
            write!(expression, ",a{i}:a{}*a{}", i - 1, i - 1).unwrap();
        }
        write!(expression, ",tiny:a{n},result:{body}}}.result").unwrap();
        wide.push((operation, expression));
    }
    for (operation, expression) in wide {
        let result = compile(&expression).unwrap().evaluate();
        assert!(
            matches!(&result, Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == operation),
            "{operation}: {result:?}"
        );
    }
    for (source, options) in [
        (
            "[1,2]",
            feelite::CompileOptions {
                max_source_bytes: 1,
                ..Default::default()
            },
        ),
        (
            "((((((((1))))))))",
            feelite::CompileOptions {
                max_depth: 1,
                ..Default::default()
            },
        ),
    ] {
        assert!(
            matches!(
                feelite::compile_with_options(source.as_bytes(), options),
                Err(d) if d.code == "COMPILE_LIMIT"
            ),
            "{source}"
        );
    }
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
fn evaluation_limits_cannot_exceed_their_defaults() {
    let program = compile("1").unwrap();
    let context = EvaluationContext::new();
    let default = EvaluationOptions::default();
    for (field, default_limit) in [
        ("steps", 100_000),
        ("string bytes", 65_536),
        ("call depth", 128),
        ("items", 100_000),
        ("value bytes", 1 << 20),
        ("operation units", 1 << 20),
    ] {
        let with_limit = |n| {
            let mut options = default;
            match field {
                "steps" => options.max_steps = n,
                "string bytes" => options.max_string_bytes = n,
                "call depth" => options.max_call_depth = n,
                "items" => options.max_items = n,
                "value bytes" => options.max_value_bytes = n,
                _ => options.max_operation_units = n,
            }
            program.evaluate_with_options(None, &context, options)
        };
        assert!(
            matches!(with_limit(default_limit), Ok(EvaluationOutcome::Value(_))),
            "{field}"
        );
        assert!(
            matches!(
                with_limit(default_limit + 1),
                Err(RuntimeFailure::InvalidOptions)
            ),
            "{field}"
        );
    }
}

#[test]
fn context_keys_count_toward_the_value_byte_limit() {
    let program = compile(&format!("{{{}:null}}", "k".repeat(1000))).unwrap();
    assert!(program.evaluate_value().is_ok());
    let refused = program.evaluate_with_options(
        None,
        &EvaluationContext::new(),
        EvaluationOptions {
            max_value_bytes: 500,
            ..EvaluationOptions::default()
        },
    );
    assert!(matches!(refused, Err(RuntimeFailure::Diagnostic(error))
        if error.code == "RESOURCE_LIMIT" && error.operation.as_ref() == "{"));
}

// The regex producer's generated value must fit, including when a following builtin consumes
// it.
#[test]
fn regex_generated_values_cannot_exceed_their_limits() {
    for (source, operation, options) in [
        (
            r#"count(split("a,a,a",","))"#,
            "split",
            EvaluationOptions {
                max_items: 2,
                ..Default::default()
            },
        ),
        (
            r#"replace("abc",".","xy")"#,
            "replace",
            EvaluationOptions {
                max_value_bytes: 4,
                ..Default::default()
            },
        ),
    ] {
        let result = regex_options(source, options);
        assert!(
            matches!(&result, Err(RuntimeFailure::Diagnostic(d))
            if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == operation),
            "{source}: {result:?}"
        );
    }
    assert_eq!(
        compile(r#"count(split("a,a,a",","))"#)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        b"3"
    );
}

// The input of split is a string value, so a literal over the string limit is refused even
// though each piece would fit.
#[test]
fn split_input_literal_over_the_string_limit_is_refused() {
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
    assert!(matches!(
        regex_options(source, EvaluationOptions { max_string_bytes: 3, ..Default::default() }),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"
    ));
}
