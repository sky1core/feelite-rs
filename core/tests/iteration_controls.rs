// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::Value;
use rounded_slash::compile_rounded as compile;

// Repeated Boolean row scans fit the default work limit.
#[test]
fn repeated_boolean_list_scans_fit_the_default_work_limit() {
    let env = feelite::Environment::new(["xs"]).unwrap();
    for (op, flag) in [("all", true), ("any", false)] {
        let input = env
            .prepare_input([(
                "xs",
                Value::new_list(vec![Value::Boolean(flag); 16_384]).unwrap(),
            )])
            .unwrap();
        let program = env
            .compile(&format!("for i in 1..64 return {op}(xs)"))
            .unwrap();
        let result = program.evaluate_prepared_value(&input).unwrap();
        let rows = result.as_list().unwrap();
        assert_eq!(rows.len(), 64);
        assert!(rows.iter().all(|row| row.as_bool() == Some(flag)));
    }
}

fn render(value: &Value) -> String {
    match value {
        Value::Null => "null".to_owned(),
        Value::Number(number) => format!("n:{}", number.to_decimal_text().unwrap()),
        Value::Boolean(boolean) => format!("b:{boolean}"),
        Value::List(values) => format!(
            "[{}]",
            values
                .as_slice()
                .iter()
                .map(render)
                .collect::<Vec<_>>()
                .join(",")
        ),
        _ => panic!("unexpected value variant"),
    }
}

#[test]
fn bounded_padded_range_preserves_values() {
    let factor = format!("1.{}", "0".repeat(26));
    let source = format!("for x in ({factor} * {factor})..3 return x");
    let program = compile(&source).unwrap();
    // (10^26 * 10^-26)^2 is exactly one, so the inclusive range is 1, 2, 3.
    evaluation_outcomes::assert_value(&program, None, |value| {
        assert_eq!(render(value), "[n:1,n:2,n:3]");
    });
}

// Iteration accepts lists and integer ranges.
#[test]
fn iteration_results_remain_exact() {
    for (source, expected) in [
        ("for x in [1, 2, 3] return x", "[n:1,n:2,n:3]"),
        ("for x in 1..3 return x", "[n:1,n:2,n:3]"),
        (
            "for x in [1, 2] return for y in [3, 4] return x+y",
            "[[n:4,n:5],[n:5,n:6]]",
        ),
    ] {
        let program = compile(source).unwrap();
        evaluation_outcomes::assert_value(&program, None, |value| {
            assert_eq!(render(value), expected);
        });
    }
}

#[test]
fn quantified_iteration_stops_before_visiting_later_rows() {
    use feelite::{EvaluationContext, EvaluationOutcome};
    let context = EvaluationContext::new();
    for (source, expected) in [
        (
            "some x in [1, 2, 3] satisfies if x=1 then true else div(1,0)=1",
            true,
        ),
        (
            "every x in [1, 2, 3] satisfies if x=1 then false else div(1,0)=1",
            false,
        ),
    ] {
        let outcome = compile(source)
            .unwrap()
            .evaluate_with_context(None, &context)
            .unwrap();
        assert!(
            matches!(outcome, EvaluationOutcome::Value(Value::Boolean(actual)) if actual==expected)
        );
    }
}

// The limits on items and bytes of a produced list apply to the logical value independently of its
// backing allocation.
#[test]
fn wide_range_preserves_all_nine_rows() {
    let text = "x".repeat(80);
    let program = compile(&format!(
        r#"for x in 999999999999999991..999999999999999999 return "{text}""#
    ))
    .unwrap();
    let value = program.evaluate_value().unwrap();
    let rows = value.as_list().unwrap();
    assert_eq!(rows.len(), 9);
    let result = compile(&format!(
        r#"for x in 100000000000000000000..100000000000000000008 return "{text}""#
    ))
    .unwrap()
    .evaluate();
    assert!(
        matches!(result,Ok(feelite::EvaluationOutcome::Invalid{error,..}) if error.code=="SUBSET_UNSUPPORTED")
    );
    assert!(rows.iter().all(|v| v.as_str() == Some(text.as_str())));
}

// Either nonnumeric endpoint is outside the iteration domain, including a list with one numeric
// element.
#[test]
fn nonnumeric_iteration_endpoints_report_a_type_error() {
    use feelite::EvaluationOutcome;

    let diagnose = |endpoints: &str, refused: &str| {
        let source = format!("for i in {endpoints} return i");
        let start = source.find(refused).unwrap();
        let program = feelite::compile(&source).unwrap();
        let mut diagnostic = None;
        evaluation_outcomes::assert_outcome(&program, None, |outcome| {
            let EvaluationOutcome::NullWithError(error) = outcome else {
                panic!("{source}: expected null with a diagnostic, got {outcome:?}");
            };
            assert_eq!(
                error.span.start..error.span.end,
                start..start + refused.len(),
                "{source}"
            );
            assert_eq!(
                (error.span.line, error.span.column),
                (1, start + 1),
                "{source}"
            );
            diagnostic = Some(error.clone());
        });
        diagnostic.unwrap()
    };
    let expected = diagnose("[1,2]..3", "[1,2]");
    assert_eq!(expected.code, "TYPE_MISMATCH");
    assert_eq!(expected.operation.as_ref(), "for");
    for (endpoints, refused) in [
        ("[1]..3", "[1]"),
        ("1..[3]", "[3]"),
        ("[1]..[3]", "[1]"),
        ("\"a\"..3", "\"a\""),
        (r#"null.."a""#, r#""a""#),
        (r#""a"..null"#, r#""a""#),
        ("true..3", "true"),
    ] {
        let diagnostic = diagnose(endpoints, refused);
        assert_eq!(diagnostic.code, expected.code, "{endpoints}");
        assert_eq!(diagnostic.operation, expected.operation, "{endpoints}");
        assert_eq!(diagnostic.message, expected.message, "{endpoints}");
        assert_eq!(diagnostic.cause, expected.cause, "{endpoints}");
        assert_eq!(diagnostic.source_id(), expected.source_id(), "{endpoints}");
    }

    for endpoints in ["null..3", "1..null"] {
        let program = feelite::compile(&format!("for i in {endpoints} return i")).unwrap();
        evaluation_outcomes::assert_value(&program, None, |value| assert!(value.is_null()));
    }

    let program = feelite::compile("for i in 1.5..null return i").unwrap();
    evaluation_outcomes::assert_outcome(&program, None, |outcome| {
        assert!(
            matches!(outcome, feelite::EvaluationOutcome::Invalid { error, .. }
                if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "for"),
            "{outcome:?}"
        );
    });

    let program = feelite::compile("for i in 1..3 return i").unwrap();
    evaluation_outcomes::assert_value(&program, None, |value| {
        assert_eq!(render(value), "[n:1,n:2,n:3]");
    });
}

#[test]
fn generated_iteration_list_cannot_hide_its_limits() {
    use feelite::{Environment, RuntimeFailure};
    let env = Environment::new(["text", "items"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            memory_bytes: 1024,
            ..Default::default()
        });
    let input = env
        .prepare_input([
            ("text", Value::new_string(&vec![b'x'; 65536]).unwrap()),
            (
                "items",
                Value::new_list(vec![Value::Boolean(true); 10]).unwrap(),
            ),
        ])
        .unwrap();
    for (source, normal_json, too_large) in [
        (
            "count(for x in 1..17 return true)",
            b"17".as_slice(),
            "count(for x in 1..9091 return items)",
        ),
        (
            r#"count(for x in [true,false] return "123456789")"#,
            b"2".as_slice(),
            "count(for x in 1..150 return text)",
        ),
        (
            r#"for x in [true,false] return "123456789""#,
            br#"["123456789","123456789"]"#.as_slice(),
            "for x in 1..150 return text",
        ),
        (
            r#"{xs:[true,false],r:for x in xs return "123456789"}.r"#,
            br#"["123456789","123456789"]"#.as_slice(),
            "{xs:for x in 1..150 return x,r:for x in xs return text}.r",
        ),
    ] {
        assert_eq!(
            compile(source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .to_json(usize::MAX)
                .unwrap(),
            normal_json
        );
        let result = env.compile(too_large).unwrap().evaluate_prepared(&input);
        assert!(
            matches!(&result,Err(RuntimeFailure::Diagnostic(d)) if d.code=="RESOURCE_LIMIT" && d.operation.as_ref()=="for"),
            "{too_large}: {result:?}"
        );
    }
}
