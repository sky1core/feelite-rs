// SPDX-License-Identifier: Apache-2.0
use feelite::{
    CompileOptions, DivisionMode, Environment, EvaluationOutcome, Value, compile,
    compile_with_options,
};

#[test]
fn prepared_and_constructed_lists_publish_the_same_value() {
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("x").unwrap();
    for (rows, source, expected) in [
        (vec![Value::from(1)], "[1]", &b"[1]"[..]),
        (
            vec![Value::Null, Value::Boolean(true)],
            "[null,true]",
            &b"[null,true]"[..],
        ),
    ] {
        let input = env
            .prepare_input([("x", Value::new_list(rows).unwrap())])
            .unwrap();
        let prepared = program.evaluate_prepared_value(&input).unwrap();
        let constructed = compile(source).unwrap().evaluate_value().unwrap();
        for value in [prepared, constructed] {
            assert_eq!(value.to_json(usize::MAX).unwrap(), expected);
        }
    }
}

#[test]
fn iteration_transforms_prepared_rows_without_changing_the_input() {
    let env = Environment::new(["xs"]).unwrap();
    let rows = Value::new_list(vec![1.into(), 2.into(), 3.into()]).unwrap();
    let input = env.prepare_input([("xs", rows.clone())]).unwrap();
    let program = env.compile("for x in xs return x*2").unwrap();
    let value = program.evaluate_prepared_value(&input).unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"[2,4,6]");
    assert_eq!(rows.to_json(usize::MAX).unwrap(), b"[1,2,3]");
}

// Ascending ranges allow integer endpoints and reject nonintegral ones.
#[test]
fn exact_integer_ranges_and_endpoint_domain_are_independent() {
    let program = compile("for x in 1..10 return x").unwrap();
    let value = program.evaluate_value().unwrap();
    assert_eq!(
        value.to_json(usize::MAX).unwrap(),
        b"[1,2,3,4,5,6,7,8,9,10]"
    );
    assert!(
        matches!(compile("for x in 1.5..2 return x").unwrap().evaluate(),
        Ok(EvaluationOutcome::Invalid { error, .. }) if error.code == "SUBSET_UNSUPPORTED")
    );
}

// Zero raised to zero is outside the supported power domain and has no numeric result.
#[test]
fn zero_to_the_zero_is_an_unsupported_power_domain() {
    assert!(matches!(compile("0**0").unwrap().evaluate(),
        Ok(EvaluationOutcome::Invalid { error, .. })
            if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "**"));
}

#[test]
fn integer_ranges_advance_exactly_at_both_magnitude_edges() {
    const LOW: &str = "999999999999999998";
    const HIGH: &str = "999999999999999999";
    for (start, end) in [
        (LOW.to_owned(), HIGH.to_owned()),
        (format!("-{HIGH}"), format!("-{LOW}")),
        ("-1".to_owned(), "0".to_owned()),
    ] {
        let program = compile(&format!("for x in {start} .. {end} return x")).unwrap();
        let EvaluationOutcome::Value(Value::List(rows)) = program.evaluate().unwrap() else {
            panic!("range {start}..{end} did not produce a list");
        };
        let [Value::Number(first), Value::Number(second)] = rows.as_slice() else {
            panic!("range {start}..{end} did not advance exactly once");
        };
        assert_eq!(first.to_decimal_text().unwrap(), start);
        assert_eq!(second.to_decimal_text().unwrap(), end);
    }
}

#[test]
fn numeric_output_preserves_all_digits() {
    let decimal = "12345678901234567890123456789012345678";
    for source in [decimal.to_owned(), format!("if true then {decimal} else 2")] {
        let program = compile(&source).unwrap();
        assert_eq!(
            program
                .evaluate_value()
                .unwrap()
                .as_number()
                .unwrap()
                .to_decimal_text()
                .unwrap(),
            decimal
        );
    }
}

#[test]
fn filter_retains_every_matching_value() {
    let program = compile("(for i in 1..8 return i)[item > 2]").unwrap();
    assert_eq!(
        program
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"[3,4,5,6,7,8]"
    );
}

#[test]
fn context_string_preserves_rendered_text() {
    let program = compile("string({a:1,b:[1,2]})").unwrap();
    assert_eq!(
        program.evaluate_value().unwrap().as_str(),
        Some("{ a : 1, b : [ 1, 2 ] }")
    );
}

// Exact division rejects nonterminating quotients and preserves diagnostic source data.
#[test]
fn exact_division_rejects_a_nonterminating_quotient_and_preserves_source_attribution() {
    let program = compile_with_options(
        b"1/3",
        CompileOptions {
            source_id: b"division check",
        },
    )
    .unwrap();
    let Ok(EvaluationOutcome::NullWithError(d)) = program.evaluate() else {
        panic!("one third is not an exact finite decimal");
    };
    assert_eq!(d.code, "INVALID_NUMBER");
    assert_eq!(d.operation.as_ref(), "/");
    assert_eq!(d.span.start..d.span.end, 0..3);
    assert_eq!(d.source_id(), "division check");
    assert_eq!(
        compile("1/8")
            .unwrap()
            .evaluate_value()
            .unwrap()
            .as_number()
            .unwrap()
            .to_decimal_text()
            .unwrap(),
        "0.125"
    );
}

// These operations require numeric inputs. Square root rejects negatives,
// logarithm rejects nonpositive values, and exp(100) is out of range
// before and after rounding.
#[test]
fn transcendental_domains_have_semantic_failures() {
    for (source, code, operation) in [
        ("sqrt(-1)", "INVALID_ARGUMENT", "sqrt"),
        ("log(0)", "INVALID_ARGUMENT", "log"),
        ("log(-1)", "INVALID_ARGUMENT", "log"),
        ("exp(100)", "NUMBER_OVERFLOW", "exp"),
    ] {
        assert!(
            matches!(compile(source).unwrap().evaluate(),
            Ok(EvaluationOutcome::NullWithError(d))
                if d.code == code && d.operation.as_ref() == operation),
            "{source}"
        );
    }
    for source in ["sqrt(null)", "log(null)", "exp(null)"] {
        assert!(
            matches!(
                compile(source).unwrap().evaluate(),
                Ok(EvaluationOutcome::Value(Value::Null))
            ),
            "{source}"
        );
    }
}

#[test]
fn wide_sqrt_errors_keep_the_boundary_that_detected_them() {
    const WIDE_A: &str = "sqrt((10**37)*(10**37)*(10**37))";
    const WIDE_B: &str = "sqrt((2.00**126)*(2.00**126)*10)";
    const CAUSE: &str = "DMN-1.6/numeric-semantics";
    let storable = "sqrt(2*10**37*10**37)";
    for scale in [19, 38] {
        let env = Environment::from_declarations_with_division([], DivisionMode::DivRound, scale)
            .unwrap();
        for (expression, operation, start, end) in [
            (WIDE_A.to_owned(), "*", 5, WIDE_A.len() - 1),
            (WIDE_B.to_owned(), "*", 5, WIDE_B.len() - 1),
            (format!("string({WIDE_A})"), "*", 12, WIDE_A.len() + 6),
            (format!("string({WIDE_B})"), "*", 12, WIDE_B.len() + 6),
            (storable.to_owned(), "sqrt", 0, storable.len()),
            (
                format!("string({storable})"),
                "string",
                0,
                storable.len() + 8,
            ),
        ] {
            let program = env.compile(&expression).unwrap();
            for result in [
                program.evaluate(),
                program.evaluate_with_context(None, &feelite::EvaluationContext::new()),
            ] {
                let Ok(EvaluationOutcome::NullWithError(report)) = result else {
                    panic!("{expression} scale {scale}: {result:?}");
                };
                assert_eq!(report.code.as_ref(), "NUMBER_OVERFLOW");
                assert_eq!(report.operation.as_ref(), operation);
                assert_eq!(report.cause.as_ref(), CAUSE);
                assert_eq!((report.span.start, report.span.end), (start, end));
            }
        }
    }
}

#[test]
fn numeric_outputs_from_non_numeric_inputs_are_exact() {
    for (source, expected) in [
        ("count([])", "0"),
        ("string length(\"\")", "0"),
        ("number(\"1\")", "1"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected
        );
    }
}

#[test]
fn collection_producers_preserve_results_when_consumed() {
    for (source, expected) in [
        ("count([1,2])", "2"),
        ("count(for x in 1..2 return x)", "2"),
        ("get value({a:1,b:2},\"a\")", "1"),
        ("get value(context put({a:1},\"b\",2),\"a\")", "1"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn get_entries_preserves_source_key_text() {
    let value = compile("get entries({abcdef:1, g:2}).key")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), br#"["abcdef","g"]"#);
}

#[test]
fn builtin_null_arguments_follow_type_checks_and_skip_value_checks() {
    for source in ["abs(n: null)", "substring(null, 0)"] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(outcome, EvaluationOutcome::Value(Value::Null)),
            "{source}: {outcome:?}"
        );
    }
    let outcome = compile(r#"substring(null, "x")"#)
        .unwrap()
        .evaluate()
        .unwrap();
    assert!(
        matches!(&outcome, EvaluationOutcome::NullWithError(error)
        if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == "substring"),
        "{outcome:?}"
    );
}

#[test]
fn builtin_failures_name_the_builtin_and_locate_the_call() {
    const CAUSE: &str = "DMN 1.6 Tables 75, 76, 81, 82";
    for (call, operation, code, message, cause) in [
        (
            "insert\t before([1],0,2)",
            "insert before",
            "INVALID_ARGUMENT",
            "the requested position is zero or outside the input",
            CAUSE,
        ),
        (
            "distinct  values(1,2)",
            "distinct values",
            "INVALID_ARITY",
            "the call has an unsupported number of arguments",
            "",
        ),
        (
            r#"matches("x", "x", "j")"#,
            "matches",
            "INVALID_ARGUMENT",
            "unknown regular expression flag",
            "XPath2.0/FORX0001",
        ),
        (
            r#"matches("x", "[")"#,
            "matches",
            "INVALID_ARGUMENT",
            "empty or unclosed character class",
            "XPath2.0/FORX0002",
        ),
        (
            r#"replace("x", "a*", "replacement")"#,
            "replace",
            "INVALID_ARGUMENT",
            "pattern matches the zero-length string",
            "XPath2.0/FORX0003",
        ),
        (
            r#"replace("x", "x", "$x")"#,
            "replace",
            "INVALID_ARGUMENT",
            "replacement dollar requires a digit",
            "XPath2.0/FORX0004",
        ),
    ] {
        let prefix = "{a: 1,\n result: ";
        let source = format!("{prefix}{call}}}.result");
        let result = compile(&source).unwrap().evaluate();
        let Ok(EvaluationOutcome::NullWithError(d)) = result else {
            panic!("{source}: {result:?}");
        };
        assert_eq!(d.code.as_ref(), code, "{source}");
        assert_eq!(d.operation.as_ref(), operation, "{source}");
        assert_eq!(d.message.as_ref(), message, "{source}");
        assert_eq!(d.cause.as_ref(), cause, "{source}");
        assert_eq!(
            (d.span.start, d.span.end, d.span.line, d.span.column),
            (prefix.len(), prefix.len() + call.len(), 2, 10),
            "{source}"
        );
    }
    for (call, sibling) in [
        ("string  length(null)", r#"string  length(1 + "")"#),
        (
            "context  put({}, [null], 1)",
            r#"context  put({}, [1 + ""], 1)"#,
        ),
        ("list  contains(null,1)", r#"list  contains(1 + "",1)"#),
    ] {
        let source = format!("{{a: 1,\n result: {call}}}.result");
        let outcome = compile(&source).unwrap().evaluate().unwrap();
        assert!(
            matches!(outcome, EvaluationOutcome::Value(Value::Null)),
            "{source}: {outcome:?}"
        );

        let source = format!("{{a: 1,\n result: {sibling}}}.result");
        let expression = r#"1 + """#;
        let start = source.find(expression).unwrap();
        let outcome = compile(&source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::NullWithError(error) = outcome else {
            panic!("{source}: {outcome:?}");
        };
        assert_eq!(error.code.as_ref(), "TYPE_MISMATCH");
        assert_eq!(error.operation.as_ref(), "+");
        assert_eq!(
            error.span.start..error.span.end,
            start..start + expression.len()
        );
    }
}
