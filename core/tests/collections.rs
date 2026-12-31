// SPDX-License-Identifier: Apache-2.0
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{Environment, EvaluationContext, EvaluationOutcome, RuntimeFailure, Value};
use rounded_slash::compile_rounded as compile;
fn render(value: &Value, tagged: bool) -> String {
    match value {
        Value::Null => "null".to_owned(),
        Value::Function(_) => panic!("unexpected source function"),
        Value::String(s) => format!("s:{s:?}"),
        Value::Number(n) => {
            let text = n.to_decimal_text().unwrap();
            if tagged { format!("n:{text}") } else { text }
        }
        Value::Boolean(b) => {
            if tagged {
                format!("b:{b}")
            } else {
                b.to_string()
            }
        }
        Value::List(items) => {
            let entries: Vec<_> = items.as_slice().iter().map(|x| render(x, true)).collect();
            format!("[{}]", entries.join(","))
        }
        Value::Context(entries) => {
            let entries: Vec<_> = entries
                .as_slice()
                .iter()
                .map(|e| format!("{}:{}", e.name, render(&e.value, true)))
                .collect();
            format!("{{{}}}", entries.join(","))
        }
    }
}

// Sort requires a function-valued argument (DMN Table 81).
#[test]
fn rejects_collection_semantics_outside_the_slice_explicitly() {
    let outcome = compile("-[2]").unwrap().evaluate().unwrap();
    assert!(
        matches!(&outcome, EvaluationOutcome::NullWithError(error)
            if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == "-"),
        "{outcome:?}"
    );

    let result = compile("sort([1])");
    assert!(matches!(result, Err(e) if e.code == "SUBSET_UNSUPPORTED"));
}

#[test]
fn string_conversion_displays_collections_with_inner_padding() {
    for (source, expected) in [
        ("string([])", "[ ]"),
        ("string({})", "{ }"),
        ("string([1,2,null])", "[ 1, 2, null ]"),
        ("string({a:[1,2],b:true})", "{ a : [ 1, 2 ], b : true }"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.as_str(), Some(expected), "{source}");
    }
}

// Both occurrences of a shared list must appear in the result.
#[test]
fn shared_list_occurrences_are_both_returned() {
    let environment = feelite::Environment::new(["a"]).unwrap();
    let program = environment.compile("[a,a]").unwrap();
    let shared = Value::new_list(vec![Value::from(1)]).unwrap();
    let input = environment.prepare_input([("a", shared)]).unwrap();
    let value = program.evaluate_prepared_value(&input).unwrap();
    assert_eq!(render(&value, false), "[[n:1],[n:1]]");
}

// Each logical occurrence counts even when a child is shared between branches of the returned
// value.
#[test]
fn returns_logically_large_shared_values() {
    let mut src = "{a0:[null]".to_owned();
    use std::fmt::Write;
    for i in 1..=9 {
        let prev = i - 1;
        write!(src, ",a{i}:[a{prev},a{prev}]").unwrap();
    }
    src.push_str("}.a9");
    let program = compile(&src).unwrap();
    assert!(matches!(
        program.evaluate(),
        Ok(EvaluationOutcome::Value(Value::List(_)))
    ));
    let mut large = src.strip_suffix("}.a9").unwrap().to_owned();
    for i in 10..=16 {
        let prev = i - 1;
        write!(large, ",a{i}:[a{prev},a{prev}]").unwrap();
    }
    large.push_str("}.a16");
    assert!(matches!(
        compile(&large).unwrap().evaluate(),
        Ok(EvaluationOutcome::Value(Value::List(values))) if values.as_slice().len() == 2
    ));
}

// Context equality pairs values by key, not by position.
#[test]
fn context_equality_pairs_distinct_values_by_key() {
    for (right, expected) in [
        ("{g:7,c:3,a:1,f:6,b:2,e:5,d:4}", true),
        ("{g:7,c:6,a:1,f:3,b:2,e:5,d:4}", false),
        ("{g:7,c:3,a:1,f:6,b:2,e:5,h:4}", false),
    ] {
        let source = format!("{{a:1,b:2,c:3,d:4,e:5,f:6,g:7}} = {right}");
        let value = compile(&source).unwrap().evaluate_value().unwrap();
        assert!(
            matches!(value, Value::Boolean(actual) if actual == expected),
            "{source}"
        );
    }
}

#[test]
fn list_search_compares_each_candidate_from_its_own_root() {
    let source = "index of([[[0,7],[8]],[[1,2],[3]]], [[1,2],[3]])";
    let value = compile(source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"[2]");
}

// Nested values are subject to depth limits even when built by aliasing.
#[test]
fn limits_values_nested_by_lexical_aliases() {
    let mut src = "{a0:1".to_owned();
    use std::fmt::Write;
    for i in 1..=768 {
        let prev = i - 1;
        write!(src, ",a{i}:[a{prev}]").unwrap();
    }
    src.push_str("}.a768");
    let result = compile(&src).unwrap().evaluate_value();
    assert!(
        matches!(result, Err(feelite::ValueEvaluationError::Runtime(feelite::RuntimeFailure::Diagnostic(e))) if e.code == "RESOURCE_LIMIT")
    );
}

// Range values are unsupported at compile time. Ill-formed expressions and compile limits have separate diagnostics.
#[test]
fn recognizes_excluded_ranges_only_after_a_valid_first_endpoint() {
    for (src, start, line, column) in [
        ("[2 .. 7]", 0, 1, 1),
        ("(2..7]", 0, 1, 1),
        ("[-0.5..9.5)", 0, 1, 1),
        ("-[2..4]", 1, 1, 2),
        ("({x: \n  (.5 .. 3)})", 8, 2, 3),
    ] {
        let Err(error) = compile(src) else {
            panic!("excluded range compiled: {src}");
        };
        assert_eq!(error.code.as_ref(), "SUBSET_UNSUPPORTED", "{src}");
        assert_eq!(
            (
                error.span.start,
                error.span.end,
                error.span.line,
                error.span.column
            ),
            (start, start + 1, line, column),
            "{src}"
        );
    }

    for src in ["2..3", "[2, 3 .. 5]", "[2 . . 7]", "[2 + ..7]"] {
        assert!(
            matches!(compile(src), Err(error) if error.code == "SYNTAX_ERROR"),
            "{src}"
        );
    }
    assert_eq!(
        compile("((((1))))")
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"1"
    );
}

#[test]
fn range_delimiter_does_not_change_single_point_or_list_values() {
    let src = "[.25, 1.5, {x: 6.00}.x, []]";
    let value = compile(src).unwrap().evaluate_value().unwrap();
    assert_eq!(render(&value, false), "[n:0.25,n:1.5,n:6,[]]");
}

// Alternate-bracket range values are unsupported at compile time. Ordinary list syntax remains valid.
#[test]
fn rejects_alternate_open_ranges_without_reclassifying_list_terminators() {
    for (src, start, line, column) in [
        ("]2..7]", 0, 1, 1),
        ("]2..7[", 0, 1, 1),
        ("]2..7)", 0, 1, 1),
        ("/*é*/\n ]2..7]", 8, 2, 2),
    ] {
        let Err(error) = compile(src) else {
            panic!("excluded alternate opening compiled: {src}");
        };
        assert_eq!(error.code.as_ref(), "SUBSET_UNSUPPORTED", "{src}");
        assert_eq!(
            (error.operation.as_ref(), error.cause.as_ref()),
            ("", ""),
            "{src}"
        );
        assert_eq!(
            (
                error.span.start,
                error.span.end,
                error.span.line,
                error.span.column
            ),
            (start, start + 1, line, column),
            "{src}"
        );
    }

    for (src, start, end) in [("]", 0, 1), ("[2 + ]", 5, 6), ("sum(2,])", 6, 7)] {
        let error = compile(src)
            .err()
            .expect("expected an operand-bracket error");
        assert_eq!(
            (error.code.as_ref(), error.span.start, error.span.end),
            ("SUBSET_UNSUPPORTED", start, end),
            "{src}: {error:?}"
        );
    }

    for (src, start, end) in [("2]", 1, 2), ("[2],]", 3, 4)] {
        let error = compile(src).err().expect("expected a grammar error");
        assert_eq!(
            (error.code.as_ref(), error.span.start, error.span.end),
            ("SYNTAX_ERROR", start, end),
            "{src}: {error:?}"
        );
    }
    for (src, list) in [("[]", "[]"), ("[2,]", "[n:2]")] {
        assert_eq!(
            render(&compile(src).unwrap().evaluate_value().unwrap(), false),
            list,
            "{src}"
        );
    }
}

// The compiler rejects the postfix descendant operator and unbound names.
#[test]
fn rejects_only_postfix_descendant_at_the_full_operator_span() {
    for (src, start, line, column) in [
        ("[2...7]", 2, 1, 3),
        ("2...", 1, 1, 2),
        ("[2, 3...7]", 5, 1, 6),
        ("{a: {b: 1}}.a...b", 13, 1, 14),
        ("/*é*/\n (2)...7", 11, 2, 5),
    ] {
        let Err(error) = compile(src) else {
            panic!("excluded descendant compiled: {src}");
        };
        assert_eq!(error.code.as_ref(), "SUBSET_UNSUPPORTED", "{src}");
        assert_eq!(
            (error.operation.as_ref(), error.cause.as_ref()),
            ("", ""),
            "{src}"
        );
        assert_eq!(
            (
                error.span.start,
                error.span.end,
                error.span.line,
                error.span.column
            ),
            (start, start + 3, line, column),
            "{src}"
        );
    }

    for (src, start) in [("...", 0), ("[...7]", 1), ("[2 + ...7]", 5)] {
        assert!(
            matches!(compile(src), Err(e) if e.code == "SYNTAX_ERROR" && e.span.start == start),
            "{src}"
        );
    }
    assert!(matches!(compile("missing...7"), Err(e)
        if e.code == "SUBSET_UNSUPPORTED" && e.span.start == 0));
}

fn assert_semantic_stop(source: &str, covered_span: &str, code: &str, op: &str, cause: &str) {
    let program = compile(source).unwrap();
    let Ok(EvaluationOutcome::NullWithError(issue)) = program.evaluate() else {
        panic!("expected null and the original diagnostic: {source}");
    };
    let start = source.rfind(covered_span).unwrap();
    let before = &source[..start];
    let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
    let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
    assert_eq!(issue.code.as_ref(), code, "{source}");
    assert_eq!(issue.operation.as_ref(), op, "{source}");
    assert_eq!(issue.cause.as_ref(), cause, "{source}");
    assert_eq!(
        (
            issue.span.start,
            issue.span.end,
            issue.span.line,
            issue.span.column,
        ),
        (start, start + covered_span.len(), line, column),
        "{source}",
    );
    assert!(
        matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(value_issue)) if value_issue == issue)
    );
}

#[test]
fn observed_runtime_stop_preserves_the_diagnostic_at_the_root() {
    // An explicit zero divisor fails, including in a list/context.
    for (source, span) in [
        ("{inner:1/0}", "1/0"),
        ("1/0", "1/0"),
        ("[1/0, 2]", "1/0"),
        ("{a:1/0, b:2}", "1/0"),
        ("[/*é*/\n{a: 1/0}, 2]", "1/0"),
    ] {
        assert_semantic_stop(
            source,
            span,
            "DIVISION_BY_ZERO",
            "/",
            "DMN-1.6/numeric-semantics",
        );
    }
    // + has no Boolean/number overload.
    for (source, span) in [
        ("-(false+1)", "(false+1)"),
        ("[false+1, 2]", "false+1"),
        ("(false+1) + 1", "(false+1)"),
    ] {
        assert_semantic_stop(source, span, "TYPE_MISMATCH", "+", "");
    }
    let program = compile("[{a:1}.missing, 2]").unwrap();
    let outcome = program.evaluate().unwrap();
    let EvaluationOutcome::Value(value) = outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"[null,2]");
    let value = program.evaluate_value().unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"[null,2]");
    assert_semantic_stop(r#"[1 + "", 2]"#, r#"1 + """#, "TYPE_MISMATCH", "+", "");
    // FEEL 2.6 requires distinct keys in the reached context. Duplicate keys cause an ordinary
    // evaluation error.
    assert_semantic_stop("{a:1, a:2}", "a", "DUPLICATE_KEY", "a", "");
    // A negative exact power of zero requires a zero divisor.
    assert_semantic_stop(
        "0 ** -1",
        "0 ** -1",
        "DIVISION_BY_ZERO",
        "**",
        "DMN-1.6/numeric-semantics",
    );
    // 39 written fractional digits violate the input text rule, before any numeric magnitude
    // judgment.
    let tiny = "0.000000000000000000000000000000000000001";
    let error = compile(tiny)
        .err()
        .expect("overwidth literal must fail compilation");
    assert_eq!(error.code, "INVALID_VALUE");
    assert_eq!(error.operation.as_ref(), "");
    assert_eq!(
        (
            error.span.start,
            error.span.end,
            error.span.line,
            error.span.column
        ),
        (0, tiny.len(), 1, 1),
    );
    // Even nested numeric results must be below 10^38 at publication.
    assert_semantic_stop(
        "[99999999999999999999999999999999999999 + 1]",
        "[99999999999999999999999999999999999999 + 1]",
        "NUMBER_OVERFLOW",
        "[",
        "DMN-1.6/numeric-semantics",
    );
}

// Subset refusals for exponents and range values, host errors, numeric overflow and resource failures have
// distinct outcomes.
#[test]
fn observed_runtime_stop_does_not_turn_nonsemantic_failures_into_null() {
    let num = compile("-2.500").unwrap();
    let Ok(EvaluationOutcome::Value(Value::Number(value))) = num.evaluate() else {
        panic!("ordinary numeric result was not observed");
    };
    assert_eq!(value.to_decimal_text().unwrap(), "-2.5");

    let subset = compile("[0**0, 2]").unwrap();
    let Ok(EvaluationOutcome::Invalid { error, warnings }) = subset.evaluate() else {
        panic!("subset refusal must remain invalid, not null");
    };
    assert!(warnings.is_empty());
    assert_eq!(error.code, "SUBSET_UNSUPPORTED");
    assert_eq!(&*error.operation, "**");
    assert!(
        matches!(subset.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(projected)) if projected == error)
    );
    assert!(matches!(compile("-[3..8]"), Err(e) if e.code == "SUBSET_UNSUPPORTED"));

    let fail = feelite::HostFunction::new("fail", &[], |_, _| {
        Err(std::io::Error::other("callback refused").into())
    });
    let environment = feelite::Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![fail])
        .unwrap();
    let runtime = environment.compile("fail()").unwrap();
    assert!(matches!(
        runtime.evaluate(),
        Err(feelite::RuntimeFailure::HostError(error)) if error.to_string() == "callback refused"
    ));
    assert!(matches!(
        runtime.evaluate_value(),
        Err(feelite::ValueEvaluationError::Runtime(feelite::RuntimeFailure::HostError(e))) if e.to_string() == "callback refused" && e.downcast_ref::<std::io::Error>().is_some()
    ));

    let factor = "99999999999999999999999999999999999999";
    let source = format!("{factor}*{factor}*{factor}");
    assert_semantic_stop(
        &source,
        &source,
        "NUMBER_OVERFLOW",
        "*",
        "DMN-1.6/numeric-semantics",
    );
}

// Undeclared names are compile refusals; an absent binding is an ordinary strict error.
#[test]
fn observed_declared_missing_host_value_preserves_the_runtime_diagnostic() {
    use feelite::{Environment, ValueEvaluationError};

    assert!(matches!(compile("0 + x"), Err(e) if e.code == "SUBSET_UNSUPPORTED"));
    let environment = Environment::new(["x"]).unwrap();
    let source = "0 + x";
    let program = environment.compile(source).unwrap();
    let Ok(EvaluationOutcome::NullWithError(issue)) = program.evaluate() else {
        panic!("declared missing x must yield observed null and the runtime diagnostic");
    };
    assert_eq!(
        (
            issue.code.as_ref(),
            issue.operation.as_ref(),
            issue.cause.as_ref(),
        ),
        ("UNKNOWN_NAME", "x", ""),
    );
    assert_eq!(
        (
            issue.span.start,
            issue.span.end,
            issue.span.line,
            issue.span.column
        ),
        (4, 5, 1, 5),
    );
    assert!(
        matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(e)) if e == issue)
    );

    let empty = environment.prepare_input([]).unwrap();
    assert!(matches!(
        program.evaluate_prepared_value(&empty),
        Err(ValueEvaluationError::Diagnostic(e)) if e == issue
    ));
    let zero = environment
        .prepare_input([("x", Value::from(0_i64))])
        .unwrap();
    let Value::Number(number) = program.evaluate_prepared_value(&zero).unwrap() else {
        panic!("present zero must not be mistaken for a missing value");
    };
    assert_eq!(number.to_decimal_text().unwrap(), "0");

    for (source, code, op, start, end) in [
        ("x + 1", "UNKNOWN_NAME", "x", 0, 1),
        ("1/0 + 1", "DIVISION_BY_ZERO", "/", 0, 3),
    ] {
        let p = environment.compile(source).unwrap();
        let Ok(EvaluationOutcome::NullWithError(d)) = p.evaluate() else {
            panic!("expected the runtime diagnostic: {source}");
        };
        assert_eq!(
            (
                d.code.as_ref(),
                d.operation.as_ref(),
                d.span.start,
                d.span.end
            ),
            (code, op, start, end),
        );
    }
}

#[test]
fn distinct_values_deduplicates_equal_numbers_in_first_occurrence_order() {
    let value = feelite::compile("distinct values([1, 1.00, 2])")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"[1,2]");
}

// A cancelled evaluation returns a typed stop, not a structural identity result.
#[test]
fn structural_comparison_propagates_typed_cancellation() {
    let program = feelite::compile("is([null],[null])").unwrap();
    assert_eq!(program.evaluate_value().unwrap().as_bool(), Some(true));

    let (context, signal) = EvaluationContext::cancellable();
    signal.cancel();
    let result = program.evaluate_with_context(None, &context);
    assert!(
        matches!(result, Err(RuntimeFailure::Cancelled)),
        "{result:?}"
    );
}

// Cancellation is checked at the evaluation boundary.
#[test]
fn union_checks_cancellation_even_with_empty_inputs() {
    let program = feelite::compile("union([])").unwrap();
    let (context, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_context(None, &context),
        Err(RuntimeFailure::Cancelled)
    ));
}

// Values of every kind and of one size, mixed so that a value and its
// repetition stand far apart. The text of a value identifies it here.
#[test]
fn distinct_values_and_union_keep_the_first_of_each_value_of_every_kind() {
    let mut scalars = ["null", "true", "false"].map(str::to_owned).to_vec();
    scalars.extend((0..20).map(|n| n.to_string()));
    scalars.extend(('a'..='z').map(|ch| format!("\"{ch}\"")));
    // A number has the logical size of its longest text, 41 bytes.
    scalars.extend(('a'..='z').map(|ch| format!("\"{}\"", ch.to_string().repeat(41))));
    let mut texts = scalars.clone();
    for scalar in &scalars {
        texts.push(format!("[{scalar}]"));
        texts.push(format!("{{\"a\":{scalar}}}"));
        texts.push(format!("{{\"b\":{scalar}}}"));
    }
    let count = texts.len();
    let env = Environment::new(["xs", "ys"]).unwrap();
    let distinct = env.compile("distinct values(xs)").unwrap();
    let union = env.compile("union(xs, ys)").unwrap();
    for step in [1, 7, 89, 131, 211] {
        let rows = (0..3 * count)
            .map(|n| texts[(n * step + n / count * 5) % count].as_str())
            .collect::<Vec<_>>();
        let mut first = Vec::new();
        for row in &rows {
            if !first.contains(row) {
                first.push(row);
            }
        }
        let list =
            |rows: &[&str]| Value::from_json(format!("[{}]", rows.join(",")).as_bytes()).unwrap();
        let (xs, ys) = rows.split_at(count + 40);
        let expected = list(&first).to_json(usize::MAX).unwrap();
        let input = env
            .prepare_input([("xs", list(&rows)), ("ys", list(&[]))])
            .unwrap();
        let actual = distinct.evaluate_prepared_value(&input).unwrap();
        assert_eq!(actual.to_json(usize::MAX).unwrap(), expected, "step {step}");
        let input = env
            .prepare_input([("xs", list(xs)), ("ys", list(ys))])
            .unwrap();
        let actual = union.evaluate_prepared_value(&input).unwrap();
        assert_eq!(actual.to_json(usize::MAX).unwrap(), expected, "step {step}");
    }
}
