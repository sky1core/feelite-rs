// SPDX-License-Identifier: Apache-2.0
use feelite::{Environment, EvaluationOutcome, HostCallReport, HostFunction, Value};
use std::sync::{Arc, Mutex};

type Calls = Arc<Mutex<Vec<String>>>;

fn json(value: &Value) -> String {
    String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap()
}

// `t(x)` records and returns its argument; `h(a, b)` returns `[a, b]`.
fn environment(calls: &Calls) -> Environment {
    let recorded = Arc::clone(calls);
    Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![
            HostFunction::new("t", &["x"], move |_, arguments: &[Value]| {
                recorded.lock().unwrap().push(json(&arguments[0]));
                Ok(HostCallReport::Success {
                    value: arguments[0].clone(),
                    warnings: Vec::new(),
                })
            }),
            HostFunction::new("h", &["a", "b"], |_, arguments: &[Value]| {
                Ok(HostCallReport::Success {
                    value: Value::new_list(arguments.to_vec()).unwrap(),
                    warnings: Vec::new(),
                })
            }),
        ])
        .unwrap()
}

/// One observation in the fixture spelling: a JSON value, `null+CODE`,
/// `invalid+CODE` or `compile+CODE@start..end`, and the recorded `t` calls.
fn observe(source: &str) -> (String, String) {
    let calls = Calls::default();
    let outcome = match environment(&calls).compile(source) {
        Err(error) => format!(
            "compile+{}@{}..{}",
            error.code, error.span.start, error.span.end
        ),
        Ok(program) => match program.evaluate().unwrap() {
            EvaluationOutcome::Value(value) => json(&value),
            EvaluationOutcome::NullWithError(error) => format!("null+{}", error.code),
            EvaluationOutcome::Invalid { error, .. } => format!("invalid+{}", error.code),
            other => panic!("{source}: {other:?}"),
        },
    };
    let calls = calls.lock().unwrap().join(" ");
    (outcome, calls)
}

/// `null+diagnostic` and `compile-refusal` leave the code open.
fn agrees(expected: &str, outcome: &str) -> bool {
    match expected {
        "null+diagnostic" => outcome.starts_with("null+"),
        "compile-refusal" => outcome.starts_with("compile+"),
        exact => outcome == exact,
    }
}

#[test]
fn named_calls_bind_by_name_in_any_written_order() {
    let fixture = include_str!("named_argument_outcomes.tsv");
    assert_eq!(fixture.lines().count(), 216);
    let mut mismatches = Vec::new();
    for row in fixture.lines() {
        let [id, named, reordered, positional, expected] = row.split('\t').collect::<Vec<_>>()[..]
        else {
            panic!("malformed row {row}");
        };
        let sources = [named, reordered, positional];
        let mut observed = sources
            .iter()
            .filter(|source| !source.is_empty())
            .map(|source| observe(source).0);
        let first = observed.next().expect(id);
        if !agrees(expected, &first) {
            mismatches.push(format!("{id}: expected {expected}, got {first}"));
        }
        // Every spelling of the call has the same outcome and error code.
        for other in observed {
            if other != first {
                mismatches.push(format!("{id}: {first} differs from {other}"));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn named_call_refusals_carry_the_label_span() {
    let fixture = include_str!("named_argument_refusals.tsv");
    assert_eq!(fixture.lines().count(), 83);
    let mut mismatches = Vec::new();
    for row in fixture.lines() {
        let [id, source, code, start, end] = row.split('\t').collect::<Vec<_>>()[..] else {
            panic!("malformed row {row}");
        };
        let (outcome, calls) = observe(source);
        if outcome != format!("compile+{code}@{start}..{end}") || !calls.is_empty() {
            mismatches.push(format!("{id}: {source}: {outcome} after [{calls}]"));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn argument_order_table_holds() {
    let fixture = include_str!("named_argument_order.tsv");
    assert_eq!(fixture.lines().count(), 17);
    let mut mismatches = Vec::new();
    for row in fixture.lines() {
        let [id, source, expected_calls, expected] = row.split('\t').collect::<Vec<_>>()[..] else {
            panic!("malformed row {row}");
        };
        let (outcome, calls) = observe(source);
        if !agrees(expected, &outcome) || calls != expected_calls {
            mismatches.push(format!("{id}: {source}: {outcome} after [{calls}]"));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn label_boundaries_follow_the_token_rules() {
    let fixture = include_str!("named_argument_labels.tsv");
    assert_eq!(fixture.lines().count(), 41);
    let mut mismatches = Vec::new();
    for row in fixture.lines() {
        let [id, source, expected] = row.split('\t').collect::<Vec<_>>()[..] else {
            panic!("malformed row {row}");
        };
        let source = source.replace("\\n", "\n").replace("\\t", "\t");
        let outcome = observe(&source).0;
        // A row without a span leaves the position of the error open.
        let agreed = if expected.starts_with("compile+") && !expected.contains('@') {
            outcome.starts_with(&format!("{expected}@"))
        } else {
            outcome == expected
        };
        if !agreed {
            mismatches.push(format!("{id}: expected {expected}, got {outcome}"));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn arguments_are_evaluated_as_written_and_bound_by_name() {
    for (source, calls, outcome) in [
        ("h(b: t(1), a: t(2))", "1 2", "[2,1]"),
        ("h(a: t(1), b: t(2))", "1 2", "[1,2]"),
        (
            "{f: function(x, y) x - y, r: f(y: t(1), x: t(5))}.r",
            "1 5",
            "4",
        ),
        (
            r#"substring(length: t(1), start position: t(2), string: t("abc"))"#,
            r#"1 2 "abc""#,
            r#""b""#,
        ),
        ("h(b: h(b: t(1), a: t(2)), a: t(3))", "1 2 3", "[3,[2,1]]"),
        // A parameter that no label names is null; only written arguments run.
        ("h(b: t(1))", "1", "[null,1]"),
        ("h(a: t(1))", "1", "[1,null]"),
        (
            "{f: function(x, y) [x, y], r: f(y: t(1))}.r",
            "1",
            "[null,1]",
        ),
        // The first error stops the arguments written after it.
        (r#"h(b: 1 + "x", a: t(2))"#, "", "null+TYPE_MISMATCH"),
        (r#"h(b: t(1), a: 1 + "x")"#, "1", "null+TYPE_MISMATCH"),
        (
            r#"{f: function(x, y) x, r: f(y: t(1), x: 1 + "x")}.r"#,
            "1",
            "null+TYPE_MISMATCH",
        ),
        // The call is judged after all of its arguments.
        (
            r#"substring(length: t(1), string: t("abc"))"#,
            r#"1 "abc""#,
            "null+INVALID_ARGUMENT",
        ),
        ("count(list: t(5))", "5", "invalid+SUBSET_UNSUPPORTED"),
        // Names are judged at compile, also where nothing would run.
        (
            "if false then h(c: t(1)) else t(2)",
            "",
            "compile+SUBSET_UNSUPPORTED@16..17",
        ),
        (
            "if false then h(a: t(1), a: t(2)) else t(3)",
            "",
            "compile+SUBSET_UNSUPPORTED@25..26",
        ),
        (
            "if false then h(t(1), b: t(2)) else t(3)",
            "",
            "compile+SYNTAX_ERROR@23..24",
        ),
    ] {
        assert_eq!(
            observe(source),
            (outcome.to_string(), calls.to_string()),
            "{source}"
        );
    }
}
