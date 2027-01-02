// SPDX-License-Identifier: Apache-2.0
use feelite::{
    CancellationSignal, Environment, EvaluationContext, EvaluationOutcome, HostCallReport,
    HostFunction, HostIssue, Value,
};
use std::sync::{Arc, Mutex};

type Calls = Arc<Mutex<Vec<String>>>;

const STOPPED: &str = "<stopped>";

fn json(value: &Value) -> String {
    String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap()
}

fn recorder(
    name: &'static str,
    calls: &Calls,
    report: Result<Vec<HostIssue>, HostIssue>,
) -> HostFunction {
    let calls = Arc::clone(calls);
    HostFunction::new(name, &["x"], move |_, arguments: &[Value]| {
        calls.lock().unwrap().push(json(&arguments[0]));
        Ok(match report.clone() {
            Ok(warnings) => HostCallReport::Success {
                value: arguments[0].clone(),
                warnings,
            },
            Err(error) => HostCallReport::Failure {
                warnings: Vec::new(),
                error,
            },
        })
    })
}

fn canceller(calls: &Calls, signal: &CancellationSignal) -> HostFunction {
    let calls = Arc::clone(calls);
    let signal = signal.clone();
    HostFunction::new("cancel", &["x"], move |_, arguments: &[Value]| {
        calls.lock().unwrap().push(json(&arguments[0]));
        signal.cancel();
        Ok(HostCallReport::Success {
            value: arguments[0].clone(),
            warnings: Vec::new(),
        })
    })
}

fn pair(calls: &Calls) -> HostFunction {
    let calls = Arc::clone(calls);
    HostFunction::new("pair", &["x", "y"], move |_, arguments: &[Value]| {
        calls.lock().unwrap().push("pair".into());
        Ok(HostCallReport::Success {
            value: arguments[1].clone(),
            warnings: Vec::new(),
        })
    })
}

fn environment(calls: &Calls, signal: &CancellationSignal) -> Environment {
    let warning = HostIssue {
        code: "NOTE".into(),
        message: "noted".into(),
        cause: String::new(),
    };
    let error = HostIssue {
        code: "REFUSED".into(),
        message: "refused".into(),
        cause: String::new(),
    };
    Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![
            recorder("trace", calls, Ok(vec![])),
            recorder("warn", calls, Ok(vec![warning])),
            recorder("fail", calls, Err(error)),
            canceller(calls, signal),
            pair(calls),
        ])
        .unwrap()
}

fn observe(source: &str) -> (String, String) {
    let calls = Calls::default();
    let (context, signal) = EvaluationContext::cancellable();
    let program = environment(&calls, &signal).compile(source).unwrap();
    let outcome = match program.evaluate_with_context(None, &context) {
        Ok(EvaluationOutcome::Value(value))
        | Ok(EvaluationOutcome::WithWarnings {
            value, error: None, ..
        }) => json(&value),
        _ => STOPPED.into(),
    };
    let calls = calls.lock().unwrap().join(" ");
    (calls, outcome)
}

fn assert_order(cases: &[(&str, &str, &str)]) {
    for (source, calls, outcome) in cases {
        assert_eq!(
            observe(source),
            (calls.to_string(), outcome.to_string()),
            "{source}"
        );
    }
}

#[test]
fn children_are_evaluated_in_source_order() {
    assert_order(&[
        ("trace(1) + trace(2) * trace(3)", "1 2 3", "7"),
        (
            r#"trace("a") + trace("b") + trace("c")"#,
            r#""a" "b" "c""#,
            r#""abc""#,
        ),
        ("trace(1) = trace(2)", "1 2", "false"),
        ("[trace(1), trace(2), trace(3)]", "1 2 3", "[1,2,3]"),
        ("{c: trace(3), a: trace(1), b: trace(2)}.a", "3 1 2", "1"),
        (
            "{a: trace(1), b: [trace(2), trace(3)], c: {d: trace(4)}}.c.d",
            "1 2 3 4",
            "4",
        ),
        ("sum(trace(1), trace(2), trace(3))", "1 2 3", "6"),
        (
            r#"substring(trace("abc"), trace(2), trace(1))"#,
            r#""abc" 2 1"#,
            r#""b""#,
        ),
        (
            "{f: function(x, y) y - x, r: f(trace(1), trace(2))}.r",
            "1 2",
            "1",
        ),
        ("trace(trace(1) + 1)", "1 2", "2"),
        (
            "trace(3) in [trace(1), trace(2), trace(3)]",
            "3 1 2 3",
            "true",
        ),
        ("[[10, 20], [30, 40]][trace(2)][trace(1)]", "2 1", "30"),
        ("[trace(10), trace(20)][trace(2)]", "10 20 2", "20"),
        (
            "[trace(10), trace(20)][item > trace(15)]",
            "10 20 15 15",
            "[20]",
        ),
        (
            "for i in trace(1)..trace(3) return trace(i * 10)",
            "1 3 10 20 30",
            "[10,20,30]",
        ),
    ]);
}

#[test]
fn null_iteration_skips_the_body_after_evaluating_the_source_and_endpoints() {
    assert_order(&[
        ("for i in trace(null) return trace(i)", "null", "null"),
        ("some i in trace(null) satisfies trace(i)", "null", "null"),
        ("every i in trace(null) satisfies trace(i)", "null", "null"),
        (
            "for i in trace(null)..trace(2) return trace(i)",
            "null 2",
            "null",
        ),
        (
            "for i in trace(1)..trace(null) return trace(i)",
            "1 null",
            "null",
        ),
    ]);
}

#[test]
fn entry_and_argument_values_are_computed_once() {
    assert_order(&[
        ("{a: trace(1), b: a + a, c: a + b}.c", "1", "3"),
        (
            "{a: trace(1), b: trace(a + 1), c: trace(b + 1)}.c",
            "1 2 3",
            "3",
        ),
        ("{f: function(x) x + x + x, r: f(trace(1))}.r", "1", "3"),
        (
            "{f: function(x, y) x, r: f(trace(1), trace(2))}.r",
            "1 2",
            "1",
        ),
        ("{a: trace(1), b: trace(2)}.a", "1 2", "1"),
        ("{f: function(x) trace(x), g: trace(0), r: 1}.r", "0", "1"),
    ]);
}

#[test]
fn unselected_and_short_circuited_expressions_are_not_evaluated() {
    assert_order(&[
        ("if trace(true) then trace(1) else trace(2)", "true 1", "1"),
        (
            "if trace(false) then trace(1) else trace(2)",
            "false 2",
            "2",
        ),
        ("if trace(null) then trace(1) else trace(2)", "null 2", "2"),
        ("trace(false) and trace(true)", "false", "false"),
        ("trace(true) or trace(false)", "true", "true"),
        (
            "trace(true) and trace(false) and trace(true)",
            "true false",
            "false",
        ),
        ("trace(null) and trace(false)", "null false", "false"),
        (
            "trace(false) or trace(null) or trace(true)",
            "false null true",
            "true",
        ),
        ("null[trace(1)]", "", "null"),
        ("[][item > trace(0)]", "", "[]"),
        (
            "some x in [trace(1), trace(2), trace(3)] satisfies trace(x) > 1",
            "1 2 3 1 2",
            "true",
        ),
        (
            "every x in [trace(1), trace(2), trace(3)] satisfies trace(x) < 2",
            "1 2 3 1 2",
            "false",
        ),
    ]);
}

#[test]
fn iteration_bodies_and_item_conditions_run_once_per_element() {
    assert_order(&[
        ("for x in [1, 2, 3] return trace(x)", "1 2 3", "[1,2,3]"),
        (
            "for x in [1, 2] return for y in [trace(10), trace(20)] return x + y",
            "10 20 10 20",
            "[[11,21],[12,22]]",
        ),
        ("[10, 20, 30][item > trace(15)]", "15 15 15", "[20,30]"),
        (
            "[1, 2, 3][trace(item) > 1][trace(item) < 3]",
            "1 2 3 2 3",
            "[2]",
        ),
        ("{f: function(x) trace(x), r: f(1) + f(2)}.r", "1 2", "3"),
        ("for x in [] return trace(x)", "", "[]"),
        ("some x in [] satisfies trace(x)", "", "false"),
        ("every x in [] satisfies trace(x)", "", "true"),
    ]);
}

#[test]
fn every_other_child_is_evaluated_exactly_once() {
    assert_order(&[
        ("all(trace(false), trace(true))", "false true", "false"),
        ("any(trace(true), trace(false))", "true false", "true"),
        ("all([trace(false), trace(true)])", "false true", "false"),
        ("trace(1) in [trace(1), trace(2)]", "1 1 2", "true"),
        ("[10, 20, 30][trace(1)]", "1", "10"),
        ("[][trace(1)]", "1", "null"),
    ]);
}

#[test]
fn only_an_error_stops_later_evaluation() {
    assert_order(&[
        (r#"{a: trace(1), b: 1 + "x", c: trace(3)}.c"#, "1", STOPPED),
        (r#"sum(trace(1), 1 + "x", trace(3))"#, "1", STOPPED),
        (r#"trace(1 + "x")"#, "", STOPPED),
        (r#"(1 + "x") and trace(false)"#, "", STOPPED),
        (r#"(1 + "x") or trace(true)"#, "", STOPPED),
        (r#"false and (1 + "x")"#, "", "false"),
        (r#"if true then 1 else 1 + "x""#, "", "1"),
        ("{a: trace(null), b: trace(1)}.b", "null 1", "1"),
        ("{a: warn(1), b: trace(2)}.b", "1 2", "2"),
        ("{a: fail(1), b: trace(2)}.b", "1", STOPPED),
        ("{a: cancel(1), b: trace(2)}.b", "1", STOPPED),
        ("{a: [1, 2, 3][trace(1.5)], b: trace(2)}.b", "1.5", STOPPED),
        (
            r#"[1, 2, 3][trace(item) > 1 and 1 + "x" = 1]"#,
            "1 2",
            STOPPED,
        ),
        (
            "for x in [1, 2, 3] return if x = 2 then fail(x) else trace(x)",
            "1 2",
            STOPPED,
        ),
    ]);
}

#[test]
fn argument_count_is_checked_after_the_arguments() {
    assert_order(&[
        ("abs(trace(1), trace(2))", "1 2", STOPPED),
        ("trace(trace(1), trace(2))", "1 2", STOPPED),
        ("{f: function(x, y) x - y, r: f(trace(1))}.r", "1", STOPPED),
        ("if false then abs(1, 2) else 1", "", "1"),
    ]);
}

#[test]
fn host_argument_values_are_checked_after_the_arguments() {
    assert_order(&[
        ("pair(trace(1), trace(2))", "1 2 pair", "2"),
        (
            "pair(99999999999999999999 * 99999999999999999999, trace(2))",
            "2",
            STOPPED,
        ),
    ]);
}

#[test]
fn filter_condition_without_item_runs_in_row_order() {
    assert_order(&[
        ("[1, 2, 3][true]", "", "[1,2,3]"),
        ("[1, 2, 3][false]", "", "[]"),
        ("[1, 2, 3][trace(1) = 1]", "1 1 1", "[1,2,3]"),
        ("[1, 2, 3][1 < 2 and 2 < 3]", "", "[1,2,3]"),
        (
            "[1, 2, 3][not(trace(false))]",
            "false false false",
            "[1,2,3]",
        ),
        ("[1, 2, 3][1 in [1]]", "", "[1,2,3]"),
        ("[1, 2, 3][some x in [1] satisfies x = 1]", "", "[1,2,3]"),
        ("[[1], [2]][count(item) > 0][true]", "", "[[1],[2]]"),
        ("if false then [1, 2, 3][true] else 1", "", "1"),
        (
            "[{x:1},{x:2}][trace(x) < trace(2)]",
            "1 2 2 2",
            "[{\"x\":1}]",
        ),
        (
            "{flag:true, r:[1,2][trace(flag) and flag]}.r",
            "true true",
            "[1,2]",
        ),
        (
            "{flag:false, r:[1,2][flag or trace(flag)]}.r",
            "false false",
            "[]",
        ),
        ("[][trace(true) and true]", "", "[]"),
        ("null[trace(true) or false]", "", "null"),
        (
            "[1,2][trace(false) and trace(item) = 1]",
            "false false",
            "[]",
        ),
    ]);
}
