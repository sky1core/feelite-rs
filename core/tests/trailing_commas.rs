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

/// A JSON value, `null+CODE` or `compile+CODE`, and the recorded `t` calls.
fn observe(source: &str) -> (String, String) {
    let calls = Calls::default();
    let outcome = match environment(&calls).compile(source) {
        Err(error) => format!("compile+{}", error.code),
        Ok(program) => match program.evaluate().unwrap() {
            EvaluationOutcome::Value(value) => json(&value),
            EvaluationOutcome::NullWithError(error) => format!("null+{}", error.code),
            other => panic!("{source}: {other:?}"),
        },
    };
    let calls = calls.lock().unwrap().join(" ");
    (outcome, calls)
}

// Each row: id, source, the source without its trailing commas (empty when
// the row is a refusal with no such text), and the expected outcome.
// `compile-refusal` leaves the code open.
#[test]
fn one_comma_before_a_closing_bracket_keeps_the_meaning() {
    let fixture = include_str!("trailing_comma_cases.tsv");
    assert_eq!(fixture.lines().count(), 87);
    let mut mismatches = Vec::new();
    for row in fixture.lines() {
        let [id, source, plain, expected] = row.split('\t').collect::<Vec<_>>()[..] else {
            panic!("malformed row {row}");
        };
        let observed = observe(&source.replace("\\n", "\n"));
        let agreed = match expected {
            "compile-refusal" => observed.0.starts_with("compile+"),
            exact => observed.0 == exact,
        };
        if !agreed {
            mismatches.push(format!("{id}: expected {expected}, got {}", observed.0));
        }
        if !plain.is_empty() && observe(&plain.replace("\\n", "\n")) != observed {
            mismatches.push(format!("{id}: differs from {plain}"));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}
