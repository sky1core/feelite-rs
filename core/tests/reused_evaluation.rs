// SPDX-License-Identifier: Apache-2.0
use feelite::{
    BindingError, CompileOptions, Declaration, DivisionMode, Environment, EvaluationContext,
    EvaluationOutcome, Evaluator, HostCallReport, HostFunction, HostIssue, PreparedInput,
    RuntimeFailure, Shape, Value,
};
use std::sync::{Arc, Weak};

fn json(value: &Value) -> String {
    String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap()
}

fn list(values: &[i64]) -> Value {
    Value::new_list(values.iter().map(|&n| Value::from(n)).collect()).unwrap()
}

fn text(value: &str) -> Value {
    Value::new_string(value.as_bytes()).unwrap()
}

fn observed(result: Result<EvaluationOutcome, RuntimeFailure>) -> String {
    match result {
        Ok(EvaluationOutcome::Value(value)) => json(&value),
        Ok(EvaluationOutcome::NullWithError(error)) => format!("error {}", error.code),
        Ok(EvaluationOutcome::WithWarnings {
            value,
            warnings,
            error,
        }) => {
            let codes: Vec<_> = warnings.iter().map(|w| w.code.as_ref()).collect();
            let error = error.map_or("none".into(), |e| e.code.to_string());
            format!(
                "{} warnings {} error {error}",
                json(&value),
                codes.join(",")
            )
        }
        Ok(EvaluationOutcome::Invalid { error, .. }) => format!("invalid {}", error.code),
        Ok(_) => "another outcome".into(),
        Err(RuntimeFailure::Diagnostic(error)) => format!("failure {}", error.code),
        Err(failure) => format!("failure {failure:?}"),
    }
}

fn evaluated(environment: &Environment, input: &PreparedInput, source: &str) -> String {
    observed(
        environment
            .compile(source)
            .unwrap()
            .evaluate_prepared(input),
    )
}

#[test]
fn set_binds_one_name_and_keeps_the_others() {
    let environment = Environment::new(["x", "y"]).unwrap();
    let mut input = environment
        .prepare_input([("y", Value::from(7_i64))])
        .unwrap();
    assert_eq!(evaluated(&environment, &input, "x"), "error UNKNOWN_NAME");
    for (value, expected) in [
        (Value::from(3_i64), "3"),
        (text("three"), r#""three""#),
        (list(&[1, 2]), "[1,2]"),
        (Value::Null, "null"),
        (Value::from(4_i64), "4"),
    ] {
        input.set("x", value).unwrap();
        assert_eq!(evaluated(&environment, &input, "x"), expected);
        assert_eq!(evaluated(&environment, &input, "y"), "7");
    }
}

#[test]
fn a_refused_set_leaves_the_input_unchanged() {
    let environment = Environment::from_declarations([
        Declaration::new("amount", Shape::number()),
        Declaration::new("free", Shape::any()),
        Declaration::new(
            "record",
            Shape::context([("a", Shape::boolean())], []).unwrap(),
        ),
        Declaration::new("absent", Shape::number()),
        Declaration::new(
            "nested",
            Shape::list(Shape::list(Shape::number()).unwrap()).unwrap(),
        ),
    ])
    .unwrap()
    .with_evaluation_limits(feelite::EvaluationLimits {
        data_units: 1024,
        ..Default::default()
    });
    let mut input = environment
        .prepare_input([
            ("amount", Value::from(1_i64)),
            ("free", text("kept")),
            ("nested", list(&[])),
        ])
        .unwrap();
    let row = Value::new_list(vec![Value::from(2_i64); 1024]).unwrap();
    let shared = Value::new_list(vec![row; 1024]).unwrap();
    for (name, value, expected) in [
        ("other", Value::from(2_i64), BindingError::UndeclaredInput),
        (" amount", Value::from(2_i64), BindingError::UndeclaredInput),
        ("amount", text("2"), BindingError::InvalidValue),
        ("absent", text("2"), BindingError::InvalidValue),
        ("record", list(&[1]), BindingError::InvalidValue),
        ("nested", shared, BindingError::ResourceLimit),
    ] {
        assert_eq!(input.set(name, value), Err(expected), "{name}");
        assert_eq!(
            evaluated(&environment, &input, "[amount, free, nested]"),
            r#"[1,"kept",[]]"#
        );
        assert_eq!(
            evaluated(&environment, &input, "absent"),
            "error UNKNOWN_NAME"
        );
    }
}

#[test]
fn clones_of_an_input_change_separately() {
    let environment = Environment::new(["x", "y"]).unwrap();
    let mut first = environment
        .prepare_input([("x", Value::from(1_i64)), ("y", list(&[1, 2]))])
        .unwrap();
    let mut second = first.clone();
    first.set("x", Value::from(10_i64)).unwrap();
    second.set("y", list(&[3])).unwrap();
    assert_eq!(evaluated(&environment, &first, "[x, y]"), "[10,[1,2]]");
    assert_eq!(evaluated(&environment, &second, "[x, y]"), "[1,[3]]");
}

#[test]
fn set_keeps_the_environment_of_the_input() {
    let environment = Environment::new(["x"]).unwrap();
    let other = Environment::new(["x"]).unwrap();
    let mut input = environment.clone().prepare_input([]).unwrap();
    input.set("x", Value::from(1_i64)).unwrap();
    assert_eq!(evaluated(&environment, &input, "x"), "1");
    assert_eq!(
        evaluated(&other, &input, "x"),
        "failure EnvironmentMismatch"
    );
}

fn issue(code: &str) -> HostIssue {
    HostIssue {
        code: code.into(),
        message: "host".into(),
        cause: String::new(),
    }
}

#[test]
fn an_evaluator_starts_each_program_afresh() {
    let environment = Environment::from_declarations_with_division(
        [
            Declaration::new("x", Shape::any()),
            Declaration::new("rows", Shape::any()),
        ],
        DivisionMode::DivRound,
        2,
    )
    .unwrap()
    .with_evaluation_limits(feelite::EvaluationLimits {
        memory_bytes: 32 << 10,
        ..Default::default()
    })
    .with_host_functions(vec![
        HostFunction::new("notice", &["value"], |_, args: &[Value]| {
            Ok(HostCallReport::Success {
                value: args[0].clone(),
                warnings: vec![issue("NOTICE")],
            })
        }),
        HostFunction::new("panics", &[], |_, _: &[Value]| panic!("host")),
    ])
    .unwrap();
    let input = environment
        .prepare_input([("x", Value::from(2_i64)), ("rows", list(&[1, 2, 3]))])
        .unwrap();
    let cases = [
        ("x", "2"),
        (
            "{f: function(a, b) a * b + x, r: f(3, 4) + f(5, 6)}.r",
            "46",
        ),
        ("null", "null"),
        (
            "{f: function(n) for i in rows return n / (i - 2), r: f(1)}.r",
            "error DIVISION_BY_ZERO",
        ),
        (
            "for a in rows return for b in rows return a * b",
            "[[1,2,3],[2,4,6],[3,6,9]]",
        ),
        ("rows[item / 0 > 1]", "error DIVISION_BY_ZERO"),
        ("rows[item >= x]", "[2,3]"),
        ("rows[1 / 0]", "error DIVISION_BY_ZERO"),
        ("rows[x]", "2"),
        ("[1, {a: [x, 1 / 0]}]", "error DIVISION_BY_ZERO"),
        ("[1, {a: [x, 1 / 8]}]", r#"[1,{"a":[2,0.12]}]"#),
        ("notice(x)", "2 warnings NOTICE error none"),
        ("x + 1", "3"),
        (
            "[notice(x), 1 / 0]",
            "null warnings NOTICE error DIVISION_BY_ZERO",
        ),
        ("panics()", "failure HostPanic"),
        ("some r in rows satisfies r > x", "true"),
        (
            "[for i in 1..99999 return i, [for j in 1..99999 return j]]",
            "failure RESOURCE_LIMIT",
        ),
        ("count(rows)", "3"),
    ];
    let programs: Vec<_> = cases
        .iter()
        .map(|&(source, expected)| {
            let options = CompileOptions { source_id: b"case" };
            let program = environment
                .compile_with_options(source.as_bytes(), options)
                .unwrap();
            (source, program, expected)
        })
        .collect();
    let context = EvaluationContext::new();
    let mut evaluator = Evaluator::new();
    for step in [1, 5, 7] {
        for index in 0..programs.len() {
            let (source, program, expected) = &programs[index * step % programs.len()];
            let outcome = evaluator.evaluate(program, Some(&input), &context);
            assert_eq!(
                format!("{outcome:?}"),
                format!(
                    "{:?}",
                    program.evaluate_with_context(Some(&input), &context)
                )
            );
            assert_eq!(observed(outcome), *expected, "{source}");
        }
    }

    let plain = Environment::new(["x"]).unwrap();
    let quotient = plain.compile("1 / 8").unwrap();
    assert_eq!(
        observed(evaluator.evaluate(&quotient, None, &context)),
        "0.125"
    );
    assert_eq!(
        observed(evaluator.evaluate(&quotient, Some(&input), &context)),
        "failure EnvironmentMismatch"
    );
    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert_eq!(
        observed(evaluator.evaluate(&quotient, None, &cancelled)),
        "failure Cancelled"
    );
    assert_eq!(
        observed(evaluator.evaluate(&quotient, None, &context)),
        "0.125"
    );
}

#[test]
fn an_evaluator_holds_no_value_between_evaluations() {
    let (context, signal) = EvaluationContext::cancellable();
    let environment = Environment::new(["x"])
        .unwrap()
        .with_host_functions(vec![
            HostFunction::new("panics", &["value"], |_, _: &[Value]| panic!("host")),
            HostFunction::new("cancels", &["value"], move |_, args: &[Value]| {
                signal.cancel();
                Ok(HostCallReport::Success {
                    value: args[0].clone(),
                    warnings: Vec::new(),
                })
            }),
        ])
        .unwrap();
    let mut evaluator = Evaluator::new();
    for (source, expected) in [
        ("[x, x]", r#"["held","held"]"#),
        (
            "{f: function(a) [a, 1 / 0], r: f(x)}.r",
            "error DIVISION_BY_ZERO",
        ),
        (
            "for i in [x, x] return [i, 1 / 0]",
            "error DIVISION_BY_ZERO",
        ),
        ("[x, panics(x)]", "failure HostPanic"),
        ("[x, cancels(x)]", "failure Cancelled"),
    ] {
        let held: Arc<str> = "held".into();
        let weak: Weak<str> = Arc::downgrade(&held);
        let input = environment
            .prepare_input([("x", Value::String(held))])
            .unwrap();
        let program = environment.compile(source).unwrap();
        assert_eq!(
            observed(evaluator.evaluate(&program, Some(&input), &context)),
            expected
        );
        drop(input);
        assert!(weak.upgrade().is_none(), "{source}");
    }
}

#[test]
fn threads_share_a_program_and_an_input_with_their_own_evaluators() {
    let environment = Environment::new(["x", "worker"]).unwrap();
    let program = environment.compile("x * 100 + worker").unwrap();
    let shared = environment
        .prepare_input([("x", Value::from(3_i64)), ("worker", Value::from(0_i64))])
        .unwrap();
    std::thread::scope(|scope| {
        for worker in 1..=4_i64 {
            let (program, shared) = (&program, &shared);
            scope.spawn(move || {
                let mut own = shared.clone();
                own.set("worker", Value::from(worker)).unwrap();
                let mut evaluator = Evaluator::new();
                let context = EvaluationContext::new();
                for _ in 0..100 {
                    assert_eq!(
                        observed(evaluator.evaluate(program, Some(&own), &context)),
                        (300 + worker).to_string()
                    );
                    assert_eq!(
                        observed(evaluator.evaluate(program, Some(shared), &context)),
                        "300"
                    );
                }
            });
        }
    });
}
