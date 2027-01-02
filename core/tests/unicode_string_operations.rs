// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

use feelite::{Environment, EvaluationContext, EvaluationOutcome, RuntimeFailure, Value, compile};

// String length counts Unicode code points.
#[test]
fn utf8_codepoint_count_and_cancellation() {
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("string length(x)").unwrap();
    let scalar_count = 16_000;
    let (stopped, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    for scalar in ["a", "😀"] {
        let text = scalar.repeat(scalar_count);
        let value = Value::new_string(text.as_bytes()).unwrap();
        let input = env.prepare_input([("x", value)]).unwrap();
        let context = EvaluationContext::new();
        let run = |context| program.evaluate_with_context(Some(&input), context);
        let Ok(EvaluationOutcome::Value(value)) = run(&context) else {
            panic!("missing scalar count for {scalar:?}");
        };
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            scalar_count.to_string().as_bytes()
        );
        assert!(matches!(run(&stopped), Err(RuntimeFailure::Cancelled)));
    }
}

// A prefix or suffix longer than the input cannot match.
#[test]
fn overlong_affixes_do_not_match() {
    let env = Environment::new(["x", "pattern"]).unwrap();
    for op in ["starts with", "ends with"] {
        let program = env.compile(&format!("{op}(x, pattern)")).unwrap();
        for bytes in [1, 48_000] {
            let input = env
                .prepare_input([
                    ("x", Value::new_string(&vec![b'a'; bytes]).unwrap()),
                    (
                        "pattern",
                        Value::new_string(&vec![b'a'; bytes + 1]).unwrap(),
                    ),
                ])
                .unwrap();
            evaluation_outcomes::assert_value(&program, Some(&input), |value| {
                assert_eq!(value.as_bool(), Some(false));
            });
        }
    }
}

#[test]
fn utf8_substring_counts_codepoints() {
    let program = compile(r#"substring("a😀éz",2,2)"#).unwrap();
    evaluation_outcomes::assert_value(&program, None, |value| {
        assert_eq!(value.as_str(), Some("😀é"));
    });
}

#[test]
fn join_preserves_repeated_separators() {
    let env = Environment::new(["xs", "sep"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            memory_bytes: 16 << 10,
            ..Default::default()
        });
    let program = env.compile("string join(xs, sep)").unwrap();
    let words = ["a", "b", "c", "d"];
    for (count, fits) in [(300, true), (11_000, false)] {
        let separator = "é".repeat(count);
        let items = words
            .into_iter()
            .flat_map(|word| [Value::Null, Value::new_string(word.as_bytes()).unwrap()])
            .collect();
        let input = env
            .prepare_input([
                ("xs", Value::new_list(items).unwrap()),
                ("sep", Value::new_string(separator.as_bytes()).unwrap()),
            ])
            .unwrap();
        if fits {
            let expected = words.join(&separator);
            evaluation_outcomes::assert_value(&program, Some(&input), |value| {
                assert_eq!(value.as_str(), Some(expected.as_str()));
            });
        } else {
            assert!(matches!(program.evaluate_prepared(&input),
                Err(RuntimeFailure::Diagnostic(d))
                    if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "string join"));
        }
    }
}

// Substring positions and lengths are integer code-point counts with bounds.
#[test]
fn substring_bounds_argument_failures_and_short_edge_slices() {
    let env = feelite::Environment::new(["s"]).unwrap();
    let observe = |repeat| {
        let input = env
            .prepare_input([(
                "s",
                feelite::Value::String(format!("é{}🐎", "a".repeat(repeat)).into()),
            )])
            .unwrap();
        let env_ref = &env;
        move |formula: &str| {
            let program = env_ref.compile(formula).unwrap();
            program.evaluate_prepared(&input).unwrap()
        }
    };
    for run in [observe(8), observe(60_000)] {
        for formula in ["substring(s,0)", "substring(s,1,0)"] {
            assert!(
                matches!(run(formula), feelite::EvaluationOutcome::NullWithError(d)
            if d.code == "INVALID_ARGUMENT"),
                "{formula}"
            );
        }
        assert!(
            matches!(run("substring(s,1.5)"), feelite::EvaluationOutcome::Invalid {error,..}
        if error.code == "SUBSET_UNSUPPORTED")
        );
        for (source, expected) in [("substring(s,1,1)", "é"), ("substring(s,-1,1)", "🐎")] {
            assert!(
                matches!(run(source), feelite::EvaluationOutcome::Value(v)
            if v.as_str() == Some(expected)),
                "{source}"
            );
        }
        for equation in [
            r#"substring before(s,"")"#,
            r#"substring before("x",s)"#,
            r#"substring after("x",s)"#,
        ] {
            assert!(
                matches!(run(equation), feelite::EvaluationOutcome::Value(v)
            if v.as_str() == Some("")),
                "{equation}"
            );
        }
    }
}
