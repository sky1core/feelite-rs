// SPDX-License-Identifier: Apache-2.0
#[path = "support/throughput.rs"]
mod throughput;
use throughput::wide_lookup;

use feelite::{
    Environment, EvaluationContext, HostCallReport, HostFunction, HostIssue, RuntimeFailure, Value,
    ValueBuildError,
};
use std::sync::Arc;

// The callback return must fit the logical item limit before another expression can consume it.
#[test]
fn host_return_uses_the_fixed_item_limit() {
    assert!(matches!(
        Value::new_list(vec![Value::Boolean(true); 120_000]),
        Err(ValueBuildError::ResourceLimit)
    ));
    let value = Value::new_list(vec![Value::Boolean(true); 70_000]).unwrap();
    let env = Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![HostFunction {
            name: "hostlist".into(),
            parameters: vec![],
            invoke: Arc::new(move |_, _| {
                Ok(HostCallReport::Success {
                    value: value.clone(),
                    warnings: vec![],
                })
            }),
        }])
        .unwrap();
    let program = env.compile("count(hostlist())").unwrap();
    assert_eq!(
        program.evaluate_value().unwrap().to_json().unwrap(),
        b"70000"
    );
    assert!(
        matches!(env.compile("concatenate(hostlist(),hostlist())").unwrap().evaluate(),Err(RuntimeFailure::Diagnostic(d)) if d.code=="RESOURCE_LIMIT" && d.operation.as_ref()=="concatenate")
    );
}

#[test]
fn host_return_checks_fixed_byte_and_string_limits() {
    let text = Value::new_string(&vec![b'a'; 50_000]).unwrap();
    assert!(matches!(
        Value::new_list(vec![text.clone(); 32]),
        Err(ValueBuildError::ResourceLimit)
    ));
    let value = Value::new_list(vec![text; 16]).unwrap();
    let env = Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![
            HostFunction::new("hostlist", &[], move |_, _| {
                Ok(HostCallReport::Success {
                    value: value.clone(),
                    warnings: vec![],
                })
            }),
            HostFunction::new("oversize", &[], |_, _| {
                Ok(HostCallReport::Success {
                    value: Value::String("a".repeat(80_000).into()),
                    warnings: vec![],
                })
            }),
        ])
        .unwrap();
    assert_eq!(
        env.compile("count(hostlist())")
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        b"16"
    );
    let oversized = env.compile("string length(oversize())").unwrap();
    assert!(
        matches!(oversized.evaluate(),Err(RuntimeFailure::Diagnostic(error)) if error.code=="RESOURCE_LIMIT" && error.operation.as_ref()=="oversize")
    );
    assert!(
        matches!(oversized.evaluate_value(),Err(feelite::ValueEvaluationError::Runtime(RuntimeFailure::Diagnostic(error))) if error.code=="RESOURCE_LIMIT" && error.operation.as_ref()=="oversize")
    );
}

#[test]
fn repeated_host_calls_receive_small_and_large_arguments() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    let invocations = Arc::new(AtomicUsize::new(0));
    let observed = invocations.clone();
    let sink = HostFunction::new("sink", &["v"], move |_, _| {
        observed.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallReport::Success {
            value: Value::Boolean(true),
            warnings: vec![],
        })
    });
    let env = Environment::new(["repeats", "xs"])
        .unwrap()
        .with_host_functions(vec![sink])
        .unwrap();
    let p = env
        .compile("every i in repeats satisfies sink(xs)")
        .unwrap();
    let context = EvaluationContext::new();
    let observe = |rows| {
        let input = env
            .prepare_input([
                ("repeats", Value::new_list(vec![Value::from(1); 2]).unwrap()),
                ("xs", Value::new_list(vec![Value::from(1); rows]).unwrap()),
            ])
            .unwrap();
        let before = invocations.load(Ordering::Relaxed);
        let output = p.evaluate_with_context(Some(&input), &context).unwrap();
        assert_eq!(invocations.load(Ordering::Relaxed) - before, 2);
        assert!(matches!(
            output,
            feelite::EvaluationOutcome::Value(Value::Boolean(true))
        ));
    };
    observe(1);
    observe(1_000);
}

// The out-of-range argument fails publication. No later argument traversal or callback is
// needed.
#[test]
fn first_host_argument_error_prevents_dispatch() {
    use feelite::EvaluationOutcome;
    use std::sync::atomic::{AtomicUsize, Ordering};

    let calls = Arc::new(AtomicUsize::new(0));
    let observed = calls.clone();
    let sink = HostFunction::new("sink", &["first", "second"], move |_, _| {
        observed.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallReport::Success {
            value: Value::Boolean(true),
            warnings: vec![],
        })
    });
    let env = Environment::new(["xs"])
        .unwrap()
        .with_host_functions(vec![sink])
        .unwrap();
    let input = |rows| {
        env.prepare_input([("xs", Value::new_list(vec![Value::from(1); rows]).unwrap())])
            .unwrap()
    };
    let big = input(2_048);
    let small = input(1);
    let decimal = "9".repeat(38);
    for source in [
        format!("sink({decimal}+{decimal},xs)"),
        format!("sink([{decimal}+{decimal}],xs)"),
    ] {
        let program = env.compile(&source).unwrap();
        for input in [&small, &big] {
            let outcome = program.evaluate_prepared(input);
            assert!(matches!(outcome, Ok(EvaluationOutcome::NullWithError(e))
                if e.code == "NUMBER_OVERFLOW" && e.operation.as_ref() == "sink"));
        }
    }
    assert_eq!(calls.load(Ordering::Relaxed), 0);
    // Valid trees likewise need only their cached classification; a large
    // second argument is not itself evidence of expensive validation.
    assert!(matches!(
        env.compile("sink(1,xs)").unwrap().evaluate_prepared(&big),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

#[test]
fn host_argument_validation_preserves_the_whole_argument_list_contract() {
    use feelite::EvaluationOutcome;
    use std::sync::atomic::{AtomicUsize, Ordering};

    let calls = Arc::new(AtomicUsize::new(0));
    let observed = Arc::clone(&calls);
    let names: Vec<_> = (0..2048).map(|index| format!("arg{index}")).collect();
    let parameters: Vec<_> = names.iter().map(String::as_str).collect();
    let sink = HostFunction::new("sink", &parameters, move |_, args| {
        observed.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallReport::Success {
            value: args[args.len() - 1].clone(),
            warnings: vec![],
        })
    });
    let env = Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![sink])
        .unwrap();
    let ones = "1".repeat(38);
    let nines = "9".repeat(38);
    let tail = ",true".repeat(parameters.len() - 1);
    let valid = env.compile(&format!("sink({ones}+{ones}{tail})")).unwrap();
    let invalid = env.compile(&format!("sink({nines}+{ones}{tail})")).unwrap();
    let overflow = invalid.evaluate().unwrap();
    assert_eq!(calls.load(Ordering::Relaxed), 0);
    let success = valid.evaluate().unwrap();
    assert_eq!(calls.load(Ordering::Relaxed), 1);
    assert!(
        matches!(&overflow, EvaluationOutcome::NullWithError(d)
        if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "sink"),
        "{overflow:?}"
    );
    assert!(matches!(
        success,
        EvaluationOutcome::Value(Value::Boolean(true))
    ));
}

// A stopped evaluation must not call the host.
#[test]
fn stopped_host_arguments_have_no_host_effect() {
    use feelite::{Entry, EvaluationOutcome, EvaluationStop};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Instant;

    let calls = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&calls);
    let sink = HostFunction::new("sink", &["v"], move |_, args| {
        let payload = args[0].get("payload").unwrap().as_list().unwrap();
        assert_eq!(payload.len(), 64);
        seen.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallReport::Success {
            value: Value::Boolean(true),
            warnings: vec![],
        })
    });
    let env = Environment::new(["x"])
        .unwrap()
        .with_host_functions(vec![sink])
        .unwrap();
    let input = env
        .prepare_input([(
            "x",
            Value::new_context(vec![Entry {
                name: "payload".into(),
                value: Value::new_list(vec![Value::Boolean(false); 64]).unwrap(),
            }])
            .unwrap(),
        )])
        .unwrap();
    let program = env.compile("sink(x)").unwrap();
    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    let expired = EvaluationContext::new().with_deadline(Instant::now());
    for (context, expected) in [
        (cancelled, EvaluationStop::Cancelled),
        (expired, EvaluationStop::DeadlineExceeded),
    ] {
        let result = program.evaluate_with_context(Some(&input), &context);
        assert!(
            matches!(result, Err(RuntimeFailure::Stopped(actual)) if actual == expected),
            "{result:?}"
        );
        assert_eq!(calls.load(Ordering::Relaxed), 0);
    }

    let context = EvaluationContext::new();
    assert!(matches!(
        program.evaluate_with_context(Some(&input), &context),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

// Refusing work while evaluating an argument does not execute the host callback.
#[test]
fn refused_argument_evaluation_has_no_host_effect() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    let calls = Arc::new(AtomicUsize::new(0));
    let observed = calls.clone();
    let sink = HostFunction::new("sink", &["v"], move |_, args| {
        assert_eq!(args[0].as_list().unwrap().len(), 32);
        observed.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallReport::Success {
            value: Value::Boolean(true),
            warnings: vec![],
        })
    });
    let env = Environment::new([] as [&str; 0])
        .unwrap()
        .with_host_functions(vec![sink])
        .unwrap();
    let source = env.compile("sink(for i in 1..32 return i)").unwrap();
    let refusal = env
        .compile("sink(for i in 1..100000 return true)")
        .unwrap()
        .evaluate();
    assert!(matches!(refusal, Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"));
    assert_eq!(calls.load(Ordering::Relaxed), 0);
    assert!(matches!(source.evaluate_value(), Ok(Value::Boolean(true))));
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

// The number of warnings an evaluation keeps uses the item limit of a value.
#[test]
fn retained_host_warnings_use_the_value_item_limit() {
    let warn = HostFunction::new("warn", &[], |_, _| {
        let issue = HostIssue {
            code: "W".into(),
            message: String::new(),
            cause: String::new(),
        };
        Ok(HostCallReport::Success {
            value: Value::Boolean(true),
            warnings: vec![issue; 50],
        })
    });
    let env = Environment::new([] as [&str; 0])
        .unwrap()
        .with_host_functions(vec![warn])
        .unwrap();
    let refusal = env
        .compile("count(for i in 1..4001 return warn())")
        .unwrap()
        .evaluate();
    assert!(matches!(refusal, Err(RuntimeFailure::Diagnostic(d))
        if d.code == "RESOURCE_LIMIT" && d.message.as_ref() == "retained warning count"));
}

// Cancellation is honored before subsequent work (here, inspecting the host return), not retroactively.
#[test]
fn cancellation_during_a_host_callback_stops_at_the_return_boundary() {
    use feelite::EvaluationStop;
    let (context, signal) = EvaluationContext::cancellable();
    let callback = HostFunction::new("stopnow", &[], move |_, _| {
        signal.cancel();
        Ok(HostCallReport::Success {
            value: Value::Boolean(true),
            warnings: vec![],
        })
    });
    let env = Environment::new([] as [&str; 0])
        .unwrap()
        .with_host_functions(vec![callback])
        .unwrap();
    let program = env.compile("stopnow()").unwrap();
    assert!(matches!(
        program.evaluate_with_context(None, &context),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
}

#[test]
fn host_preserves_warning_text_and_can_refuse_an_entire_report() {
    use feelite::{EvaluationOutcome, HostIssue};

    let warning = |name, count, bytes: usize| {
        HostFunction::new(name, &[], move |_, _| {
            Ok(HostCallReport::Success {
                value: Value::Boolean(true),
                warnings: (0..count)
                    .map(|_| HostIssue {
                        code: "HOST_WARNING".into(),
                        message: "x".repeat(bytes),
                        cause: String::new(),
                    })
                    .collect(),
            })
        })
    };
    let env = Environment::new([] as [&str; 0])
        .unwrap()
        .with_host_functions(vec![
            warning("shortwarn", 1, 1),
            warning("manywarn", 1280, 32),
            warning("longwarn", 1, 64 << 10),
        ])
        .unwrap();
    for (name, count, bytes) in [
        ("shortwarn", 1, 1),
        ("manywarn", 1280, 32),
        ("longwarn", 1, 64 << 10),
    ] {
        let program = env.compile(&format!("{name}()")).unwrap();
        assert!(
            matches!(program.evaluate(), Ok(EvaluationOutcome::WithWarnings { value, warnings, error: None })
            if value.as_bool() == Some(true) && warnings.len() == count
            && warnings.iter().all(|warning| warning.code == "HOST_WARNING" && warning.message.len() == bytes))
        );
    }
    let (rows, key) = wide_lookup(7500);
    let env = Environment::new(["rows", "key"])
        .unwrap()
        .with_host_functions(vec![warning("manywarn", 16, 60_000)])
        .unwrap();
    let input = env
        .prepare_input([
            ("rows", rows),
            ("key", Value::new_string(key.as_bytes()).unwrap()),
        ])
        .unwrap();
    let program = env
        .compile("if get value(rows,key) then (for i in 1..80 return manywarn()) else []")
        .unwrap();
    assert!(matches!(
        program.evaluate_prepared(&input),
        Err(RuntimeFailure::Diagnostic(error))
            if error.code == "RESOURCE_LIMIT" && error.operation.as_ref() == "manywarn"
    ));
}

// Host calls return the callback value without adding a collection wrapper.
#[test]
fn a_deep_host_return_is_not_wrapped_in_an_extra_collection() {
    const HEIGHT: usize = 400;
    let value = (0..HEIGHT).fold(Value::Boolean(true), |child, _| {
        Value::new_list(vec![child]).unwrap()
    });
    let callback = HostFunction::new("deep", &[], move |_, _| {
        Ok(HostCallReport::Success {
            value: value.clone(),
            warnings: Vec::new(),
        })
    });
    let environment = Environment::new([] as [&str; 0])
        .unwrap()
        .with_host_functions(vec![callback])
        .unwrap();
    let result = environment
        .compile("deep()")
        .unwrap()
        .evaluate_value()
        .unwrap();
    let mut node = &result;
    for _ in 0..HEIGHT {
        let [child] = node.as_list().unwrap() else {
            panic!("expected a single child");
        };
        node = child;
    }
    assert_eq!(node.as_bool(), Some(true));
}

#[test]
fn source_context_preserves_the_key_and_evaluated_child() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let received = Arc::new(AtomicUsize::new(0));
    let count = received.clone();
    let callback = HostFunction::new("child", &[], move |_, _| {
        count.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallReport::Success {
            value: Value::new_string(b"abc").unwrap(),
            warnings: vec![],
        })
    });
    let env = Environment::new::<&str>([])
        .unwrap()
        .with_host_functions(vec![callback])
        .unwrap();
    let value = env
        .compile("{abc:child()}")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(received.load(Ordering::Relaxed), 1);
    assert_eq!(value.to_json().unwrap(), br#"{"abc":"abc"}"#);
}
