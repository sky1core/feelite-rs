// SPDX-License-Identifier: Apache-2.0
#[path = "../support/evaluation_outcomes.rs"]
mod evaluation_outcomes;
use crate::*;
use std::sync::Arc;

fn environment(cb: Arc<HostCallback>) -> Environment {
    Environment::new(Vec::<&str>::new())
        .unwrap()
        .with_host_functions(vec![HostFunction::new("mark", &[], move |ctx, args| {
            cb(ctx, args)
        })])
        .unwrap()
}

// Registrations replace environment identity, while clones retain it. A pre-cancelled
// evaluation does not invoke the callback.
#[test]
fn caller_and_registration_identity_control_invocation() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    let key = ContextKey::<u64>::new();
    let callback_key = key.clone();
    let calls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&calls);
    let cb: Arc<HostCallback> = Arc::new(move |ctx, _| {
        count.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallReport::Success {
            value: Value::Boolean(ctx.value(&callback_key) == Some(&99)),
            warnings: vec![],
        })
    });
    let own = environment(Arc::clone(&cb));
    let program = own.compile("mark()").unwrap();
    let (context, signal) = EvaluationContext::cancellable();
    let context = context.with_value(&key, 99);
    let input = own.prepare_input([]).unwrap();
    assert!(matches!(
        program.evaluate_with_context(Some(&input), &context),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
    let foreign_same = environment(cb);
    let foreign_other = environment(Arc::new(|_, _| panic!("foreign callback must not run")));
    let plain = Environment::new(Vec::<&str>::new()).unwrap();
    for other in [&foreign_same, &foreign_other, &plain] {
        let input = other.prepare_input([]).unwrap();
        assert!(matches!(
            program.evaluate_with_context(Some(&input), &context),
            Err(RuntimeFailure::EnvironmentMismatch)
        ));
    }
    assert!(matches!(
        own.compile("true")
            .unwrap()
            .evaluate_with_context(Some(&foreign_same.prepare_input([]).unwrap()), &context),
        Err(RuntimeFailure::EnvironmentMismatch)
    ));
    assert!(matches!(
        plain.compile("true").unwrap().evaluate_with_context(
            Some(
                &Environment::new(Vec::<&str>::new())
                    .unwrap()
                    .prepare_input([])
                    .unwrap()
            ),
            &context,
        ),
        Err(RuntimeFailure::EnvironmentMismatch)
    ));
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_context(None, &context),
        Err(RuntimeFailure::Cancelled)
    ));
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

// Host issues retain their report order. Each issue's code and cause are associated with the
// call-site source, span and operation.
#[test]
fn owned_issues_keep_order_and_use_only_call_site_provenance() {
    let owned_code = String::from("custom host warning");
    let host = environment(Arc::new(move |_, _| {
        Ok(HostCallReport::Failure {
            warnings: vec![HostIssue {
                code: owned_code.clone(),
                message: "warning body".into(),
                cause: "warning cause".into(),
            }],
            error: HostIssue {
                code: "first host problem".into(),
                message: "first error body".into(),
                cause: "error cause".into(),
            },
        })
    }));
    let program = host.compile("1 + mark()").unwrap();
    let seen = program
        .evaluate_with_context(None, &EvaluationContext::new())
        .unwrap();
    let EvaluationOutcome::WithWarnings {
        value: Value::Null,
        warnings,
        error: Some(error),
    } = seen
    else {
        panic!("expected null and ordered diagnostics")
    };
    assert_eq!(warnings.len(), 1);
    assert_eq!(
        (
            warnings[0].code.as_ref(),
            warnings[0].cause.as_ref(),
            warnings[0].operation.as_ref()
        ),
        ("custom host warning", "warning cause", "mark")
    );
    assert_eq!(
        (
            error.code.as_ref(),
            error.cause.as_ref(),
            error.operation.as_ref(),
            error.span.start,
            error.span.end
        ),
        ("first host problem", "error cause", "mark", 4, 10)
    );
}

#[test]
fn host_failure_preserves_each_warning_before_the_error() {
    let host = environment(Arc::new(|_, _| {
        Ok(HostCallReport::Failure {
            warnings: ["FIRST", "SECOND"]
                .map(|code| HostIssue {
                    code: code.into(),
                    message: "warning body".into(),
                    cause: String::new(),
                })
                .into(),
            error: HostIssue {
                code: "HOST_ERROR".into(),
                message: "error body".into(),
                cause: String::new(),
            },
        })
    }));
    let program = host.compile("mark()").unwrap();
    let EvaluationOutcome::WithWarnings {
        value: Value::Null,
        warnings,
        error: Some(error),
    } = program.evaluate().unwrap()
    else {
        panic!("expected warnings and the terminal error");
    };
    assert_eq!(warnings.len(), 2);
    assert_eq!(warnings[0].code, "FIRST");
    assert_eq!(warnings[1].code, "SECOND");
    assert_eq!(error.code, "HOST_ERROR");
    assert_eq!(&*error.message, "error body");
}

// Host effects and diagnostics are preserved. Host failure and cancellation at an admission
// boundary have distinct outcomes.
#[test]
fn callback_failure_and_cancellation_are_distinct_and_ordered() {
    let (ctx, signal) = EvaluationContext::cancellable();
    let host = environment(Arc::new(move |_, _| {
        signal.cancel();
        Err(Box::new(std::io::Error::other("cause retained")))
    }));
    let result = host
        .compile("mark()")
        .unwrap()
        .evaluate_with_context(None, &ctx);
    assert!(
        matches!(result,Err(RuntimeFailure::HostError(e)) if e.downcast_ref::<std::io::Error>().is_some())
    );
    let (ctx, signal) = EvaluationContext::cancellable();
    let host = environment(Arc::new(move |_, _| {
        signal.cancel();
        Ok(HostCallReport::Success {
            value: Value::source_function(),
            warnings: vec![],
        })
    }));
    assert!(matches!(
        host.compile("mark()")
            .unwrap()
            .evaluate_with_context(None, &ctx),
        Err(RuntimeFailure::Cancelled)
    ));
}

#[test]
fn a_callback_panic_is_reported_whatever_its_payload_does() {
    struct Again(u8);
    impl Drop for Again {
        fn drop(&mut self) {
            if self.0 > 0 {
                std::panic::panic_any(Self(self.0 - 1));
            }
        }
    }

    for depth in 0..3 {
        let (ctx, signal) = EvaluationContext::cancellable();
        let program = environment(Arc::new(move |_, _| {
            signal.cancel();
            std::panic::panic_any(Again(depth))
        }))
        .compile("mark()")
        .unwrap();
        assert!(matches!(
            program.evaluate_with_context(None, &ctx),
            Err(RuntimeFailure::HostPanic)
        ));
    }
}

#[test]
fn invalid_nested_return_stops_later_callbacks() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    let later_calls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&later_calls);
    let env = Environment::new(Vec::<&str>::new())
        .unwrap()
        .with_host_functions(vec![
            HostFunction::new("fetch", &[], |_, _| {
                let record = Value::new_context(vec![Entry {
                    name: "f".into(),
                    value: Value::source_function(),
                }])
                .unwrap();
                Ok(HostCallReport::Success {
                    value: Value::new_list(vec![record]).unwrap(),
                    warnings: vec![],
                })
            }),
            HostFunction::new("later", &[], move |_, _| {
                count.fetch_add(1, Ordering::Relaxed);
                Ok(HostCallReport::Success {
                    value: Value::Null,
                    warnings: vec![],
                })
            }),
        ])
        .unwrap();
    assert!(matches!(
        env.compile("[fetch(),later()]").unwrap().evaluate(),
        Err(RuntimeFailure::HostInvalidValue(BindingError::InvalidValue))
    ));
    assert_eq!(later_calls.load(Ordering::Relaxed), 0);
}

fn evaluate_host_return(value: Value, source: &str) -> Result<EvaluationOutcome, RuntimeFailure> {
    evaluate_host_report(
        HostCallReport::Success {
            value,
            warnings: Vec::new(),
        },
        source,
    )
}

fn evaluate_host_report(
    report: HostCallReport,
    source: &str,
) -> Result<EvaluationOutcome, RuntimeFailure> {
    let env = Environment::new(Vec::<&str>::new())
        .unwrap()
        .with_host_functions(vec![HostFunction::new("fetch", &[], move |_, _| {
            Ok(report.clone())
        })])
        .unwrap();
    env.compile(source).unwrap().evaluate()
}

#[test]
fn host_return_preserves_value_independent_of_prior_values() {
    let strings = |bytes| {
        let text = Value::new_string(&vec![b'a'; bytes]).unwrap();
        Value::new_list(vec![text.clone(), text]).unwrap()
    };
    for (source, expected) in [("count(fetch())", 2), ("count([true]) + count(fetch())", 3)] {
        let Ok(EvaluationOutcome::Value(result)) = evaluate_host_return(strings(250), source)
        else {
            panic!("exact 500-byte host value must fit: {source}")
        };
        assert_eq!(
            result.as_number().unwrap().to_decimal_text().unwrap(),
            expected.to_string()
        );
    }

    let nested = |len| {
        let inner = Value::new_list(vec![Value::Boolean(true); len]).unwrap();
        Value::new_list(vec![inner]).unwrap()
    };
    // Root and inner lists count as separate rows in the one returned value.
    for (source, expected) in [
        ("count(fetch())", 1),
        ("count([1,2,3]) + count(fetch())", 4),
    ] {
        let Ok(EvaluationOutcome::Value(result)) = evaluate_host_return(nested(6), source) else {
            panic!("exact eight-item host value must fit: {source}")
        };
        assert_eq!(
            result.as_number().unwrap().to_decimal_text().unwrap(),
            expected.to_string()
        );
    }
}

// Invalid nested host values are rejected.
#[test]
fn host_return_refuses_invalid_nested_values() {
    for key in ["가", "é"] {
        let val = Value::new_context(vec![Entry {
            name: key.into(),
            value: Value::Null,
        }])
        .unwrap();
        assert!(matches!(
            evaluate_host_return(val, &format!("fetch().{key}")),
            Ok(EvaluationOutcome::Value(Value::Null))
        ));
    }
    for key in ["a b", "a+b", "e\u{301}", "\u{301}e", ""] {
        assert!(matches!(
            Value::new_context(vec![Entry {
                name: key.into(),
                value: Value::Null
            }]),
            Err(ValueBuildError::InvalidValue)
        ));
    }
    for source in ["count(fetch())", "count([1,2,3]) + count(fetch())"] {
        for rows in [
            vec![Value::source_function(), Value::Null],
            vec![Value::Null, Value::source_function()],
        ] {
            assert!(
                matches!(
                    evaluate_host_return(Value::new_list(rows).unwrap(), source,),
                    Err(RuntimeFailure::HostInvalidValue(BindingError::InvalidValue))
                ),
                "{source}"
            );
        }
    }
}

#[test]
fn host_failure_stops_before_consuming_a_result() {
    let report = HostCallReport::Failure {
        warnings: vec![],
        error: HostIssue {
            code: "HOST_TEST".into(),
            message: "host refused the call".into(),
            cause: String::new(),
        },
    };
    let Ok(EvaluationOutcome::NullWithError(reported)) =
        evaluate_host_report(report, "count([true]) + count(fetch())")
    else {
        panic!("expected the error from fetch")
    };
    assert_eq!(reported.code, "HOST_TEST");
    assert_eq!(reported.operation.as_ref(), "fetch");
}

#[test]
fn host_reports_reject_empty_diagnostic_codes() {
    let issue = |code: &str| HostIssue {
        code: code.into(),
        message: "bad report".into(),
        cause: String::new(),
    };
    for report in [
        HostCallReport::Success {
            value: Value::Null,
            warnings: vec![issue("")],
        },
        HostCallReport::Failure {
            warnings: vec![issue("")],
            error: issue("FAIL"),
        },
        HostCallReport::Failure {
            warnings: vec![issue("WARN")],
            error: issue(""),
        },
    ] {
        assert!(matches!(
            evaluate_host_report(report, "fetch()"),
            Err(RuntimeFailure::InvalidHostReport(_))
        ));
    }
}

// Public numeric limits apply to all numeric leaves before dispatching the host callback.
#[test]
fn public_numeric_host_argument_is_checked_before_the_callback() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let calls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&calls);
    let environment = Environment::new(Vec::<&str>::new())
        .unwrap()
        .with_host_functions(vec![HostFunction {
            name: "mark".into(),
            parameters: vec!["arg".into()],
            invoke: Arc::new(move |_, args| {
                count.fetch_add(1, Ordering::Relaxed);
                Ok(HostCallReport::Success {
                    value: args[0].clone(),
                    warnings: Vec::new(),
                })
            }),
        }])
        .unwrap();

    let tiny = format!("0.{}1", "0".repeat(37));
    let feelite::ValueEvaluationError::Diagnostic(bad) = environment
        .compile(&format!("count(mark([{{n: 1+{tiny}}}]))"))
        .unwrap()
        .evaluate_value()
        .unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(bad.code, "NUMBER_OVERFLOW");
    assert_eq!(calls.load(Ordering::Relaxed), 0);

    let good = environment
        .compile(&format!("count(mark([{{n: (1+{tiny})-{tiny}}}]))"))
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(good.to_json(usize::MAX).unwrap(), b"1");
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

#[test]
fn public_numeric_host_ingress_excludes_overprecision_before_binding() {
    let text = format!("1.{}1", "0".repeat(37));
    assert!(matches!(
        Value::new_number(&text),
        Err(ValueBuildError::InvalidNumber(_))
    ));
    assert!(Value::from_json(format!("[{text}]").as_bytes()).is_err());
    let nested = Value::from_json(b"[1.0000000000000000000000000000000000000]").unwrap();
    let env = Environment::new(["x"]).unwrap();
    let input = env.prepare_input([("x", nested.clone())]).unwrap();
    let observed = env
        .compile("count(x)")
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    assert_eq!(observed.to_json(usize::MAX).unwrap(), b"1");
    let Ok(EvaluationOutcome::Value(value)) = evaluate_host_return(nested, "count(fetch())") else {
        panic!("a public nested number must be usable");
    };
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"1");
}
