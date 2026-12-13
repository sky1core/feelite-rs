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
        Ok(HostCallReport {
            value: Value::Boolean(ctx.value(&callback_key) == Some(&99)),
            issues: vec![],
        })
    });
    let own = environment(Arc::clone(&cb));
    let program = own.compile("mark()").unwrap();
    let (context, signal) = EvaluationContext::cancellable();
    let context = context.with_value(&key, 99);
    let input = own.prepare_input([]).unwrap();
    assert!(matches!(
        program.evaluate_with_options(Some(&input), &context, crate::EvaluationOptions::default()),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
    let foreign_same = environment(cb);
    let foreign_other = environment(Arc::new(|_, _| panic!("foreign callback must not run")));
    let plain = Environment::new(Vec::<&str>::new()).unwrap();
    for other in [&foreign_same, &foreign_other, &plain] {
        let input = other.prepare_input([]).unwrap();
        assert!(matches!(
            program.evaluate_with_options(
                Some(&input),
                &context,
                crate::EvaluationOptions::default()
            ),
            Err(RuntimeFailure::EnvironmentMismatch)
        ));
    }
    assert!(matches!(
        own.compile("true").unwrap().evaluate_with_options(
            Some(&foreign_same.prepare_input([]).unwrap()),
            &context,
            crate::EvaluationOptions::default()
        ),
        Err(RuntimeFailure::EnvironmentMismatch)
    ));
    assert!(matches!(
        plain.compile("true").unwrap().evaluate_with_options(
            Some(
                &Environment::new(Vec::<&str>::new())
                    .unwrap()
                    .prepare_input([])
                    .unwrap()
            ),
            &context,
            crate::EvaluationOptions::default()
        ),
        Err(RuntimeFailure::EnvironmentMismatch)
    ));
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_options(None, &context, crate::EvaluationOptions::default()),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

// Host issues retain their report order. Each issue's code and cause are associated with the
// call-site source, span and operation.
#[test]
fn owned_issues_keep_order_and_use_only_call_site_provenance() {
    let owned_code = String::from("custom host warning");
    let host = environment(Arc::new(move |_, _| {
        Ok(HostCallReport {
            value: Value::from(4),
            issues: vec![
                HostIssue::Warning {
                    code: owned_code.clone(),
                    message: "warning body".into(),
                    cause: "warning cause".into(),
                },
                HostIssue::Error {
                    code: "first host problem".into(),
                    message: "first error body".into(),
                    cause: "error cause".into(),
                },
                HostIssue::Warning {
                    code: String::new(),
                    message: "ignored tail".into(),
                    cause: String::new(),
                },
            ],
        })
    }));
    let program = host.compile("1 + mark()").unwrap();
    let seen = program
        .evaluate_with_options(
            None,
            &EvaluationContext::new(),
            crate::EvaluationOptions::default(),
        )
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
fn host_terminal_issue_excludes_tail_from_publication() {
    fn observe(with_tail: bool) -> EvaluationOutcome {
        let host = environment(Arc::new(move |_, _| {
            let mut issues = vec![
                HostIssue::Warning {
                    code: "VISIBLE_WARNING".into(),
                    message: "warning body".into(),
                    cause: String::new(),
                },
                HostIssue::Error {
                    code: "FIRST_HOST_ERROR".into(),
                    message: "first error body".into(),
                    cause: String::new(),
                },
            ];
            if with_tail {
                issues.push(HostIssue::Warning {
                    code: "UNREACHABLE_WARNING".into(),
                    message: "x".repeat(1 << 20),
                    cause: String::new(),
                });
            }
            Ok(HostCallReport {
                value: Value::Null,
                issues,
            })
        }));
        let program = host.compile("mark()").unwrap();
        program.evaluate().unwrap()
    }

    // The terminal issue must not depend on unreachable text.
    for with_tail in [false, true] {
        let outcome = observe(with_tail);
        let EvaluationOutcome::WithWarnings {
            value: Value::Null,
            warnings,
            error: Some(error),
        } = outcome
        else {
            panic!("the report must terminate at its first error");
        };
        assert_eq!(warnings.len(), 1);
        assert_eq!(warnings[0].code, "VISIBLE_WARNING");
        assert_eq!(error.code, "FIRST_HOST_ERROR");
        assert_eq!(&*error.message, "first error body");
    }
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
    let result = host.compile("mark()").unwrap().evaluate_with_options(
        None,
        &ctx,
        crate::EvaluationOptions::default(),
    );
    assert!(
        matches!(result,Err(RuntimeFailure::HostError(e)) if e.downcast_ref::<std::io::Error>().is_some())
    );
    let (ctx, signal) = EvaluationContext::cancellable();
    let host = environment(Arc::new(move |_, _| {
        signal.cancel();
        Ok(HostCallReport {
            value: Value::source_function(),
            issues: vec![],
        })
    }));
    assert!(matches!(
        host.compile("mark()").unwrap().evaluate_with_options(
            None,
            &ctx,
            crate::EvaluationOptions::default()
        ),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
}

// An invalid nested key rejects a host return before report issues are processed. Host data
// cannot return a function value.
#[test]
fn invalid_nested_return_precedes_issues_and_stops_later_callbacks() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    for key in ["a b", "a+b", "é", ""] {
        let later_calls = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&later_calls);
        let env = Environment::new(Vec::<&str>::new())
            .unwrap()
            .with_host_functions(vec![
                HostFunction {
                    name: "fetch".into(),
                    parameters: vec![],
                    result: Shape::any(),
                    invoke: Some(Arc::new(move |_, _| {
                        Ok(HostCallReport {
                            value: Value::new_list(vec![
                                Value::new_context(vec![Entry {
                                    name: key.into(),
                                    value: Value::Null,
                                }])
                                .unwrap(),
                            ])
                            .unwrap(),
                            issues: vec![HostIssue::Error {
                                code: "HOST_TEST".into(),
                                message: "must not publish".into(),
                                cause: String::new(),
                            }],
                        })
                    })),
                },
                HostFunction {
                    name: "later".into(),
                    parameters: vec![],
                    result: Shape::any(),
                    invoke: Some(Arc::new(move |_, _| {
                        count.fetch_add(1, Ordering::Relaxed);
                        Ok(HostCallReport {
                            value: Value::Null,
                            issues: vec![],
                        })
                    })),
                },
            ])
            .unwrap();
        assert!(
            matches!(
                env.compile("[fetch(),later()]")
                    .unwrap()
                    .evaluate_with_options(
                        None,
                        &EvaluationContext::new(),
                        crate::EvaluationOptions::default()
                    ),
                Err(RuntimeFailure::HostInvalidValue(BindingError::InvalidValue))
            ),
            "{key:?}"
        );
        assert_eq!(later_calls.load(Ordering::Relaxed), 0);
    }
}

fn evaluate_host_return(
    value: Value,
    source: &str,
    limits: EvaluationOptions,
) -> Result<EvaluationOutcome, RuntimeFailure> {
    evaluate_host_report(value, Vec::new(), source, limits)
}

fn evaluate_host_report(
    value: Value,
    issues: Vec<HostIssue>,
    source: &str,
    limits: EvaluationOptions,
) -> Result<EvaluationOutcome, RuntimeFailure> {
    let env = Environment::new(Vec::<&str>::new())
        .unwrap()
        .with_host_functions(vec![HostFunction::new("fetch", &[], move |_, _| {
            Ok(HostCallReport {
                value: value.clone(),
                issues: issues.clone(),
            })
        })])
        .unwrap();
    env.compile(source)
        .unwrap()
        .evaluate_with_options(None, &EvaluationContext::new(), limits)
}

#[test]
fn host_return_preserves_value_independent_of_prior_values() {
    let strings = |bytes| {
        let text = Value::new_string(&vec![b'a'; bytes]).unwrap();
        Value::new_list(vec![text.clone(), text]).unwrap()
    };
    for (source, expected) in [("count(fetch())", 2), ("count([true]) + count(fetch())", 3)] {
        let Ok(EvaluationOutcome::Value(result)) =
            evaluate_host_return(strings(250), source, Default::default())
        else {
            panic!("exact 500-byte host value must fit: {source}")
        };
        assert_eq!(
            result.as_number().unwrap().to_decimal_text(128).unwrap(),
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
        let Ok(EvaluationOutcome::Value(result)) =
            evaluate_host_return(nested(6), source, Default::default())
        else {
            panic!("exact eight-item host value must fit: {source}")
        };
        assert_eq!(
            result.as_number().unwrap().to_decimal_text(128).unwrap(),
            expected.to_string()
        );
    }
}

// Invalid nested host values are rejected.
#[test]
fn host_return_refuses_invalid_nested_values() {
    let bad_key = Value::new_context(vec![Entry {
        name: "a b".into(),
        value: Value::Null,
    }])
    .unwrap();
    for source in ["count(fetch())", "count([1,2,3]) + count(fetch())"] {
        for invalid in [Value::source_function(), bad_key.clone()] {
            for rows in [
                vec![invalid.clone(), Value::Null],
                vec![Value::Null, invalid.clone()],
            ] {
                assert!(
                    matches!(
                        evaluate_host_return(
                            Value::new_list(rows).unwrap(),
                            source,
                            Default::default()
                        ),
                        Err(RuntimeFailure::HostInvalidValue(BindingError::InvalidValue))
                    ),
                    "{source}"
                );
            }
        }
    }
}

// The returned value must fit the limits before report issues are processed.
#[test]
fn valid_host_value_preserves_reported_error() {
    let source = "count([true]) + count(fetch())";
    let text = Value::new_string(&[b'a'; 250]).unwrap();
    let fits = Value::new_list(vec![text.clone(), text]).unwrap();
    let Ok(EvaluationOutcome::NullWithError(reported)) = evaluate_host_report(
        fits,
        vec![HostIssue::Error {
            code: "HOST_TEST".into(),
            message: "visible after shape admission".into(),
            cause: String::new(),
        }],
        source,
        Default::default(),
    ) else {
        panic!("the report for a fitting value must become visible")
    };
    assert_eq!(reported.code, "HOST_TEST");
    assert_eq!(reported.operation.as_ref(), "fetch");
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
            parameters: vec![("arg".into(), Shape::any())],
            result: Shape::any(),
            invoke: Some(Arc::new(move |_, args| {
                count.fetch_add(1, Ordering::Relaxed);
                Ok(HostCallReport {
                    value: args[0].clone(),
                    issues: Vec::new(),
                })
            })),
        }])
        .unwrap();

    let tiny = format!("0.{}1", "0".repeat(37));
    let bad = environment
        .compile(&format!("count(mark([{{n: 1+{tiny}}}]))"))
        .unwrap()
        .evaluate_value()
        .unwrap_err();
    assert_eq!(bad.code, "NUMBER_OVERFLOW");
    assert_eq!(calls.load(Ordering::Relaxed), 0);

    let good = environment
        .compile(&format!("count(mark([{{n: (1+{tiny})-{tiny}}}]))"))
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(good.to_json().unwrap(), b"1");
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

// Public numeric limits apply to all nested prepared and returned host values.
#[test]
fn public_numeric_host_ingress_rejects_nested_overprecision() {
    let coefficient = 10_u128.pow(38) + 1;
    let words = [coefficient as u64, (coefficient >> 64) as u64];
    let raw = Number::from_fixed(
        feelite_decnum::Uint256([words[0], words[1], 0, 0]),
        -38,
        false,
    );
    let nested = Value::new_list(vec![Value::Number(raw)]).unwrap();
    let input = Environment::new(["x"]).unwrap();
    assert!(matches!(
        input.prepare_input([("x", nested.clone())]),
        Err(BindingError::InvalidValue)
    ));
    let out = evaluate_host_return(nested, "count(fetch())", EvaluationOptions::default());
    assert!(matches!(
        out,
        Err(RuntimeFailure::HostInvalidValue(BindingError::InvalidValue))
    ));
}
