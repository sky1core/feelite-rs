// SPDX-License-Identifier: Apache-2.0

use feelite::{
    Environment, EvaluationContext, EvaluationOutcome, EvaluationStop, RuntimeFailure, Value,
};
use std::time::{Duration, Instant};

// Cancellation or deadline expiry prevents concatenation from producing a result.
#[test]
fn concatenation_checks_result_shape_and_independent_cancellation() {
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("x+x").unwrap();
    let text = "한😀a".repeat(3_500);
    assert_eq!(text.len(), 28_000);
    let x = Value::new_string(text.as_bytes()).unwrap();
    let input = env.prepare_input([("x", x)]).unwrap();
    let context = EvaluationContext::new();
    let result = program
        .evaluate_with_context(Some(&input), &context)
        .unwrap();
    let EvaluationOutcome::Value(value) = result else {
        panic!("expected concatenated string");
    };
    let (left, right) = value.as_str().unwrap().split_at(text.len());
    assert_eq!([left, right], [&text, &text]);

    let oversized = "한😀a".repeat(4_100);
    let oversized_input = env
        .prepare_input([("x", Value::new_string(oversized.as_bytes()).unwrap())])
        .unwrap();
    let refused = program.evaluate_with_context(Some(&oversized_input), &context);
    assert!(matches!(refused, Err(RuntimeFailure::Diagnostic(d))
        if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "+"));

    let (context, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    assert!(matches!(
        program.evaluate_with_context(Some(&input), &context),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
    let expired = EvaluationContext::new().with_deadline(Instant::now() - Duration::from_secs(1));
    assert!(matches!(
        program.evaluate_with_context(Some(&input), &expired),
        Err(RuntimeFailure::Stopped(EvaluationStop::DeadlineExceeded))
    ));
}
