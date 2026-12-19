// SPDX-License-Identifier: Apache-2.0
use super::plain_numeric_assert;

use feelite::{
    EvaluationContext, EvaluationOutcome, EvaluationStop, RuntimeFailure, Value, compile,
};

fn number(result: Result<EvaluationOutcome, RuntimeFailure>) -> Value {
    match result {
        Ok(EvaluationOutcome::Value(value @ Value::Number(_))) => value,
        Err(e) => panic!("{e:?}"),
        _ => panic!("expected number"),
    }
}

// Retain exact intermediates, reject overprecision at publication or an overwide coefficient at the producer, and distinguish cancellation.
#[test]
fn raw_multiply_keeps_exact_cap_and_cancellation() {
    let factor = "0.12345678901234567890123456789012345679";
    let near = format!("(2.00**100)*{factor}");
    let over = format!("{near}*{factor}");
    let feelite::ValueEvaluationError::Diagnostic(e) =
        compile(&near).unwrap().evaluate_value().unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(e.code, "NUMBER_OVERFLOW");
    let compensated = format!("div(({near}),{factor})");
    plain_numeric_assert::check(
        &number(compile(&compensated).unwrap().evaluate()),
        "1267650600228229401496703205376",
        Ok("1267650600228229401496703205376"),
        &compensated,
    );
    let program = compile(&over).unwrap();
    let Ok(EvaluationOutcome::NullWithError(diagnostic)) = program.evaluate() else {
        panic!("expected null with an exact coefficient overflow diagnostic");
    };
    assert_eq!(diagnostic.code, "NUMBER_OVERFLOW");
    assert_eq!(diagnostic.operation.as_ref(), "*");
    assert_eq!(diagnostic.cause.as_ref(), "DMN-1.6/numeric-semantics");
    assert!(
        matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(strict)) if strict == diagnostic)
    );
    let (context, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    assert!(matches!(
        compile(&near)
            .unwrap()
            .evaluate_with_context(None, &context),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
}
