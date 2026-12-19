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

#[test]
fn raw_add_sub_keeps_exact_cap_and_cancellation() {
    let x = format!("0.{}1", "0".repeat(37));
    let near = format!("(2.00**100)+({x}*0.01)");
    let over = format!("(2.00**100)+({x}*{x})");
    let feelite::ValueEvaluationError::Diagnostic(e) =
        compile(&near).unwrap().evaluate_value().unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(e.code, "NUMBER_OVERFLOW");
    let compensated = format!("(({near}) - (2.00**100))*100");
    plain_numeric_assert::check(
        &number(compile(&compensated).unwrap().evaluate()),
        &x,
        Ok(&x),
        &compensated,
    );
    let program = compile(&over).unwrap();
    let Ok(EvaluationOutcome::NullWithError(diagnostic)) = program.evaluate() else {
        panic!("expected null with an exact coefficient overflow diagnostic");
    };
    assert_eq!(diagnostic.code, "NUMBER_OVERFLOW");
    assert_eq!(diagnostic.operation.as_ref(), "+");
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

#[test]
fn exact_arithmetic_enforces_the_76_digit_intermediate_limit() {
    let half = "(5 * 10**37 * 10**37 * 10)";
    for source in [
        format!("{half} + (1 - {half})"),
        format!("{half} - ({half} - 1)"),
    ] {
        plain_numeric_assert::check(
            &number(compile(&source).unwrap().evaluate()),
            "1",
            Ok("1"),
            &source,
        );
    }
    for (source, operation) in [
        (format!("({half}+{half})*0.01"), "+"),
        (format!("(-{half}-{half})*0.01"), "-"),
    ] {
        let Ok(EvaluationOutcome::NullWithError(diagnostic)) = compile(&source).unwrap().evaluate()
        else {
            panic!("intermediate overflow: {source}");
        };
        assert_eq!(diagnostic.code, "NUMBER_OVERFLOW");
        assert_eq!(diagnostic.operation.as_ref(), operation);
    }
}
