// SPDX-License-Identifier: Apache-2.0
use super::plain_numeric_assert;

use feelite::{
    EvaluationContext, EvaluationOptions, EvaluationOutcome, EvaluationStop, RuntimeFailure, Value,
    compile,
};

fn number(result: Result<EvaluationOutcome, RuntimeFailure>) -> Value {
    match result {
        Ok(EvaluationOutcome::Value(value @ Value::Number(_))) => value,
        Err(e) => panic!("{e:?}"),
        _ => panic!("expected number"),
    }
}

// Exact intermediates survive until the normalized coefficient exceeds 256 bits; cancellation is separate.
#[test]
fn raw_add_sub_keeps_exact_cap_and_cancellation() {
    let x = format!("0.{}1", "0".repeat(37));
    let near = format!("(2.00**100)+({x}*0.01)");
    let over = format!("(2.00**100)+({x}*{x}*0.01)");
    let e = compile(&near).unwrap().evaluate_value().unwrap_err();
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
    assert!(matches!(program.evaluate_value(), Err(strict) if strict == diagnostic));
    let (context, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    assert!(matches!(
        compile(&near)
            .unwrap()
            .evaluate_with_options(None, &context, EvaluationOptions::default()),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
}

// 2^255 fits and doubling it produces the unrepresentable normalized coefficient 2^256.
#[test]
fn exact_arithmetic_enforces_the_256_bit_intermediate_limit() {
    // 2^255 fits four u64 words; doubling it does not. These expectations are
    // integer identities and the 256-bit storage bound.
    let half = "(2**126 * 2**126 * 8)";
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
