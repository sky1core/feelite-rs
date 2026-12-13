// SPDX-License-Identifier: Apache-2.0
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{EvaluationOutcome, Value};
use rounded_slash::compile_rounded as compile;

// The stored coefficient fits for 2^200 and exceeds 256 bits for 2^400,
// regardless of sign or later cancellation.
#[test]
fn signed_product_reports_unrepresentable_coefficient_before_its_consumer() {
    let env = rounded_slash::rounded_environment(["x"]);
    for host in [
        "2.00**100",
        "(-2.00)**101",
        "1267650600228229401496703205376",
    ] {
        let value = compile(host).unwrap().evaluate_value().unwrap();
        let input = env.prepare_input([("x", value)]).unwrap();
        let pair = env.compile("product([x,-x])/x = -x").unwrap();
        assert!(
            matches!(
                pair.evaluate_prepared_value(&input),
                Ok(Value::Boolean(true))
            ),
            "the two-operand mathematical coefficient fits: {host}"
        );
        let t = "0.00000000000000000000000000000000000001";
        for call in ["product([x,-x,x,-x])", "product([x,x,x,x])"] {
            let src = format!("{call}*({t}*{t}*{t})");
            let subject = env.compile(&src).unwrap();
            let outcome = subject.evaluate_prepared(&input).unwrap();
            let EvaluationOutcome::NullWithError(d) = outcome else {
                panic!("{host}: {src}: expected coefficient overflow, got {outcome:?}");
            };
            assert_eq!(d.code, "NUMBER_OVERFLOW");
            assert_eq!(d.operation.as_ref(), "product");
            assert_eq!((d.span.start, d.span.end), (0, call.len()));
        }
    }
}
