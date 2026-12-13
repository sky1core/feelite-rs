// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, EvaluationOutcome, compile};

// The sample deviation of [2^200*100,0] is 2^200*100/sqrt(2). Its scale-19
// normalized coefficient exceeds 256 bits.
#[test]
fn stddev_reports_an_overwide_result_before_its_consumer() {
    let env = Environment::new(["x"]).unwrap();
    let x = compile("2.00**100").unwrap().evaluate_value().unwrap();
    let input = env.prepare_input([("x", x)]).unwrap();
    // Independent integer square-root interval at 10^-19: even the four
    // GENERAL candidate coefficients have normalized widths 266–270 bits.
    let call = "stddev([x*x*floor(100,-1), 0])";
    for (source, start) in [
        (format!("string({call}/10)"), "string(".len()),
        (format!("{call} * 0"), 0),
        (format!("{call} = 1"), 0),
    ] {
        let program = env.compile(&source).unwrap();
        let actual = program.evaluate_prepared(&input).unwrap();
        let EvaluationOutcome::NullWithError(d) = actual else {
            panic!("{source}: expected a diagnostic at stddev, got {actual:?}");
        };
        assert_eq!(d.code, "NUMBER_OVERFLOW");
        assert_eq!(d.operation.as_ref(), "stddev");
        assert_eq!((d.span.start, d.span.end), (start, start + call.len()));
    }
}
