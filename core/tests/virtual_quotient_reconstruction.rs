// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use rounded_slash::compile_rounded as compile;

use feelite::{EvaluationOutcome, Value};

fn quotient(power: u32) -> String {
    let tiny = format!("0.{}1", "0".repeat(37));
    format!("(1 / ({tiny} * {tiny} * {tiny})) / (2.00 ** {power})")
}

// The rounded normalized coefficient exceeds 256 bits before its consumers.
#[test]
fn oversized_quotient_cannot_reach_consumers() {
    let q = quotient(120);
    for source in [
        format!("(({q}) + 0) > 0"),
        format!("({q}) + 0"),
        format!("(({q}) * 1) > 0"),
        format!("({q}) / ({q})"),
        format!("({q}) > 0"),
    ] {
        let Err(d) = compile(&source).expect("compile").evaluate_value() else {
            panic!("oversized quotient must fail before its consumer: {source}");
        };
        assert_eq!(d.code, "NUMBER_OVERFLOW");
        assert_eq!(d.operation.as_ref(), "/");
        assert_eq!(&source[d.span.start..d.span.end], format!("({q})"));
    }
}

#[test]
fn large_virtual_quotient_can_be_used_by_another_rounded_operation() {
    let q = quotient(100);
    let source = format!("({q}) / ({q})");
    let got = compile(&source).expect("compile").evaluate();
    let Ok(EvaluationOutcome::Value(Value::Number(n))) = got else {
        panic!("expected an exact quotient: {:?}", got.err());
    };
    assert_eq!(n.to_decimal_text(128).unwrap(), "1");
}

// Fixed arithmetic within limits preserves its value or semantic publication error.
#[test]
fn large_quotient_preserves_value_and_publication_error_across_evaluation_outcomes() {
    let quotient = quotient(100);
    for (source, comparison) in [(format!("({quotient}) > 0"), true), (quotient, false)] {
        let program = compile(&source).unwrap();
        evaluation_outcomes::assert_outcome(&program, None, |outcome| {
            if comparison {
                assert!(matches!(
                    outcome,
                    EvaluationOutcome::Value(Value::Boolean(true))
                ));
            } else {
                let EvaluationOutcome::NullWithError(error) = outcome else {
                    panic!("expected final observable overflow: {source}: {outcome:?}");
                };
                assert_eq!(error.code, "NUMBER_OVERFLOW");
                assert_eq!(error.operation.as_ref(), "/");
                assert_eq!(error.span.start..error.span.end, 0..source.len());
            }
        });
    }
}
