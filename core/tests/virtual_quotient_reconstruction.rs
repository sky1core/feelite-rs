// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use rounded_slash::compile_rounded as compile;

use feelite::{EvaluationOutcome, Value};

fn quotient(denominator: &str) -> String {
    format!("(10**37 * 10**37 * 10) / ({denominator})")
}

#[test]
fn oversized_quotient_cannot_reach_consumers() {
    let q = quotient("3");
    for source in [
        format!("(({q}) + 0) > 0"),
        format!("({q}) + 0"),
        format!("(({q}) * 1) > 0"),
        format!("({q}) / ({q})"),
        format!("({q}) > 0"),
    ] {
        let Err(feelite::ValueEvaluationError::Diagnostic(d)) =
            compile(&source).expect("compile").evaluate_value()
        else {
            panic!("oversized quotient must fail before its consumer: {source}");
        };
        assert_eq!(d.code, "NUMBER_OVERFLOW");
        assert_eq!(d.operation.as_ref(), "/");
        assert_eq!(&source[d.span.start..d.span.end], format!("({q})"));
    }
}

#[test]
fn large_virtual_quotient_can_be_used_by_another_rounded_operation() {
    let q = quotient("2.00 ** 100");
    let source = format!("({q}) / ({q})");
    let got = compile(&source).expect("compile").evaluate();
    let Ok(EvaluationOutcome::Value(Value::Number(n))) = got else {
        panic!("expected an exact quotient: {:?}", got.err());
    };
    assert_eq!(n.to_decimal_text().unwrap(), "1");
}

// Fixed arithmetic within limits preserves its value or semantic publication error.
#[test]
fn large_quotient_preserves_value_and_publication_error_across_evaluation_outcomes() {
    let quotient = quotient("2.00 ** 100");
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
