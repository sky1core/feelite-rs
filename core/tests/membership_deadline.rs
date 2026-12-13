// SPDX-License-Identifier: Apache-2.0

use feelite::{
    Environment, EvaluationContext, EvaluationOptions, EvaluationStop, RuntimeFailure, Value,
};
use std::time::Instant;

// The evaluator checks the deadline before membership work.
#[test]
fn membership_checks_an_expired_deadline_before_starting() {
    let env = Environment::new(["x"]).unwrap();
    let x = Value::new_list(vec![Value::Boolean(true); 10_000]).unwrap();
    let input = env.prepare_input([("x", x)]).unwrap();
    for (source, expected) in [("false in x", false), ("true in x", true)] {
        let p = env.compile(source).unwrap();
        assert!(matches!(
            p.evaluate_prepared(&input).unwrap(),
            feelite::EvaluationOutcome::Value(Value::Boolean(value)) if value == expected
        ));
        let ctx = EvaluationContext::new().with_deadline(Instant::now());
        assert!(
            matches!(
                p.evaluate_with_options(Some(&input), &ctx, EvaluationOptions::default()),
                Err(RuntimeFailure::Stopped(EvaluationStop::DeadlineExceeded))
            ),
            "{source}: caller deadline must remain a stop"
        );
    }
}

// Membership requires a homogeneous scalar list. A match cannot hide a later domain mismatch.
#[test]
fn first_match_does_not_hide_a_later_heterogeneous_member() {
    let env = Environment::new(["x"]).unwrap();
    let x = Value::new_list(vec![Value::Boolean(true), Value::new_number("1").unwrap()]).unwrap();
    let input = env.prepare_input([("x", x)]).unwrap();
    let p = env.compile("true in x").unwrap();
    assert!(matches!(
        p.evaluate_prepared(&input).unwrap(),
        feelite::EvaluationOutcome::Invalid { error, .. }
          if error.code == "SUBSET_UNSUPPORTED"
    ));
}
