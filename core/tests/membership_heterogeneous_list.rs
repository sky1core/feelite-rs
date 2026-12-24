// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, Value};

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
