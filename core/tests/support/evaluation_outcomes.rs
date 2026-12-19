// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationContext, EvaluationOutcome, PreparedInput, Program, Value};

pub fn assert_outcome(
    program: &Program,
    input: Option<&PreparedInput>,
    check: impl FnOnce(&EvaluationOutcome),
) {
    let outcome = program
        .evaluate_with_context(input, &EvaluationContext::new())
        .unwrap();
    check(&outcome);
}

#[allow(
    dead_code,
    reason = "shared helper; some targets only check diagnostic outcomes"
)]
pub fn assert_value(program: &Program, input: Option<&PreparedInput>, check: impl FnOnce(&Value)) {
    assert_outcome(program, input, |outcome| {
        let EvaluationOutcome::Value(value) = outcome else {
            panic!("expected a value, got {outcome:?}");
        };
        check(value);
    });
}
