// SPDX-License-Identifier: Apache-2.0
use feelite::{Environment, EvaluationContext, EvaluationOutcome, Evaluator, Value};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local!(static ALLOCATIONS: Cell<usize> = const { Cell::new(0) });

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.set(ALLOCATIONS.get() + 1);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

#[test]
fn an_evaluator_reuses_wide_slots_after_a_division_error() {
    let environment = Environment::new(["x", "d"]).unwrap();
    let program = environment.compile("(x * x) / d").unwrap();
    let large = "99999999999999999999999999999999999999";
    let x = Value::new_number(large).unwrap();
    let [valid, invalid] = [x.clone(), Value::from(0_i64)].map(|d| {
        environment
            .prepare_input([("x", x.clone()), ("d", d)])
            .unwrap()
    });
    let context = EvaluationContext::new();
    let mut evaluator = Evaluator::new();
    let evaluate = |evaluator: &mut Evaluator| {
        let before = ALLOCATIONS.get();
        let outcome = evaluator.evaluate(&program, Some(&valid), &context);
        let allocations = ALLOCATIONS.get() - before;
        let EvaluationOutcome::Value(value) = outcome.unwrap() else {
            panic!("expected a numeric result");
        };
        assert_eq!(value.to_json(usize::MAX).unwrap(), large.as_bytes());
        allocations
    };

    for _ in 0..8 {
        evaluate(&mut evaluator);
    }
    let warmed_allocations = evaluate(&mut evaluator);
    assert!(matches!(
        evaluator.evaluate(&program, Some(&invalid), &context),
        Ok(EvaluationOutcome::NullWithError(error)) if error.code == "DIVISION_BY_ZERO"
    ));
    assert_eq!(evaluate(&mut evaluator), warmed_allocations);
}
