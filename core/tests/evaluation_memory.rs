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
fn an_evaluator_reuses_the_memory_of_the_last_evaluation() {
    let environment = Environment::new(["x", "y"]).unwrap();
    let program = environment
        .compile("if x > 10 then x * 2 + y else y")
        .unwrap();
    let mut input = environment
        .prepare_input([("x", Value::from(1_i64)), ("y", Value::from(2_i64))])
        .unwrap();
    let context = EvaluationContext::new();
    let mut evaluator = Evaluator::new();
    let mut evaluate = |x: i64| {
        input.set("x", Value::from(x)).unwrap();
        evaluator.evaluate(&program, Some(&input), &context)
    };
    evaluate(1).unwrap();
    let before = ALLOCATIONS.get();
    let outcome = evaluate(20);
    assert_eq!(ALLOCATIONS.get() - before, 0);
    assert!(
        matches!(outcome, Ok(EvaluationOutcome::Value(value)) if value.to_json().unwrap() == b"42")
    );
}
