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
        matches!(outcome, Ok(EvaluationOutcome::Value(value)) if value.to_json(usize::MAX).unwrap() == b"42")
    );
}

#[test]
fn a_fresh_evaluation_allocates_one_extra_slot_for_a_wide_intermediate() {
    let environment = Environment::new(["x"]).unwrap();
    let program = environment.compile("(x * x) / x").unwrap();
    let large = "99999999999999999999999999999999999999";
    let [narrow, wide] = ["2", large].map(|x| {
        let input = environment
            .prepare_input([("x", Value::new_number(x).unwrap())])
            .unwrap();
        let before = ALLOCATIONS.get();
        let result = program.evaluate_prepared_value(&input);
        let allocations = ALLOCATIONS.get() - before;
        assert_eq!(result.unwrap().to_json(usize::MAX).unwrap(), x.as_bytes());
        allocations
    });
    assert_eq!(wide, narrow + 1);
}

#[test]
fn a_warmed_evaluator_reuses_wide_slots_across_consumers() {
    let environment = Environment::new(["x"]).unwrap();
    let context = EvaluationContext::new();
    let large = "99999999999999999999999999999999999999";
    let mut evaluator = Evaluator::new();
    let booleans = format!("[{}true]", "true,".repeat(19));
    for (source, narrow_expected, wide_expected) in [
        ("(x * x) / x", "2", large),
        (
            "for i in 1..20 return ((x * x) instance of number)",
            booleans.as_str(),
            booleans.as_str(),
        ),
    ] {
        let program = environment.compile(source).unwrap();
        let inputs = [("2", narrow_expected), (large, wide_expected)].map(|(x, expected)| {
            (
                environment
                    .prepare_input([("x", Value::new_number(x).unwrap())])
                    .unwrap(),
                expected,
            )
        });
        let [(narrow_input, _), (wide_input, _)] = &inputs;
        evaluator
            .evaluate(&program, Some(narrow_input), &context)
            .unwrap();
        for _ in 0..8 {
            evaluator
                .evaluate(&program, Some(wide_input), &context)
                .unwrap();
        }
        let mut evaluate = |(input, expected): &(feelite::PreparedInput, &str)| {
            let before = ALLOCATIONS.get();
            let result = evaluator.evaluate(&program, Some(input), &context);
            let allocations = ALLOCATIONS.get() - before;
            let EvaluationOutcome::Value(value) = result.unwrap() else {
                panic!("{source}: expected a value");
            };
            assert_eq!(
                value.to_json(usize::MAX).unwrap(),
                expected.as_bytes(),
                "{source}"
            );
            allocations
        };
        for _ in 0..3 {
            assert_eq!(evaluate(&inputs[1]), evaluate(&inputs[0]), "{source}");
        }
    }
}

#[test]
fn a_live_wide_value_survives_slot_rotation() {
    let environment = Environment::new(["x"]).unwrap();
    let program = environment
        .compile("{ p: x * x, d: for i in 1..20 return (x * x + i) - p }.d")
        .unwrap();
    let large = "99999999999999999999999999999999999999";
    let input = environment
        .prepare_input([("x", Value::new_number(large).unwrap())])
        .unwrap();
    let expected = (1..=20)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let expected = format!("[{expected}]");
    let context = EvaluationContext::new();
    let mut evaluator = Evaluator::new();
    for _ in 0..2 {
        let EvaluationOutcome::Value(value) = evaluator
            .evaluate(&program, Some(&input), &context)
            .unwrap()
        else {
            panic!("expected a list of numeric results");
        };
        assert_eq!(value.to_json(usize::MAX).unwrap(), expected.as_bytes());
    }
}

#[test]
fn a_warmed_evaluator_reuses_free_wide_slots_while_a_wide_value_is_live() {
    let environment = Environment::new(["x"]).unwrap();
    let program = environment
        .compile("{p: x*x, seen: for i in 1..16 return ((x*x) instance of number), q: p / x}.q")
        .unwrap();
    let context = EvaluationContext::new();
    let mut evaluator = Evaluator::new();
    let [narrow, wide] = ["2", "99999999999999999999999999999999999999"].map(|text| {
        let input = environment
            .prepare_input([("x", Value::new_number(text).unwrap())])
            .unwrap();
        (input, text)
    });
    for _ in 0..8 {
        evaluator
            .evaluate(&program, Some(&wide.0), &context)
            .unwrap();
    }
    let mut evaluate = |(input, expected): &(feelite::PreparedInput, &str)| {
        let before = ALLOCATIONS.get();
        let result = evaluator.evaluate(&program, Some(input), &context);
        let allocations = ALLOCATIONS.get() - before;
        let EvaluationOutcome::Value(value) = result.unwrap() else {
            panic!("expected a numeric result");
        };
        assert_eq!(value.to_json(usize::MAX).unwrap(), expected.as_bytes());
        allocations
    };
    let narrow_allocations = evaluate(&narrow);
    for _ in 0..8 {
        let wide_allocations = evaluate(&wide);
        assert!(
            wide_allocations <= narrow_allocations,
            "wide evaluation allocated {wide_allocations} times, narrow allocated {narrow_allocations} times"
        );
    }
}
