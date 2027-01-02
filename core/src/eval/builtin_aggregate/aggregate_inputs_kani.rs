// SPDX-License-Identifier: Apache-2.0
use super::{
    Aggregate, BoundAggregate, BuiltinArguments, EvaluationFailure, Number, NumericAggregate, Span,
    Value, inputs, median_pair,
};
use crate::value::Kinds;
use feelite_decnum::fixed_exact::{ExactDecimalRef, MedianPositions};
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering::Relaxed};

static EXPECTED_COUNT: AtomicUsize = AtomicUsize::new(0);
static CHECKED_POSITION: AtomicUsize = AtomicUsize::new(0);
static EXPECTED_VALUE: AtomicI64 = AtomicI64::new(0);
static HIGHER_POSITION: AtomicUsize = AtomicUsize::new(usize::MAX);
static LOWER_POSITION: AtomicUsize = AtomicUsize::new(usize::MAX);

fn median_positions_model<'a>(
    operands: impl Iterator<Item = ExactDecimalRef<'a>> + Clone,
    count: usize,
) -> MedianPositions {
    assert_eq!(count, EXPECTED_COUNT.load(Relaxed));
    let mut operands_for_value = operands.clone();
    assert_eq!(operands.count(), count);
    let operand = operands_for_value
        .nth(CHECKED_POSITION.load(Relaxed))
        .unwrap();
    let raw = EXPECTED_VALUE.load(Relaxed);
    assert_eq!(operand.is_zero(), raw == 0);
    let (words, exponent, negative) = operand.kani_parts();
    assert_eq!(words.len(), usize::from(raw != 0));
    if raw != 0 {
        assert_eq!(words[0], raw.unsigned_abs());
    }
    assert_eq!(exponent, 0);
    assert_eq!(negative, raw < 0);
    let higher = usize::from(kani::any::<u8>());
    kani::assume(higher < count);
    let lower = if count.is_multiple_of(2) {
        let position = usize::from(kani::any::<u8>());
        kani::assume(position < count);
        Some(position)
    } else {
        None
    };
    HIGHER_POSITION.store(higher, Relaxed);
    LOWER_POSITION.store(lower.unwrap_or(usize::MAX), Relaxed);
    MedianPositions { higher, lower }
}

#[kani::proof]
#[kani::unwind(9)]
#[kani::stub(super::median_positions, median_positions_model)]
fn median_central_references() {
    let raw: [i64; 8] = kani::any();
    let [a, b, c, d, e, f, g, h] = raw;
    let values = core::mem::ManuallyDrop::new([
        Value::Number(Number::from_i64(a)),
        Value::Number(Number::from_i64(b)),
        Value::Number(Number::from_i64(c)),
        Value::Number(Number::from_i64(d)),
        Value::Number(Number::from_i64(e)),
        Value::Number(Number::from_i64(f)),
        Value::Number(Number::from_i64(g)),
        Value::Number(Number::from_i64(h)),
    ]);
    let n = usize::from(kani::any::<u8>());
    kani::assume((1..=8).contains(&n));
    let checked = usize::from(kani::any::<u8>());
    kani::assume(checked < n);
    EXPECTED_COUNT.store(n, Relaxed);
    CHECKED_POSITION.store(checked, Relaxed);
    EXPECTED_VALUE.store(raw[checked], Relaxed);

    let (higher, lower) = median_pair(&values[..n]);
    assert!(std::ptr::eq(
        higher,
        values[HIGHER_POSITION.load(Relaxed)].as_number().unwrap()
    ));
    if n.is_multiple_of(2) {
        assert!(std::ptr::eq(
            lower.unwrap(),
            values[LOWER_POSITION.load(Relaxed)].as_number().unwrap()
        ));
    } else {
        assert!(lower.is_none());
    }
    kani::cover!(n == 1);
    kani::cover!(n == 2);
    kani::cover!(n == 7);
    kani::cover!(n == 8);
}

fn assert_text(actual: &str, expected: &str) {
    assert_eq!(actual.len(), expected.len());
    let i: usize = kani::any();
    if i < expected.len() {
        assert_eq!(actual.as_bytes()[i], expected.as_bytes()[i]);
    }
}

fn value(kind: u8) -> Value {
    match kind {
        0 => Value::Null,
        1 => Value::Number(Number::from_i64(kani::any())),
        _ => Value::Boolean(kani::any()),
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn sum_scalar_arguments() {
    enum Expected {
        Bound,
        Null,
        Refusal(&'static str),
    }

    let a: u8 = kani::any();
    let b: u8 = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 2);
    let storage = std::mem::ManuallyDrop::new([value(a), value(b)]);
    let values = &storage[..n];
    let mut kinds = Kinds::EMPTY;
    for item in values {
        kinds = kinds.union(Kinds::of(item.kind()));
    }
    let span = Span {
        start: kani::any(),
        end: kani::any(),
        line: kani::any(),
        column: kani::any(),
    };
    let named = n == 1 && kani::any();
    let args = BuiltinArguments {
        values,
        kinds,
        form: named.then_some(0),
    };
    let list_required = named && a == 1;
    let want = if n == 0 {
        Expected::Refusal("INVALID_ARITY")
    } else if list_required {
        Expected::Refusal("SUBSET_UNSUPPORTED")
    } else if a > 1 || (n == 2 && b > 1) {
        Expected::Refusal("TYPE_MISMATCH")
    } else if a == 0 || (n == 2 && b == 0) {
        Expected::Null
    } else {
        Expected::Bound
    };
    match (
        inputs(Aggregate::Numeric(NumericAggregate::Sum), span, args, "sum"),
        want,
    ) {
        (Ok(Some(BoundAggregate::Numeric(NumericAggregate::Sum, selected))), Expected::Bound) => {
            assert!(std::ptr::eq(selected, values));
        }
        (Ok(None), Expected::Null) => {}
        (Err(failure), Expected::Refusal(code)) => {
            let d = match failure {
                EvaluationFailure::SemanticStop(d) if !list_required => d,
                EvaluationFailure::SubsetStop(d) if list_required => d,
                _ => panic!("unexpected error channel"),
            };
            assert_text(&d.code, code);
            assert_text(&d.operation, "sum");
            assert!(d.span == span);
        }
        _ => panic!("unexpected sum argument result"),
    }
    kani::cover!(n == 0);
    kani::cover!(n == 1 && a == 0 && !named);
    kani::cover!(named && a == 0);
    kani::cover!(named && a == 1);
    kani::cover!(named && a > 1);
    kani::cover!(n == 2 && a == 0 && b > 1);
    kani::cover!(n == 1 && a == 1 && !named);
    kani::cover!(n == 1 && a > 1 && !named);
    kani::cover!(n == 2 && a > 1 && b == 0);
    kani::cover!(n == 2 && a == 1 && b == 0);
    kani::cover!(n == 2 && a == 1 && b == 1);
}
