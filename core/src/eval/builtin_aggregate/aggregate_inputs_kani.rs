// SPDX-License-Identifier: Apache-2.0
use super::{
    Aggregate, BoundAggregate, BuiltinArguments, EvaluationFailure, Number, NumericAggregate, Span,
    Value, inputs, median_pair,
};
use crate::value::Kinds;

#[kani::proof]
#[kani::unwind(9)]
fn median_central_references() {
    let numbers = kani::any::<[i64; 8]>().map(Number::from_i64);
    let order = numbers.each_ref();
    let n: usize = kani::any();
    kani::assume(1 <= n && n <= order.len());
    let side = (n - 1) / 2;
    let right = n - 1 - side;
    let (high, low) = median_pair(&order[..n]);
    assert!(std::ptr::eq(high, order[right]));
    if right == side {
        assert!(low.is_none());
    } else {
        assert!(std::ptr::eq(low.unwrap(), order[side]));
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
        Some("INVALID_ARITY")
    } else if list_required {
        Some("SUBSET_UNSUPPORTED")
    } else if a > 1 || (n == 2 && b > 1) {
        Some("TYPE_MISMATCH")
    } else if a == 0 || (n == 2 && b == 0) {
        Some("INVALID_ARGUMENT")
    } else {
        None
    };
    match (
        inputs(Aggregate::Numeric(NumericAggregate::Sum), span, args, "sum"),
        want,
    ) {
        (Ok(BoundAggregate::Numeric(NumericAggregate::Sum, selected)), None) => {
            assert!(std::ptr::eq(selected, values));
        }
        (Err(failure), Some(code)) => {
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
