// SPDX-License-Identifier: Apache-2.0
use super::{EvaluationResult, Span, Value};
use crate::{Entry, comparison::convert_singleton_pair};

use std::{convert::Infallible, iter::Zip, slice::Iter, vec::IntoIter};

#[derive(Clone, Copy)]
struct DomainMismatch;

fn expression_operands<'a>(
    a: &'a Value,
    b: &'a Value,
) -> Result<(&'a Value, &'a Value), DomainMismatch> {
    let (a, b, valid) = convert_singleton_pair(a, b, |a, b| {
        matches!(a, Value::Null)
            || matches!(b, Value::Null)
            || std::mem::discriminant(a) == std::mem::discriminant(b)
    });
    if valid {
        Ok((a, b))
    } else {
        Err(DomainMismatch)
    }
}

enum Pending<'a> {
    List(Zip<Iter<'a, Value>, Iter<'a, Value>>),
    Matched(IntoIter<(&'a Value, &'a Value)>),
}

fn match_context_keys<'a>(
    left: &'a [Entry],
    right: &'a [Entry],
) -> Option<Vec<(&'a Value, &'a Value)>> {
    let count = left.len();
    let mut left_order: Vec<_> = (0..count).collect();
    left_order.sort_unstable_by(|&a, &b| left[a].name.cmp(&left[b].name));
    let mut right_sorted: Vec<_> = right.iter().collect();
    right_sorted.sort_unstable_by(|a, b| a.name.cmp(&b.name));

    let mut matches: Vec<_> = left
        .iter()
        .map(|entry| (&entry.value, &entry.value))
        .collect();
    for (&ordinal, rhs) in left_order.iter().zip(right_sorted) {
        if left[ordinal].name != rhs.name {
            return None;
        }
        matches[ordinal].1 = &rhs.value;
    }
    Some(matches)
}

pub(super) fn scalar_identical(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Boolean(a), Value::Boolean(b)) => a == b,
        (Value::Number(a), Value::Number(b)) => a.compare(b) == 0,
        (Value::String(a), Value::String(b)) => a == b,
        _ => false,
    }
}

pub(super) fn checked_operands<'a>(
    span: Span,
    operation: &str,
    (a, b): (&'a Value, &'a Value),
) -> EvaluationResult<(&'a Value, &'a Value)> {
    expression_operands(a, b).map_err(|_| equality_type_error(span, operation))
}

pub(super) fn compare_expression(
    span: Span,
    operation: &str,
    (a, b): (&Value, &Value),
) -> EvaluationResult<bool> {
    compare(a, b, &mut Vec::new(), expression_operands)
        .map_err(|_| equality_type_error(span, operation))
}

fn equality_type_error(span: Span, operation: &str) -> super::EvaluationFailure {
    super::type_error(
        span,
        operation,
        "these operand types do not share an equality domain",
    )
}

fn compare<'a, E>(
    a: &'a Value,
    b: &'a Value,
    pending: &mut Vec<Pending<'a>>,
    operands: impl Fn(&'a Value, &'a Value) -> Result<(&'a Value, &'a Value), E>,
) -> Result<bool, E> {
    let mut pair = (a, b);
    pending.clear();
    loop {
        let child = match pair {
            (Value::List(a), Value::List(b)) if a.as_slice().len() == b.as_slice().len() => {
                first_child(
                    pending,
                    a.as_slice().iter().zip(b.as_slice()),
                    Pending::List,
                )
            }
            (Value::Context(a), Value::Context(b)) if a.as_slice().len() == b.as_slice().len() => {
                if a.as_slice().is_empty() {
                    None
                } else {
                    let Some(matches) = match_context_keys(a.as_slice(), b.as_slice()) else {
                        return Ok(false);
                    };
                    first_child(pending, matches.into_iter(), Pending::Matched)
                }
            }
            (a, b) if scalar_identical(a, b) => None,
            _ => return Ok(false),
        };
        let (a, b) = match child {
            Some(child) => child,
            None => loop {
                let Some(frame) = pending.last_mut() else {
                    return Ok(true);
                };
                let (next, remaining) = match frame {
                    Pending::List(rows) => (rows.next(), rows.len()),
                    Pending::Matched(rows) => (rows.next(), rows.len()),
                };
                if remaining == 0 {
                    pending.pop();
                }
                if let Some(next) = next {
                    break next;
                }
            },
        };
        pair = operands(a, b)?;
    }
}

fn first_child<'a, I: ExactSizeIterator<Item = (&'a Value, &'a Value)>>(
    pending: &mut Vec<Pending<'a>>,
    mut rows: I,
    resume: impl FnOnce(I) -> Pending<'a>,
) -> Option<(&'a Value, &'a Value)> {
    let first = rows.next();
    if rows.len() != 0 {
        pending.push(resume(rows));
    }
    first
}

pub(super) fn contains(items: &[Value], needle: &Value) -> bool {
    matching_indices(items, needle).next().is_some()
}

pub(super) fn identical(a: &Value, b: &Value) -> bool {
    contains(std::slice::from_ref(a), b)
}

pub(super) fn matching_indices<'a>(
    items: &'a [Value],
    needle: &'a Value,
) -> impl Iterator<Item = usize> {
    let mut pending = Vec::new();
    items
        .iter()
        .enumerate()
        .filter_map(move |(index, candidate)| {
            compare(candidate, needle, &mut pending, |a, b| {
                Ok::<_, Infallible>((a, b))
            })
            .unwrap_or_else(|never| match never {})
            .then_some(index)
        })
}

#[cfg(kani)]
mod number_equality_kani {
    use super::{Pending, compare_expression};
    use crate::eval::number_comparison_kani::{arbitrary_order, parts, signed_zero_with_exponent};
    use crate::{Entry, Number, Span, Value};

    // Symbolic execution walks the list and context arms, which two numbers
    // never reach. These stubs panic, so a reachable call fails the harness
    // instead of being assumed away.
    fn context_keys_unreachable<'a>(
        _: &'a [Entry],
        _: &'a [Entry],
    ) -> Option<Vec<(&'a Value, &'a Value)>> {
        panic!("numbers reached context-key matching")
    }

    fn first_child_unreachable<'a, I: ExactSizeIterator<Item = (&'a Value, &'a Value)>>(
        _: &mut Vec<Pending<'a>>,
        _: I,
        _: impl FnOnce(I) -> Pending<'a>,
    ) -> Option<(&'a Value, &'a Value)> {
        panic!("numbers reached list or context traversal")
    }

    // The `Value`s are forgotten, as in `number_comparison_kani`.
    #[kani::proof]
    #[kani::unwind(3)]
    #[kani::stub(
        feelite_decnum::fixed_compare::fixed_parts_order,
        crate::eval::number_comparison_kani::arbitrary_order
    )]
    #[kani::stub(super::match_context_keys, context_keys_unreachable)]
    #[kani::stub(super::first_child, first_child_unreachable)]
    fn numeric_equality_follows_the_order() {
        let x = Number::arbitrary();
        let y = Number::arbitrary();
        let order = arbitrary_order(parts(&x), parts(&y));
        let signed_zero = signed_zero_with_exponent(&x);
        let span = Span {
            start: 0,
            end: 0,
            line: 1,
            column: 1,
        };
        let (a, b) = (Value::Number(x), Value::Number(y));
        let equal = compare_expression(span, "=", (&a, &b));
        assert!(matches!(equal, Ok(result) if result == (order == 0)));
        core::mem::forget((a, b, equal));
        kani::cover!(order == 0);
        kani::cover!(order != 0);
        kani::cover!(signed_zero);
    }
}

#[cfg(test)]
mod tests {
    use super::{contains, identical};
    use crate::eval::tests::FailureDiagnostic as _;
    use crate::{Entry, Span, Value};

    const SPAN: Span = Span {
        start: 0,
        end: 8,
        line: 1,
        column: 1,
    };

    fn expression_equal(span: Span, a: &Value, b: &Value) -> super::EvaluationResult<bool> {
        let pair = super::checked_operands(span, "=", (a, b))?;
        super::compare_expression(span, "=", pair)
    }

    fn list(rows: Vec<Value>) -> Value {
        Value::new_list(rows).unwrap()
    }

    fn list_items(rows: Vec<Value>) -> crate::Collection<Value> {
        let Value::List(items) = list(rows) else {
            panic!("fixture is a list")
        };
        items
    }

    fn context(rows: Vec<(&str, Value)>) -> Value {
        Value::new_context(
            rows.into_iter()
                .map(|(name, value)| Entry {
                    name: name.into(),
                    value,
                })
                .collect(),
        )
        .unwrap()
    }

    fn decimal(source: &str) -> Value {
        crate::compile(source)
            .expect("decimal syntax")
            .evaluate_value()
            .expect("decimal evaluation")
    }

    #[test]
    fn numeric_collection_comparisons_keep_exact_values() {
        let env = crate::Environment::new(["a", "b", "needle"]).unwrap();
        let number = Value::new_number("10000000000000000000000000000000000007").unwrap();
        let values = list(vec![number.clone(); 65]);
        let input = env
            .prepare_input([("a", values.clone()), ("b", values), ("needle", number)])
            .unwrap();
        for (expr, expected) in [
            ("a = b", "true"),
            ("is(a,b)", "true"),
            ("needle in a", "true"),
            ("list contains(a,needle)", "true"),
            ("count(index of(a,needle))", "65"),
            ("count(distinct values(a))", "1"),
            ("count(union(a,b))", "1"),
        ] {
            let program = env.compile(expr).unwrap();
            let outcome = program.evaluate_prepared(&input).unwrap();
            let crate::EvaluationOutcome::Value(value) = outcome else {
                panic!("{expr}: {outcome:?}");
            };
            assert_eq!(value.to_json().unwrap(), expected.as_bytes(), "{expr}");
        }
    }

    #[test]
    fn ordered_string_comparison_preserves_padding_and_exact_equality() {
        let env = crate::Environment::new(["a", "b"]).unwrap();
        for (x, y, expected) in [
            ("abc", "abc", [false, true, false, true, true]),
            ("abc", "abc\0", [false, false, false, false, false]),
            ("abc\0", "abc", [false, false, false, false, false]),
            ("abc", "abc\0x", [true, true, false, false, false]),
        ] {
            let input = env
                .prepare_input([
                    ("a", Value::new_string(x.as_bytes()).unwrap()),
                    ("b", Value::new_string(y.as_bytes()).unwrap()),
                ])
                .unwrap();
            for (expr, expected) in ["a < b", "a <= b", "a > b", "a >= b", "a = b"]
                .into_iter()
                .zip(expected)
            {
                let result = env
                    .compile(expr)
                    .unwrap()
                    .evaluate_prepared_value(&input)
                    .unwrap();
                assert!(
                    matches!(result, Value::Boolean(actual) if actual == expected),
                    "{expr}"
                );
            }
        }
    }

    #[test]
    fn matching_occurrences_and_first_duplicate_remain_ordered() {
        let input = [
            list(vec![Value::from(1)]),
            Value::from(1),
            decimal("1.00"),
            Value::Null,
            Value::Null,
        ];
        let mut matches = Vec::new();
        for (i, value) in input.iter().enumerate() {
            if identical(value, &Value::from(1)) {
                matches.push(i + 1);
            }
        }
        assert_eq!(matches, [2, 3]);
        let mut distinct = Vec::new();
        for value in input {
            if !contains(&distinct, &value) {
                distinct.push(value);
            }
        }
        assert!(matches!(
            &distinct[..],
            [Value::List(_), Value::Number(_), Value::Null]
        ));
    }

    #[test]
    fn compound_depth_and_ordered_context_are_bounded() {
        let mut a = Value::from(1);
        let mut b = decimal("1.00");
        for _ in 0..510 {
            a = list(vec![a]);
            b = list(vec![b]);
        }
        assert!(contains(list_items(vec![a]).as_slice(), &b));

        let names = ["a", "b", "c", "d", "e", "f", "g", "h", "i"];
        let left = context(names.into_iter().map(|name| (name, Value::Null)).collect());
        let right = context(
            names
                .into_iter()
                .rev()
                .map(|name| (name, Value::Null))
                .collect(),
        );
        assert!(contains(list_items(vec![left]).as_slice(), &right));
    }

    #[test]
    fn structural_comparison_handles_ordered_keys_and_stack_growth() {
        let c = context(
            (0..9)
                .map(|i| {
                    (
                        ["a", "b", "c", "d", "e", "f", "g", "h", "i"][i],
                        Value::Null,
                    )
                })
                .collect(),
        );
        assert_eq!(expression_equal(SPAN, &c, &c).ok(), Some(true));
        let mut nested = c;
        for _ in 0..5 {
            nested = list(vec![nested]);
        }
        assert!(identical(&nested, &nested));
    }

    // Compare contexts with equal key sets by their values (DMN 1.6 FEEL 2.6/2.15).
    #[test]
    fn large_context_matching_preserves_key_precedence_and_left_value_order() {
        let keys = ["z", "a", "é", "가", "q", "c", "b", "x", "y"];
        let left = context(
            keys.into_iter()
                .map(|key| {
                    (
                        key,
                        if key == "a" {
                            Value::new_string(b"x").unwrap()
                        } else {
                            Value::from(1)
                        },
                    )
                })
                .collect(),
        );
        let make_right = |first, replace_key| {
            context(
                keys.into_iter()
                    .rev()
                    .map(|key| {
                        let value = if key == "z" {
                            Value::from(first)
                        } else {
                            Value::from(1)
                        };
                        (
                            if replace_key && key == "y" {
                                "missing"
                            } else {
                                key
                            },
                            value,
                        )
                    })
                    .collect(),
            )
        };
        // The first left row is unequal. Lexically sorting value evaluation
        // as well would reach the invalid comparison on "a" too early.
        assert_eq!(
            expression_equal(SPAN, &left, &make_right(2, false)).ok(),
            Some(false)
        );
        assert!(expression_equal(SPAN, &left, &make_right(1, false)).is_err());
        // Different key sets must return false even if an earlier value
        // would be outside expression equality's domain.
        assert_eq!(
            expression_equal(SPAN, &left, &make_right(1, true)).ok(),
            Some(false)
        );
    }

    // Contexts with different key sets are unequal even if a shared key's
    // values have different equality domains (DMN 1.6 FEEL 2.6/2.15).
    #[test]
    fn expression_equality_checks_context_keys_before_value_domains() {
        let left = context(vec![("common", Value::from(1)), ("left", Value::Null)]);
        let right = |key| {
            context(vec![
                ("common", Value::new_string(b"x").unwrap()),
                (key, Value::Null),
            ])
        };
        assert_eq!(
            expression_equal(SPAN, &left, &right("right")).ok(),
            Some(false)
        );
        let diagnostic = expression_equal(SPAN, &left, &right("left"))
            .expect_err("the matched values do not share an equality domain")
            .into_diagnostic();
        assert_eq!(diagnostic.code, "TYPE_MISMATCH");
    }

    #[test]
    fn expression_and_identity_keep_distinct_singleton_rules() {
        let number = Value::from(1);
        let singleton = list(vec![decimal("1.00")]);
        assert_eq!(expression_equal(SPAN, &number, &singleton).ok(), Some(true));
        assert!(!identical(&number, &singleton));
    }

    #[test]
    fn identity_and_collection_contains_match_the_same_context() {
        let names = ["a", "b", "c", "d", "e", "f", "g", "h", "i"];
        let value = context(names.into_iter().map(|name| (name, Value::Null)).collect());
        assert!(identical(&value, &value));
        assert!(contains(list_items(vec![value.clone()]).as_slice(), &value));
    }
}
