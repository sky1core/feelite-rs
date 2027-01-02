// SPDX-License-Identifier: Apache-2.0
use super::*;
use feelite_decnum::Uint256;

fn decimal(magnitude: u64, exponent: i64, negative: bool) -> FixedExactDecimal {
    FixedExactDecimal {
        coefficient: Uint256([magnitude, 0, 0, 0]),
        exponent,
        negative,
    }
}

#[test]
fn signed_sum_matches_an_independent_decimal_grid() {
    let mut scratch = Vec::new();
    for a in -5i64..=5 {
        for b in -5i64..=5 {
            for ae in -2i64..=2 {
                for be in -2i64..=2 {
                    let left = decimal(a.unsigned_abs(), ae, a < 0);
                    let right = decimal(b.unsigned_abs(), be, b < 0);
                    let exponent = match (a == 0, b == 0) {
                        (true, true) => 0,
                        (true, false) => be,
                        (false, true) => ae,
                        (false, false) => ae.min(be),
                    };
                    if a == 0 && b == 0 {
                        continue;
                    }
                    let (left, right) = if b == 0 || (a != 0 && be < ae) {
                        (right, left)
                    } else {
                        (left, right)
                    };
                    let at = |x, e| {
                        if x == 0 {
                            0
                        } else {
                            x * 10i64.pow((e - exponent) as u32)
                        }
                    };
                    let expected = at(a, ae) + at(b, be);
                    let mut actual = Wide::default();
                    merge(&mut actual, borrow_fixed_wide(&left), &mut scratch);
                    merge(&mut actual, borrow_fixed_wide(&right), &mut scratch);
                    if expected == 0 {
                        assert!(actual.coefficient_words().is_empty());
                        assert_eq!(
                            (actual.exponent(), actual.read().signed_words().negative),
                            (0, false)
                        );
                    } else {
                        assert_eq!(actual.coefficient_words(), &[expected.unsigned_abs()]);
                        assert_eq!(
                            (actual.exponent(), actual.read().signed_words().negative),
                            (exponent, expected < 0)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn exact_54_word_alignment_retains_the_residual_before_rounding() {
    let one = decimal(1, 0, false);
    let residual = decimal(1, -1026, true);
    let minus_one = decimal(1, 0, true);
    let one = borrow_fixed_wide(&one);
    let minus_one = borrow_fixed_wide(&minus_one);
    let mut scratch = Vec::new();
    let mut aligned = Wide::default();
    merge(&mut aligned, borrow_fixed_wide(&residual), &mut scratch);
    merge(&mut aligned, one, &mut scratch);
    assert_eq!(aligned.exponent(), -1026);
    assert!(!aligned.read().signed_words().negative);
    merge(&mut aligned, minus_one, &mut scratch);
    let difference = aligned;
    assert_eq!(difference.coefficient_words(), &[1]);
    assert_eq!(difference.exponent(), -1026);
    assert!(difference.read().signed_words().negative);
    assert_eq!(one.coefficient_words(), &[1]);
    assert_eq!(borrow_fixed_wide(&residual).coefficient_words(), &[1]);
}

fn evaluate_numbers(
    operation: NumericAggregate,
    values: &[Number],
    scale: i32,
) -> ([u64; 4], i64, bool) {
    let values: Vec<_> = values.iter().cloned().map(Value::Number).collect();
    let context = EvaluationContext::new();
    let mut state = Evaluation::with_context(
        None,
        DecimalScale::new(scale).unwrap(),
        &context,
        WideSlots::default(),
        crate::EvaluationLimits::default(),
    );
    let Ok(value) = evaluate(
        &mut state,
        BoundAggregate::Numeric(operation, &values),
        Span {
            start: 0,
            end: 0,
            line: 1,
            column: 1,
        },
        "aggregate test",
    ) else {
        panic!("numeric aggregate failed");
    };
    let actual = value.as_number().unwrap().exact_operand();
    (actual.coefficient.0, actual.exponent, actual.negative)
}

fn representation(coefficient: u64, exponent: i64, negative: bool) -> ([u64; 4], i64, bool) {
    ([coefficient, 0, 0, 0], exponent, negative)
}

#[test]
fn sum_preserves_exact_cancellation_across_signed_widths() {
    for shift in [59, 60, 123, 124] {
        let magnitude = 1u128 << shift;
        let a = Number::from_parsed_literal(magnitude, 0, false);
        let b = Number::from_parsed_literal(magnitude, 0, true);
        let c = Number::from_i64(7);
        for values in [
            [a.clone(), b.clone(), c.clone()],
            [c.clone(), a.clone(), b.clone()],
            [b, c, a],
        ] {
            assert_eq!(
                evaluate_numbers(NumericAggregate::Sum, &values, 19),
                representation(7, 0, false)
            );
        }
    }
    let mut slots = WideSlots::default();
    let a = Number::from_fixed(&mut slots, Uint256([9, 0, 0, 0]), 75, false);
    let b = Number::from_fixed(&mut slots, Uint256([9, 0, 0, 0]), 75, true);
    let values = [a.clone(), a, b.clone(), b, Number::from_i64(1)];
    assert_eq!(
        evaluate_numbers(NumericAggregate::Sum, &values, 19),
        representation(1, 0, false)
    );
}

#[test]
fn sum_normalizes_zeros_exponents_and_a_wide_coefficient() {
    let mut slots = WideSlots::default();
    let zero = Number::from_parsed_literal(0, -17, true);
    let wide_one = Number::from_fixed(
        &mut slots,
        Uint256([6_873_995_514_006_732_800, 17_316_620_476_856_118_468, 2, 0]),
        -39,
        false,
    );
    let a = Number::from_parsed_literal(1200, -2, false);
    let b = Number::from_parsed_literal(250, -3, true);
    for (values, expected) in [
        (
            vec![zero.clone(), zero.clone()],
            representation(0, 0, false),
        ),
        (
            vec![b.clone(), zero.clone(), a.clone()],
            representation(1175, -2, false),
        ),
        (
            vec![wide_one, a.clone(), b],
            representation(1275, -2, false),
        ),
        (vec![a], representation(12, 0, false)),
    ] {
        assert_eq!(
            evaluate_numbers(NumericAggregate::Sum, &values, 19),
            expected
        );
    }
}

#[test]
fn aggregate_division_handles_half_even_and_exact_cohorts() {
    for operation in [NumericAggregate::Mean, NumericAggregate::Median] {
        for (a, b, expected) in [(1, 0, 0), (1, 2, 2), (-2, -1, -2), (-1, 0, 0), (4, 2, 3)] {
            let values = [Number::from_i64(a), Number::from_i64(b)];
            let expected: i64 = expected;
            assert_eq!(
                evaluate_numbers(operation, &values, 0),
                representation(expected.abs_diff(0), 0, expected < 0)
            );
        }
        let values = [Number::from_parsed_literal(125, -3, false)];
        let expected = if operation == NumericAggregate::Mean {
            representation(12, -2, false)
        } else {
            representation(125, -3, false)
        };
        assert_eq!(evaluate_numbers(operation, &values, 2), expected);
    }

    let values = [40, 5, 10, 2].map(Number::from_i64);
    assert_eq!(
        evaluate_numbers(NumericAggregate::Median, &values, 19),
        representation(75, -1, false)
    );
    let mut slots = WideSlots::default();
    for exponent in [0, 20, 75] {
        let values = [
            Number::from_fixed(&mut slots, Uint256([2, 0, 0, 0]), exponent, false),
            Number::from_parsed_literal(100, -2, false),
            Number::from_i64(1),
            Number::from_i64(0),
            Number::from_parsed_literal(10, -1, false),
        ];
        assert_eq!(
            evaluate_numbers(NumericAggregate::Median, &values, 19),
            representation(1, 0, false)
        );
    }
}
