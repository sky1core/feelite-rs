// SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::eval::EvaluationLimits;
use feelite_decnum::Uint256;

fn decimal(magnitude: u64, exponent: i64, negative: bool) -> FixedExactDecimal {
    FixedExactDecimal {
        coefficient: Uint256([magnitude, 0, 0, 0]),
        exponent,
        negative,
    }
}

fn aggregate_boundary<'state, 'input, 'expr>(
    state: &'state mut Evaluation<'input, 'expr>,
) -> AggregateBoundary<'state, 'input, 'expr> {
    AggregateBoundary {
        state,
        span: Span {
            start: 0,
            end: 0,
            line: 1,
            column: 1,
        },
        name: "mean",
    }
}

#[test]
fn signed_sum_matches_an_independent_decimal_grid() {
    let context = EvaluationContext::default();
    let mut state = Evaluation::with_context(
        None,
        DecimalScale::DEFAULT,
        EvaluationLimits::DEFAULT,
        &context,
    );
    let mut boundary = aggregate_boundary(&mut state);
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
                    assert!(
                        boundary
                            .merge(&mut actual, borrow_fixed_wide(&left), &mut scratch)
                            .is_ok()
                    );
                    assert!(
                        boundary
                            .merge(&mut actual, borrow_fixed_wide(&right), &mut scratch)
                            .is_ok()
                    );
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
    let context = EvaluationContext::default();
    let mut state = Evaluation::with_context(
        None,
        DecimalScale::DEFAULT,
        EvaluationLimits::DEFAULT,
        &context,
    );
    let mut boundary = aggregate_boundary(&mut state);
    let mut scratch = Vec::new();
    let mut aligned = Wide::default();
    assert!(
        boundary
            .merge(&mut aligned, borrow_fixed_wide(&residual), &mut scratch)
            .is_ok()
    );
    assert!(boundary.merge(&mut aligned, one, &mut scratch).is_ok());
    assert_eq!(aligned.exponent(), -1026);
    assert!(!aligned.read().signed_words().negative);
    assert!(
        boundary
            .merge(&mut aligned, minus_one, &mut scratch)
            .is_ok()
    );
    let difference = aligned;
    assert_eq!(difference.coefficient_words(), &[1]);
    assert_eq!(difference.exponent(), -1026);
    assert!(difference.read().signed_words().negative);
    assert_eq!(one.coefficient_words(), &[1]);
    assert_eq!(borrow_fixed_wide(&residual).coefficient_words(), &[1]);
}
