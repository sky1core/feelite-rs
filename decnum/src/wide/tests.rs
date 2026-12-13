// SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::{Uint256, fixed_exact::FixedExactDecimal};

#[test]
fn padded_coefficient_is_canonical_when_borrowed() {
    let number = FixedExactDecimal::from_parts(Uint256([0, 1, 0, 0]), i64::MAX, true);
    let borrowed = borrow_fixed_wide(&number);
    assert_eq!(borrowed.coefficient_words(), &[0, 1]);
    assert_eq!((number.exponent(), number.negative()), (i64::MAX, true));
    assert_eq!(number.coefficient_bit_len(), 65);
}

#[test]
fn borrowed_wide_parts_preserve_values_and_canonical_zero() {
    for len in 0..=4 {
        let mut input = [0u64; 4];
        for (i, word) in input[..len].iter_mut().enumerate() {
            *word = i as u64 + 1;
        }
        let expected = &input[..len];
        for exponent in [i64::MIN, -1, 0, i64::MAX] {
            for negative in [false, true] {
                let number = FixedExactDecimal::from_parts(Uint256(input), exponent, negative);
                let out = borrow_fixed_wide(&number);
                assert_eq!(out.coefficient_words(), expected);
                assert_eq!(
                    (out.exponent, out.negative),
                    (if len == 0 { 0 } else { exponent }, negative && len != 0)
                );
            }
        }
        let number = FixedExactDecimal::from_parts(Uint256(input), -2, true);
        assert_eq!(number.coefficient_bit_len(), [0, 1, 66, 130, 195][len]);
    }
}

mod expanded_mean {
    use super::mean::{add_aligned_to, finish_mean_coefficient, right_alignment};

    #[test]
    fn full_width_carry_and_borrow_preserve_the_unit_residual() {
        let mut carry = finish_mean_coefficient(vec![u64::MAX; 4], 0, false);
        let unit = finish_mean_coefficient(vec![1], 0, false);
        let minus_high = finish_mean_coefficient(vec![u64::MAX; 4], 0, true);
        add_aligned_to(&mut carry, 0, unit.read().signed_words());
        // (2^256 - 1) + 1 = 2^256. Subtracting the original magnitude
        // requires borrowing through all four zero low words.
        assert_eq!(carry.coefficient_words(), &[0, 0, 0, 0, 1]);
        add_aligned_to(&mut carry, 0, minus_high.read().signed_words());
        let residual = carry;
        assert_eq!(residual.coefficient_words(), &[1]);
        assert_eq!(residual.exponent(), 0);
        assert!(!residual.read().negative);
    }

    #[test]
    fn alignment_planning_spans_the_complete_i64_exponent_domain() {
        let low = finish_mean_coefficient(vec![1], i64::MIN, false);
        let high = finish_mean_coefficient(vec![1], i64::MAX, false);

        let plan = right_alignment(low.read(), high.read());

        assert_eq!(plan.exponent, i64::MIN);
        assert_eq!(plan.right_shift, u64::MAX);
    }
}
