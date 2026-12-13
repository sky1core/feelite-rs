// SPDX-License-Identifier: Apache-2.0

use core::num::NonZeroU64;

use crate::{
    div_word::div_word_in_place,
    fixed_exact::{FixedExactDecimal, FixedExactError, normalize_words},
    wide::Wide,
};
#[inline]
pub(crate) fn decimal_digit_words(remainder: u64, divisor: u128) -> (u64, u64) {
    let scaled = u128::from(remainder) * 10;
    ((scaled / divisor) as u64, (scaled % divisor) as u64)
}

#[inline]
fn round_up_words(remainder: u64, divisor: NonZeroU64, odd: bool) -> bool {
    let complement = divisor.get() - remainder;
    crate::round::half_even_increment(remainder > complement, remainder == complement, odd)
}

#[inline]
fn finite_remainder_words(remainder: u64, divisor: NonZeroU64) -> bool {
    crate::decimal_factors::reduce_denominator(remainder, divisor).residual == 1
}

const STREAM_LIMIT: usize = 117;

/// Divide the magnitude in place and remove leading zero words.
pub(crate) fn divide_and_trim(words: &mut Vec<u64>, divisor: NonZeroU64) -> u64 {
    let remainder = div_word_in_place(words, divisor.get());
    words.truncate(crate::payload::integer_words(words));
    remainder
}

pub(crate) fn finish(
    mut words: Vec<u64>,
    exponent: i64,
    negative: bool,
) -> Result<FixedExactDecimal, FixedExactError> {
    let mut fixed;
    let mut wide;
    let scratch = if words.len() > 4 {
        wide = vec![0; words.len()];
        wide.as_mut_slice()
    } else {
        fixed = [0; 4];
        &mut fixed
    };
    normalize_words(&mut words, scratch, exponent.into(), negative)
}

#[inline]
pub(crate) fn append_stream_digit(words: &mut Vec<u64>, digit: u64) {
    let carry = crate::radix_carry::multiply_add(words, 10, digit);
    if carry != 0 {
        words.push(carry);
    }
}

/// Divide an expanded aggregate sum by a one-word positive cardinality,
/// preserving every discarded bit until the only mathematical rounding.
/// This calculation has no evaluator or cancellation parameters.
pub fn calculate(
    Wide {
        words: mut quotient,
        exponent,
        negative,
    }: Wide,
    target: i32,
    divisor: NonZeroU64,
) -> Result<FixedExactDecimal, FixedExactError> {
    let target = i64::from(target);
    if quotient.is_empty() {
        return finish(quotient, 0, false);
    }
    let shift = i128::from(exponent) - i128::from(target);
    let appends = if divisor == NonZeroU64::MIN {
        0
    } else {
        shift.clamp(0, STREAM_LIMIT as i128) as usize
    };
    quotient
        .reserve_exact(appends.div_ceil(19) + usize::from(divisor != NonZeroU64::MIN || shift < 0));
    let mut remainder = divide_and_trim(&mut quotient, divisor);

    let (increment, output_exponent) = if shift >= 0 {
        if remainder == 0 {
            return finish(quotient, exponent, negative);
        }
        // A repeating fraction with a word denominator cannot have twenty
        // consecutive zeros or nines. At this limit a result has too many
        // significant digits even after removing zeros created by rounding.
        if shift > STREAM_LIMIT as i128 && !finite_remainder_words(remainder, divisor) {
            return Err(FixedExactError::Unrepresentable);
        }
        for place in 0..shift {
            let (digit, rest) = decimal_digit_words(remainder, u128::from(divisor.get()));
            remainder = rest;
            append_stream_digit(&mut quotient, digit);

            if remainder == 0 {
                // The finite quotient can stop only between target and exponent.
                let at = (i128::from(exponent) - (place + 1)) as i64;
                return finish(quotient, at, negative);
            }
        }
        let odd = quotient.first().is_some_and(|word| word & 1 != 0);
        let up = round_up_words(remainder, divisor, odd);

        (up, target)
    } else {
        let dropped = crate::decimal_discard::discard(&mut quotient, (-shift) as u128);
        quotient.truncate(dropped.used);
        let midpoint = dropped.midpoint(remainder != 0);
        let odd = quotient.first().is_some_and(|word| word & 1 != 0);
        let up = crate::round::half_even_increment(midpoint.is_gt(), midpoint.is_eq(), odd);

        (up, target)
    };

    if increment && crate::radix_carry::add_one(&mut quotient) {
        quotient.push(1);
    }

    finish(quotient, output_exponent, negative)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::div_word::div_word;

    fn calculate(
        words: &[u64],
        exponent: i64,
        target: i32,
        negative: bool,
        divisor: NonZeroU64,
    ) -> Result<FixedExactDecimal, FixedExactError> {
        super::calculate(
            crate::wide::from_owned_wide_words(words.to_vec(), exponent, negative),
            target,
            divisor,
        )
    }

    #[test]
    fn long_repeating_quotient_exceeds_coefficient_width() {
        // Python integer division of (2^256 - 2)/3 gives this whole
        // quotient and remainder 2: the next 117 decimal digits are 6.
        let input = [u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX];
        let divisor = NonZeroU64::new(3).unwrap();
        // 117 nonzero decimal places leave an unrepresentable
        // coefficient even after the only half-even rounding step.
        assert!(matches!(
            calculate(&input, 117, 0, false, divisor),
            Err(FixedExactError::Unrepresentable)
        ));
    }

    #[test]
    fn a_unit_divisor_has_no_positive_quantum_expansion() {
        // At a positive shift, dividing [1] by one leaves zero remainder
        // and the stored coefficient unchanged.
        for exponent in [0, 30, i64::MAX] {
            let output = calculate(&[1], exponent, -19, false, NonZeroU64::MIN).unwrap();
            assert_eq!(
                (output.coefficient.0, output.exponent),
                ([1, 0, 0, 0], exponent)
            );
        }
        // Tiny values still perform scale-down and may round to zero.
        let tiny = calculate(&[1], i64::MIN, -19, false, NonZeroU64::MIN).unwrap();
        assert!(tiny.coefficient.is_zero());
    }

    #[test]
    fn expanded_quotient_packs_the_same_value_at_storage_exponent_boundaries() {
        // These are exact coefficient/exponent identities, not results
        // rounded to the public magnitude range.
        for (coefficient, exponent, expected_coefficient, expected_exponent) in [
            (10, i64::MAX, 10, i64::MAX),
            (100, i64::MAX - 1, 10, i64::MAX),
            (1, i64::MIN, 1, i64::MIN),
            (10, i64::MIN, 1, i64::MIN + 1),
        ] {
            let v = finish(vec![coefficient], exponent, true).unwrap();
            assert_eq!(
                (v.coefficient.0, v.exponent, v.negative),
                ([expected_coefficient, 0, 0, 0], expected_exponent, true),
            );
        }
    }

    // Independent base-256 conversion of a decimal fixture. This does not
    // call the product's limb scaling, division, or formatter.
    fn decimal_words(text: &str) -> Vec<u64> {
        let mut bytes = Vec::<u8>::new();
        for digit in text.bytes() {
            let mut carry = u16::from(digit - b'0');
            for byte in &mut bytes {
                let next = u16::from(*byte) * 10 + carry;
                *byte = next as u8;
                carry = next >> 8;
            }
            if carry != 0 {
                bytes.push(carry as u8);
            }
        }
        bytes
            .chunks(8)
            .map(|chunk| {
                let mut word = [0; 8];
                word[..chunk.len()].copy_from_slice(chunk);
                u64::from_le_bytes(word)
            })
            .collect()
    }

    // At exponent MAX, 10^78 coefficient cannot fit four words without
    // exponent increment. MAX−1 alternative is storable.
    #[test]
    fn wide_packing_only_removes_padding_within_the_exponent_ceiling() {
        // 10^78 needs five limbs, but it is representable as 10^77 × 10^MAX
        // when it starts at MAX−1. The one allowed decimal digit must be
        // removed; the other 77 padding digits must be retained.
        let too_wide = decimal_words(&format!("1{}", "0".repeat(78)));
        let stored = finish(too_wide.clone(), i64::MAX - 1, false).unwrap();
        let expected = decimal_words(&format!("1{}", "0".repeat(77)));
        assert_eq!(stored.coefficient.0.as_slice(), expected);
        assert_eq!(stored.exponent, i64::MAX);
        assert!(matches!(
            finish(too_wide, i64::MAX, false),
            Err(FixedExactError::Unrepresentable)
        ));
    }

    #[test]
    fn expanded_six_and_fifty_four_word_sums_round_once() {
        for places in [114, 1026] {
            let sum = decimal_words(&format!("1{}1", "0".repeat(places - 1)));
            let value = calculate(
                &sum,
                -(places as i64),
                -19,
                true,
                NonZeroU64::new(3).unwrap(),
            )
            .unwrap();
            assert_eq!(value.coefficient.0, [3_333_333_333_333_333_333, 0, 0, 0]);
            assert_eq!((value.exponent, value.negative), (-19, true));
        }
    }

    #[test]
    fn lowest_word_can_break_an_exact_midpoint_after_fifty_four_word_reduction() {
        for (words, expected) in [
            (decimal_words(&format!("4{}", "9".repeat(1025))), 0),
            (decimal_words(&format!("5{}", "0".repeat(1025))), 0),
            (decimal_words(&format!("5{}1", "0".repeat(1024))), 1),
        ] {
            for negative in [false, true] {
                let value =
                    calculate(&words, -1026, 0, negative, NonZeroU64::new(1).unwrap()).unwrap();
                assert_eq!(value.coefficient.0, [expected, 0, 0, 0]);
                assert_eq!(
                    (value.exponent, value.negative),
                    (0, negative && expected != 0)
                );
            }
        }
    }

    #[test]
    fn exact_expanded_quotient_uses_decimal_exponent_instead_of_extra_storage() {
        let words = decimal_words(&format!("1{}", "0".repeat(1026)));
        let value = calculate(&words, 0, -19, false, NonZeroU64::new(2).unwrap()).unwrap();
        assert!((1..=1025).contains(&value.exponent));
        let expected = decimal_words(&format!(
            "5{}",
            "0".repeat((1025 - value.exponent) as usize)
        ));
        let mut coefficient = [0; 4];
        coefficient[..expected.len()].copy_from_slice(&expected);
        assert_eq!(value.coefficient.0, coefficient);
        // 10^MAX / 3 has 19 fractional 3s
        // followed by another 3, so the rounded coefficient ends in 3
        // and has far more than 78 digits. No exact padding is removable.
        assert!(
            calculate(&[1], i64::MAX, -19, false, NonZeroU64::new(3).unwrap())
                .is_err_and(|error| error == FixedExactError::Unrepresentable)
        );
    }

    // 2^256 scaled by 10^18 cannot remove a factor ten from the normalized
    // 2^256 coefficient.
    #[test]
    fn partial_decimal_tail_is_removed_only_to_fit_stored_words() {
        // Exact decimal forms of 2^255 and 2^256, each scaled by 10^18.
        let fits = decimal_words(
            "57896044618658097711785492504343953926634992332820282019728792003956564819968000000000000000000",
        );
        let too_wide = decimal_words(
            "115792089237316195423570985008687907853269984665640564039457584007913129639936000000000000000000",
        );
        assert_eq!((fits.len(), too_wide.len()), (5, 5));
        let result = calculate(&fits, 0, 0, true, NonZeroU64::MIN).unwrap();
        assert_eq!(result.coefficient.0, [0, 0, 0, 1u64 << 63]);
        assert_eq!((result.exponent, result.negative), (18, true));
        assert!(matches!(
            calculate(&too_wide, 0, 0, false, NonZeroU64::MIN),
            Err(FixedExactError::Unrepresentable),
        ));
    }

    #[test]
    fn midpoint_selects_even_full_magnitude_before_storage() {
        // An even radix does not change the integer parity of the low word.
        for (floor_low, expected_low) in [(0u128, 0), (1, 2)] {
            let source = ((1u128 << 64) + floor_low) * 10 + 5;
            let words = [source as u64, (source >> 64) as u64];
            let value = calculate(&words, -1, 0, false, NonZeroU64::MIN).unwrap();
            assert_eq!(value.coefficient.0, [expected_low, 1, 0, 0]);
            assert_eq!((value.exponent, value.negative), (0, false));
        }
        // Round the exact mean half-even.
        // Dividing 25.1 by 2 leaves a remainder after extracting 125 tenths:
        // the discarded 5 is above the tie because that remainder is nonzero.
        for (numerator, expected) in [(249, 12), (250, 12), (251, 13)] {
            let value = calculate(&[numerator], -1, 0, false, NonZeroU64::new(2).unwrap()).unwrap();
            assert_eq!(value.coefficient.0, [expected, 0, 0, 0]);
            assert_eq!((value.exponent, value.negative), (0, false));
        }
        for (numerator, expected) in [(1, 12), (3, 38)] {
            let value = calculate(&[numerator], 0, -2, false, NonZeroU64::new(8).unwrap()).unwrap();
            assert_eq!(value.coefficient.0, [expected, 0, 0, 0]);
            assert_eq!((value.exponent, value.negative), (-2, false));
        }
    }

    #[test]
    fn division_matches_independent_u128_quotient_and_full_word_carry() {
        let dividend = u128::MAX - 19;
        for d in [1, 2, 3, 19, 10u64.pow(19), u64::MAX] {
            let divisor = NonZeroU64::new(d).unwrap();
            let input = [dividend as u64, (dividend >> 64) as u64];
            let mut output = [0; 2];
            let remainder = div_word(&input, divisor.get(), &mut output);
            let mut in_place = input;
            let retained = div_word_in_place(&mut in_place, divisor.get());
            assert_eq!((in_place, retained), (output, remainder));
            assert_eq!(
                u128::from(output[0]) | (u128::from(output[1]) << 64),
                dividend / u128::from(d),
            );
            assert_eq!(u128::from(remainder), dividend % u128::from(d));
        }
    }

    #[test]
    fn factor_reduction_and_midpoint_rounding_are_mathematical() {
        for (r, d, finite) in [(0, 3, true), (6, 15, true), (1, 3, false), (1, 125, true)] {
            assert_eq!(
                finite_remainder_words(r, NonZeroU64::new(d).unwrap()),
                finite
            );
        }
        let ten = NonZeroU64::new(10).unwrap();
        assert!(!round_up_words(4, ten, true));
        assert!(!round_up_words(5, ten, false));
        assert!(round_up_words(5, ten, true));
        assert!(round_up_words(6, ten, false));
    }
}
