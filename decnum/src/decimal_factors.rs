// SPDX-License-Identifier: Apache-2.0

#[cfg(verus_keep_ghost)]
use crate::magnitude;
use crate::{
    Uint256,
    decimal_limb::{POWER10_CHUNK_DIGITS, coefficient_u128, small_power10},
    div_word::{div_word, div_word_in_place},
    payload::{integer_words, read_uint256},
};
#[cfg(verus_keep_ghost)]
use vstd::{arithmetic::power::pow, prelude::*};

#[cfg(verus_keep_ghost)]
pub(crate) mod proof_math;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum DecimalFactor {
    Two,
    Five,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn factor_value(factor: DecimalFactor) -> int {
        match factor {
            DecimalFactor::Two => 2,
            DecimalFactor::Five => 5,
        }
    }
}
impl DecimalFactor {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures 0 <= magnitude(out.0), out.1 < factor_value(self),
            magnitude(value) == magnitude(out.0) * factor_value(self) + out.1 as int,
    ))]
    fn divide(self, value: Uint256) -> (Uint256, u64) {
        match self {
            Self::Two => value.div_word(2),
            Self::Five => value.div_word(5),
        }
    }
}

#[inline]
pub fn strip_u64_trailing_zeros(mut coefficient: u64, limit: u64) -> (u64, u32) {
    let mut removed = 0;
    while u64::from(removed) < limit && coefficient != 0 && coefficient.is_multiple_of(10) {
        coefficient /= 10;
        removed += 1;
    }
    (coefficient, removed)
}

fn trailing_zero_chunk(low_word: u64) -> u32 {
    low_word.trailing_zeros().min(POWER10_CHUNK_DIGITS)
}

#[inline]
pub fn strip_u128_trailing_zeros(coefficient: u128, limit: u64) -> (u128, u32) {
    if coefficient <= u128::from(u64::MAX) {
        let (coefficient, removed) = strip_u64_trailing_zeros(coefficient as u64, limit);
        (u128::from(coefficient), removed)
    } else if limit == 0 || !coefficient.is_multiple_of(10) {
        (coefficient, 0)
    } else {
        strip_u128_chunks(coefficient, limit)
    }
}

#[inline(never)]
fn strip_u128_chunks(mut coefficient: u128, limit: u64) -> (u128, u32) {
    let mut removed = 0;
    loop {
        let remaining = limit - u64::from(removed);
        let places = remaining.min(u64::from(trailing_zero_chunk(coefficient as u64))) as u32;
        let divisor = u128::from(small_power10(places));
        let quotient = coefficient / divisor;
        let remainder = (coefficient - quotient * divisor) as u64;
        if remainder != 0 {
            let (remainder, remainder_removed) = strip_word_trailing_zeros(remainder);
            let quotient_scale = u128::from(small_power10(places - remainder_removed));
            return (
                quotient * quotient_scale + u128::from(remainder),
                removed + remainder_removed,
            );
        }
        coefficient = quotient;
        removed += places;
        if coefficient <= u128::from(u64::MAX) {
            let (coefficient, narrow_removed) =
                strip_u64_trailing_zeros(coefficient as u64, limit - u64::from(removed));
            return (u128::from(coefficient), removed + narrow_removed);
        }
        if u64::from(removed) == limit || !coefficient.is_multiple_of(10) {
            return (coefficient, removed);
        }
    }
}

pub(crate) fn strip_word_trailing_zeros(word: u64) -> (u64, u32) {
    debug_assert!(word != 0);
    strip_u64_trailing_zeros(word, u64::MAX)
}

pub(crate) fn strip_decimal_trailing_zeros<'a>(
    mut words: &'a mut [u64],
    mut scratch: &'a mut [u64],
    max_removed: i128,
) -> (&'a [u64], i128) {
    let mut removed = 0;
    while !words.is_empty() && removed < max_removed {
        let places = (max_removed - removed).min(i128::from(trailing_zero_chunk(words[0])));
        if places == 0 {
            break;
        }
        let divisor = small_power10(places as u32);
        let remainder = div_word(words, divisor, scratch);
        if remainder == 0 {
            let used = integer_words(&scratch[..words.len()]);
            core::mem::swap(&mut words, &mut scratch);
            words = &mut words[..used];
            removed += places;
        } else {
            let (_, places) = strip_word_trailing_zeros(remainder);
            if places != 0 {
                let exact_remainder = div_word_in_place(words, small_power10(places));
                debug_assert_eq!(exact_remainder, 0);
                let used = integer_words(words);
                words = &mut words[..used];
                removed += i128::from(places);
            }
            break;
        }
    }
    (words, removed)
}

impl Uint256 {
    pub(crate) fn remove_decimal_padding(self, max_removed: u64) -> (Self, u32) {
        let [low, high, upper, top] = self.0;
        if upper | top == 0 {
            let (coefficient, removed) =
                strip_u128_trailing_zeros(coefficient_u128(low, high), max_removed);
            return (
                Self([coefficient as u64, (coefficient >> 64) as u64, 0, 0]),
                removed,
            );
        }
        let mut words = self.0;
        let used = integer_words(&words);
        let mut scratch = [0; 4];
        let (words, removed) =
            strip_decimal_trailing_zeros(&mut words[..used], &mut scratch, i128::from(max_removed));
        (read_uint256(words), removed as u32)
    }

    pub fn trailing_decimal_zeros(self, limit: u64) -> u32 {
        self.remove_decimal_padding(limit).1
    }
}

macro_rules! scalar_factor_removal {
    ($remove:ident, $scalar:ty) => {
        #[inline]
        pub(crate) fn $remove(
            mut coefficient: $scalar,
            factor: DecimalFactor,
            limit: u32,
        ) -> ($scalar, u32) {
            if <$scalar>::BITS > 64 && u128::from(coefficient) <= u128::from(u64::MAX) {
                let (residual, count) = remove_u64_factors(coefficient as u64, factor, limit);
                return (residual as $scalar, count);
            }
            match factor {
                DecimalFactor::Two => {
                    let count = coefficient.trailing_zeros().min(limit);
                    (coefficient.wrapping_shr(count), count)
                }
                DecimalFactor::Five => {
                    let mut count = 0;
                    while count < limit && coefficient.is_multiple_of(5) {
                        coefficient /= 5;
                        count += 1;
                    }
                    (coefficient, count)
                }
            }
        }
    };
}

scalar_factor_removal!(remove_u64_factors, u64);
scalar_factor_removal!(remove_u128_factors, u128);

/// Remove up to `limit` exact factors, returning the remaining coefficient
/// and the count removed. For a nonzero coefficient the valuation is at most
/// 255; callers that need it in full can pass that bound.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.1 <= limit, out.1 <= 255,
        magnitude(value) == magnitude(out.0) * pow(factor_value(factor), out.1 as nat),
        (magnitude(value) > 0 ==> magnitude(out.0) > 0),
        (magnitude(value) == 0 ==> magnitude(out.0) == 0 &&
            out.1 as int == if limit < 255 { limit as int } else { 255int }),
        (magnitude(value) > 0 && out.1 < limit ==> magnitude(out.0) % factor_value(factor) != 0),
))]
pub(crate) fn remove_factors(
    mut value: Uint256,
    factor: DecimalFactor,
    limit: u64,
) -> (Uint256, u32) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost initial = value;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::std_specs::iter::group_iter_axioms;
        crate::prefix_range(initial.0, 4);
        vstd::arithmetic::power::lemma_pow0(factor_value(factor));
    }
    let mut removed = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(ix =>
        invariant
            removed <= limit,
            removed <= 255,
            0 <= magnitude(value),
            magnitude(initial) == magnitude(value) * pow(factor_value(factor), removed as nat),
            (magnitude(initial) > 0 ==> magnitude(value) > 0),
            (magnitude(initial) == 0 ==> magnitude(value) == 0),
        invariant_except_break
            removed as int == ix.index(),
            ix.seq().len() == if limit < 255 { limit as nat } else { 255nat },
        ensures
            removed as int == (if limit < 255 { limit as int } else { 255int })
                || magnitude(value) % factor_value(factor) != 0,
    ))]
    for _ in 0..limit.min(255) {
        let (reduced, remainder) = factor.divide(value);
        if remainder != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                    magnitude(value), factor_value(factor), magnitude(reduced), remainder as int,
                );
            }
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let base = factor_value(factor);
            let power = pow(base, removed as nat);
            vstd::arithmetic::power::lemma_pow_adds(base, removed as nat, 1);
            vstd::arithmetic::power::lemma_pow1(base);
            assert(magnitude(initial) == magnitude(reduced) * pow(base, (removed + 1) as nat))
                by (nonlinear_arith)
                requires
                    magnitude(initial) == magnitude(value) * power,
                    magnitude(value) == magnitude(reduced) * base,
                    pow(base, (removed + 1) as nat) == power * base;
        }
        value = reduced;
        removed += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if magnitude(initial) > 0 && removed == 255 {
            proof_math::factor_cap_complete(magnitude(initial), magnitude(value), factor_value(factor));
        }
    }
    (value, removed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::radix_carry::multiply_add;

    fn padded<const N: usize>(unpadded: u64, zeros: u32) -> [u64; N] {
        let mut words = [0; N];
        words[0] = unpadded;
        for _ in 0..zeros {
            assert_eq!(multiply_add(&mut words, 10, 0), 0);
        }
        words
    }

    #[test]
    fn scalar_padding_removal_preserves_exact_coefficients_at_every_bound() {
        let boundary = 1_u128 << 64;
        for (coefficient, zeros) in [
            (0, 0_u32),
            (boundary - 1, 0),
            (boundary, 0),
            (boundary + 1, 0),
            (boundary + 2, 0),
            (boundary - 6, 1),
            (boundary + 4, 1),
            (22 * 10_u128.pow(18), 18),
            (3 * 10_u128.pow(19), 19),
            (7 * 10_u128.pow(20), 20),
            (2 * 10_u128.pow(37), 37),
            (3 * 10_u128.pow(38), 38),
            (u128::MAX, 0),
        ] {
            for limit in (0..=39).chain([u64::MAX]) {
                let removed = limit.min(u64::from(zeros)) as u32;
                let expected = (coefficient / 10_u128.pow(removed), removed);
                assert_eq!(
                    strip_u128_trailing_zeros(coefficient, limit),
                    expected,
                    "coefficient {coefficient}, limit {limit}"
                );
            }
        }
    }

    #[test]
    fn adapter_removes_padding_up_to_the_bound_across_chunk_boundaries() {
        for zeros in [18, 19, 20, 37, 38, 39, 76, 77] {
            let coefficient = Uint256(padded(1, zeros));
            for bound in [0, 1, 18, 19, 20, zeros - 1, zeros, zeros + 1] {
                let removed = zeros.min(bound);
                assert_eq!(
                    coefficient.remove_decimal_padding(u64::from(bound)),
                    (Uint256(padded(1, zeros - removed)), removed),
                );
            }
        }
    }

    #[test]
    fn adapter_counts_zero_as_having_no_padding() {
        let zero = Uint256([0; 4]);
        for bound in [0, 1, u64::MAX] {
            assert_eq!(zero.remove_decimal_padding(bound), (zero, 0));
            assert_eq!(zero.trailing_decimal_zeros(bound), 0);
        }
    }

    #[test]
    fn kernel_removes_padding_from_five_and_six_word_coefficients() {
        for (width, zeros) in [(5, 78), (6, 100)] {
            for bound in [zeros - 1, zeros, zeros + 1] {
                let mut words = padded::<6>(1, zeros);
                let mut scratch = [0; 6];
                let removed = zeros.min(bound);
                let expected = padded::<1>(1, zeros - removed);
                assert_eq!(
                    strip_decimal_trailing_zeros(
                        &mut words[..width],
                        &mut scratch,
                        i128::from(bound),
                    ),
                    (&expected[..], i128::from(removed)),
                );
            }
        }
    }

    #[test]
    fn kernel_returns_empty_input_with_no_removal() {
        let mut words = [];
        let mut scratch = [];
        assert_eq!(
            strip_decimal_trailing_zeros(&mut words, &mut scratch, 20),
            (&[][..], 0)
        );
    }

    #[test]
    fn kernel_leaves_nonzero_input_intact_at_nonpositive_bounds() {
        let expected = padded::<2>(3, 20);
        for bound in [0, -1, i128::MIN] {
            let mut words = expected;
            let mut scratch = [0; 2];
            assert_eq!(
                strip_decimal_trailing_zeros(&mut words, &mut scratch, bound),
                (&expected[..], 0),
            );
        }
    }

    #[test]
    fn kernel_leaves_a_coefficient_with_an_odd_low_word_intact() {
        let expected = [3, 1];
        let mut words = expected;
        let mut scratch = [0; 2];
        assert_eq!(
            strip_decimal_trailing_zeros(&mut words, &mut scratch, i128::MAX),
            (&expected[..], 0),
        );
    }

    #[test]
    fn kernel_removes_padding_through_a_zero_low_word() {
        let mut words = padded::<4>(1, 64);
        let mut scratch = [0; 4];
        assert_eq!(
            strip_decimal_trailing_zeros(&mut words, &mut scratch, 65),
            (&[1][..], 64),
        );
    }

    #[test]
    fn kernel_uses_the_available_low_word_zero_bits_for_a_short_chunk() {
        let mut words = padded::<1>(3, 18);
        let mut scratch = [0];
        assert_eq!(
            strip_decimal_trailing_zeros(&mut words, &mut scratch, 20),
            (&[3][..], 18),
        );
    }

    #[test]
    fn kernel_returns_an_exact_chunk_quotient_in_scratch() {
        let mut words = padded::<2>(3, 19);
        let mut scratch = [0; 2];
        let scratch_start = scratch.as_ptr();
        let (quotient, removed) = strip_decimal_trailing_zeros(&mut words, &mut scratch, 20);
        assert_eq!((quotient, removed), (&[3][..], 19));
        assert_eq!(quotient.as_ptr(), scratch_start);
    }

    #[test]
    fn kernel_returns_a_partial_chunk_quotient_in_the_input_buffer() {
        let mut words = padded::<2>(22, 18);
        let mut scratch = [0; 2];
        let input_start = words.as_ptr();
        let (quotient, removed) = strip_decimal_trailing_zeros(&mut words, &mut scratch, 20);
        assert_eq!((quotient, removed), (&[22][..], 18));
        assert_eq!(quotient.as_ptr(), input_start);
    }

    #[test]
    fn wide_factor_removal_honors_power_of_two_and_cancellation_bounds() {
        let coefficient = Uint256([0, 0, 0, 1 << 63]);
        assert_eq!(
            remove_factors(coefficient, DecimalFactor::Two, 255),
            (Uint256([1, 0, 0, 0]), 255)
        );
        assert_eq!(
            remove_factors(coefficient, DecimalFactor::Two, 65),
            (Uint256([0, 0, 1 << 62, 0]), 65)
        );
        assert_eq!(
            remove_factors(Uint256([750, 0, 0, 0]), DecimalFactor::Five, 2),
            (Uint256([30, 0, 0, 0]), 2)
        );
    }
}
