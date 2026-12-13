// SPDX-License-Identifier: Apache-2.0
//! Decimal square roots share the restoring kernel and ratio rounding path.

use crate::div_word::div_word_in_place;
use crate::payload::compare_equal_width as compare;
#[cfg(verus_keep_ghost)]
use crate::payload::{magnitude as mag, power2};
use core::{cmp::Ordering, num::NonZeroU64};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
mod sample_ratio;
pub use sample_ratio::sample_ratio;

use crate::{DecimalScale, Uint256, fixed_exact::FixedExactDecimal};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[doc(hidden)]
pub enum FixedSqrtError {
    CoefficientOverflow,
}

/// Validates sqrt's mathematical domain at the caller's error boundary.
#[doc(hidden)]
pub struct NonnegativeRadicand(FixedExactDecimal);

impl NonnegativeRadicand {
    pub fn new(value: FixedExactDecimal) -> Option<Self> {
        (!value.negative || value.coefficient.is_zero()).then_some(Self(value))
    }
    #[doc(hidden)]
    pub fn without_padding(self) -> Self {
        Self(self.0.without_padding())
    }
}

fn shift_pair(words: &mut [u64], mut pair: u64) {
    for word in words {
        let carry = *word >> 62;
        *word = (*word << 2) | pair;
        pair = carry;
    }
}

// The restoring loop maintains input-prefix = root² + remainder.
fn restoring_root_into(input: &[u64], root: &mut [u64], remainder: &mut [u64], trial: &mut [u64]) {
    let used = crate::payload::integer_words(input);
    for i in (0..used * 32).rev() {
        shift_pair(remainder, (input[i / 32] >> (2 * (i % 32))) & 3);
        trial[..root.len()].copy_from_slice(root);
        trial[root.len()..].fill(0);
        shift_pair(trial, 1);
        let up = compare(remainder, trial) != Ordering::Less;
        if up {
            let borrow = crate::radix_carry::combine_equal_width(remainder, trial, true);
            debug_assert!(!borrow);
        }
        let mut bit = u64::from(up);
        for word in root.iter_mut() {
            let next = *word >> 63;
            *word = (*word << 1) | bit;
            bit = next;
        }
    }
}

fn general_root_publication(
    root: &mut [u64],
    round_up: bool,
    target: i64,
) -> Result<FixedExactDecimal, FixedSqrtError> {
    let used = crate::payload::integer_words(root);
    if used <= INPUT_WORDS || root[..used] == [0, 0, 0, 0, 1] {
        let mut floor = [0; INPUT_WORDS + 1];
        floor[..used].copy_from_slice(&root[..used]);
        return Ok(crate::fixed_exp_log::nearby_root_value(
            floor,
            round_up,
            -target as i32,
        ));
    }
    match div_word_in_place(root, 10) {
        0 | 1 => {}
        8 | 9 => {
            crate::radix_carry::add_one(root);
        }
        _ => return Err(FixedSqrtError::CoefficientOverflow),
    }
    store_scaled_root(root, i128::from(target) + 1).ok_or(FixedSqrtError::CoefficientOverflow)
}

const INPUT_WORDS: usize = 4;

// Outward fixed-point ceiling for log2(10); places is nonnegative
// and bounded by the selected radicand domain before this is called.
fn decimal_grid_bits_upper(places: i128) -> i128 {
    (places * 3_321_929 + 999_999) / 1_000_000
}

fn stored_root(coefficient: Uint256, exponent: i64) -> FixedExactDecimal {
    if coefficient.is_zero() {
        FixedExactDecimal {
            coefficient,
            exponent: 0,
            negative: false,
        }
    } else {
        FixedExactDecimal {
            coefficient,
            exponent,
            negative: false,
        }
        .without_padding()
    }
}

/// Compute sqrt(input) at the requested fractional scale, half-even.
#[doc(hidden)]
pub fn decimal_sqrt(
    input: NonnegativeRadicand,
    scale: DecimalScale,
) -> Result<FixedExactDecimal, FixedSqrtError> {
    let input = input.0;
    let words = &input.coefficient.0;
    let used = crate::payload::integer_words(words);
    sample_ratio(
        &words[..used],
        NonZeroU64::MIN,
        i128::from(input.exponent),
        scale,
    )
}

fn store_scaled_root(root: &mut [u64], mut exponent: i128) -> Option<FixedExactDecimal> {
    let mut used = crate::payload::integer_words(root);
    while used > INPUT_WORDS {
        if div_word_in_place(&mut root[..used], 10) != 0 {
            return None;
        }
        exponent += 1;
        used = crate::payload::integer_words(&root[..used]);
    }
    let mut coefficient = [0; INPUT_WORDS];
    coefficient[..used].copy_from_slice(&root[..used]);
    match i64::try_from(exponent) {
        Ok(exponent) => Some(stored_root(Uint256(coefficient), exponent)),
        Err(_) => crate::fixed_exact::normalize_fixed(Uint256(coefficient), exponent, false).ok(),
    }
}

#[cfg(kani)]
mod root_kani {
    use super::shift_pair;

    #[kani::proof]
    #[kani::unwind(3)]
    fn root_limb_matches_widened_reference() {
        let word: u64 = kani::any();
        let pair = u64::from(kani::any::<u8>() & 3);
        let widened = u128::from(word) * 4 + u128::from(pair);
        let mut limbs = [word, 0];
        shift_pair(&mut limbs, pair);
        let [low, carry] = limbs;
        assert_eq!(u128::from(low) + (u128::from(carry) << 64), widened);
        kani::cover!(
            carry == 3 && pair == 3,
            "the largest limb carry and pair are reachable"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_stored_general;

    fn root_and_remainder(input: &[u64]) -> (Vec<u64>, Vec<u64>) {
        // Exercise the same workspace shape as the sample_ratio caller.
        let root_len = input.len().div_ceil(2) + 1;
        let mut scratch = vec![0; root_len * 3 + 2];
        let (root, remaining) = scratch.split_at_mut(root_len);
        let (remainder, trial) = remaining.split_at_mut(root_len + 1);
        restoring_root_into(input, root, remainder, trial);
        (root.to_vec(), remainder.to_vec())
    }

    fn sqrt(input: FixedExactDecimal, raw_scale: i32) -> Result<FixedExactDecimal, FixedSqrtError> {
        decimal_sqrt(
            NonnegativeRadicand::new(input).unwrap(),
            DecimalScale::new(raw_scale).unwrap(),
        )
    }
    fn decimal(words: [u64; 4], exponent: i64, negative: bool) -> FixedExactDecimal {
        FixedExactDecimal {
            coefficient: Uint256(words),
            exponent,
            negative,
        }
    }
    fn positive(low: u64, exponent: i64) -> FixedExactDecimal {
        decimal([low, 0, 0, 0], exponent, false)
    }
    fn parts(result: FixedExactDecimal) -> ([u64; 4], i64, bool) {
        (result.coefficient.0, result.exponent, result.negative)
    }

    #[test]
    fn maximal_scaled_radicand_rounds_into_root_headroom() {
        const SCALED_ROOT_WORDS: usize = 13;
        const SCALED_TRIAL_WORDS: usize = SCALED_ROOT_WORDS + 1;
        // For N=2^1600-1, its floor root is 2^800-1, but its
        // half-even rounded root is 2^800.
        let mut root = [0; SCALED_ROOT_WORDS];
        let mut remainder = [0; SCALED_TRIAL_WORDS];
        let mut extended = [0; SCALED_TRIAL_WORDS];
        restoring_root_into(&[u64::MAX; 25], &mut root, &mut remainder, &mut extended);
        extended[SCALED_ROOT_WORDS..].fill(0);
        extended[..SCALED_ROOT_WORDS].copy_from_slice(&root);
        let midpoint = compare(&remainder, &extended);
        assert!(crate::round::half_even_increment(
            midpoint.is_gt(),
            midpoint.is_eq(),
            root[0] & 1 != 0
        ));
        crate::radix_carry::add_one(&mut root);
        let mut expected = [0; SCALED_ROOT_WORDS];
        expected[12] = 1u64 << 32;
        assert_eq!(root, expected);
    }

    #[test]
    fn restoring_root_matches_independent_compact_boundaries() {
        // Binary search by squaring, independently of the radix-4 loop.
        // The exclusive upper bound is never squared.
        fn expected(n: u128) -> (u64, u128) {
            let (mut low, mut high) = (0, 1u128 << 64);
            while high - low > 1 {
                let mid = low + (high - low) / 2;
                if mid * mid <= n {
                    low = mid;
                } else {
                    high = mid;
                }
            }
            (low as u64, n - low * low)
        }

        fn check(n: u128) {
            let (root, remainder) = expected(n);
            let mut input = [0; 25];
            input[0] = n as u64;
            input[1] = (n >> 64) as u64;
            for input in [&input[..8], &input[..]] {
                let (got_root, got_remainder) = root_and_remainder(input);
                assert_eq!(got_root[0], root, "{n}");
                assert!(got_root[1..].iter().all(|&limb| limb == 0), "{n}");
                assert_eq!(
                    [got_remainder[0], got_remainder[1]],
                    [remainder as u64, (remainder >> 64) as u64],
                    "{n}"
                );
                assert!(got_remainder[2..].iter().all(|&limb| limb == 0), "{n}");
            }
        }

        for bit in 0..128 {
            let n = 1u128 << bit;
            for input in [n - 1, n, n + 1] {
                check(input);
            }
        }
        for q in [
            1,
            3,
            u128::from(u32::MAX),
            1u128 << 32,
            u128::from(u64::MAX),
        ] {
            let square = q * q;
            for input in [square - 1, square, square + 1, square + 2 * q] {
                check(input);
            }
        }
        assert_eq!(expected(u128::MAX), (u64::MAX, 2 * u128::from(u64::MAX)));
        check(u128::MAX);
    }

    #[test]
    fn restoring_root_brackets_512_wide_square_edges() {
        for h in 0..=u64::from(u8::MAX) {
            // For q = 2^64 + h, construct q^2 and the last integer below
            // (q+1)^2 from the binomial expansion. Both floor roots are q.
            for [lo, hi] in [[0, 0], [2 * h, 2]] {
                let input = [h * h + lo, 2 * h + hi, 1, 0, 0, 0, 0, 0];
                let (root, remainder) = root_and_remainder(&input);
                assert_eq!(root[..2], [h, 1]);
                assert!(root[2..].iter().all(|&limb| limb == 0));
                assert_eq!(remainder[..2], [lo, hi]);
                assert!(remainder[2..].iter().all(|&limb| limb == 0));
            }
        }
    }

    #[test]
    fn wide_square_near_the_coefficient_limit_keeps_its_exact_root() {
        // (2^128 - 1)^2 = 2^256 - 2^129 + 1.
        let square = [1, 0, u64::MAX - 1, u64::MAX];
        let result = sqrt(decimal(square, 0, false), 0).unwrap();
        assert_eq!(result.coefficient.0, [u64::MAX, u64::MAX, 0, 0]);
        assert_eq!(result.exponent, 0);
        assert!(!result.negative);
    }

    // Negative inputs have no real square root. The scale must be in 0..=38.
    #[test]
    fn fixed_root_preserves_zero_value_and_refuses_nonzero_negative_input() {
        let zero = decimal([0; 4], i64::MIN, true);
        assert_eq!(parts(sqrt(zero, 38).unwrap()), ([0; 4], 0, false));
        let negative = decimal([0, 0, 0, 1], 0, true);
        assert!(NonnegativeRadicand::new(negative).is_none());
        assert!(DecimalScale::new(-1).is_none());
        assert!(DecimalScale::new(39).is_none());
    }

    #[test]
    fn exact_and_half_even_midpoint_boundaries() {
        for (coefficient, exponent, expected) in [
            (25, -2, 0),  // 0.5, even low
            (225, -2, 2), // 1.5, even high
            (625, -2, 2), // 2.5, even low
        ] {
            let actual = sqrt(positive(coefficient, exponent), 0).unwrap();
            assert_eq!(parts(actual), ([expected, 0, 0, 0], 0, false));
        }
        // Inexact roots are compared with independent 360-digit Decimal sqrt.
        for (coefficient, exponent, reference) in [
            (
                62500001,
                -7,
                "2.5000000199999999200000006399999936000000716799991398400108134398594252818743295745091177922376449886",
            ),
            (
                62499999,
                -7,
                "2.4999999799999999199999993599999935999999283199991398399891865598594252781256703745091170877623451486",
            ),
            (
                25000000001,
                -11,
                "0.5000000000099999999999000000000019999999999500000000013999999999580000000013199999999571000000014299",
            ),
        ] {
            let root = sqrt(positive(coefficient, exponent), 0).unwrap();
            assert!(!root.negative);
            assert_stored_general(
                root,
                reference,
                0,
                &format!("sqrt({coefficient}*10^{exponent})"),
            );
        }
        let exact = sqrt(positive(4, 100), 38).unwrap();
        assert_eq!(parts(exact), ([2, 0, 0, 0], 50, false));
    }

    // Squaring the bounds shows that no storable tick lies within
    // ±2 ULP after normalization at scale 38.
    #[test]
    fn a_perfect_square_has_one_canonical_value_across_exponents() {
        // sqrt(400 * 10^-2) = 2, the same logical value as sqrt(4).
        let normal = sqrt(positive(400, -2), 38).unwrap();
        assert_eq!(parts(normal), ([2, 0, 0, 0], 0, false));
        assert_eq!(parts(normal), parts(sqrt(positive(4, 0), 38).unwrap()));
        for exp in [384, 424, 500] {
            let exact = sqrt(positive(4, exp), 38).unwrap();
            assert_eq!(parts(exact), ([2, 0, 0, 0], exp / 2, false));
        }
        // For N = 3×10^576, floor(sqrt(N)) has 289 digits. A storable
        // tick needs at least 212 trailing zeros. Squaring the adjacent
        // multiples of 10^212, shifted inward by 2, shows neither can
        // be within 2 ticks of sqrt(N).
        assert_eq!(
            sqrt(positive(3, 500), 38).err(),
            Some(FixedSqrtError::CoefficientOverflow)
        );
    }

    #[test]
    fn rounded_width_is_checked_after_exact_zero_removal() {
        let mut coefficient = [
            0x4135530000000019,
            0xc9f67e475d4b4677,
            0x49ef0eb713f39eb8,
            0xdd15fe86affad912,
        ];
        // For M=10^38-1, sqrt((10*M*M+d)*100) needs decimal padding
        // on the scale-38 grid. Independent Decimal sqrt references.
        let references = [
            "3162277660168379331998893544432718533687.9323627235330335375159173482672533022956521638094104572851581429759572491477671683805269962750765658",
            "3162277660168379331998893544432718533687.9323627235330335375159173482672533023114635521102523539451526106981208418165230579601614993759640348",
        ];
        for d in 15..=17 {
            let rounded = sqrt(decimal(coefficient, 2, false), 38);
            if d >= 16 {
                let value = rounded.unwrap();
                crate::test_support::assert_normalized(&value, "wide sqrt");
                assert_stored_general(value, references[d - 16], 38, &format!("wide sqrt d={d}"));
            } else {
                // For d=15, the floor tick ends in 7
                // with fraction >1/2. The nearest multiple of ten is
                // more than 2 ticks above it; all other nearby ticks are too wide.
                assert_eq!(rounded.err(), Some(FixedSqrtError::CoefficientOverflow));
            }
            coefficient[0] += 1;
        }
    }

    #[test]
    fn exact_root_preserves_wide_radicand_value() {
        // The 2^254 coefficient times 10^388 has exact root 2^127 * 10^194.
        let coefficient = [0, 0, 0, 1 << 62];
        let root = sqrt(decimal(coefficient, 388, false), 38).unwrap();
        assert_eq!(root.coefficient.0, [0, 1 << 63, 0, 0]);
        assert_eq!(root.exponent, 194);
    }

    #[test]
    fn scale_38_wide_radicand_and_stored_coefficient_overflow() {
        // These are stored intermediates: sqrt(2*10^e) is outside the
        // public range, but the result must still satisfy GENERAL on its grid.
        // Independent 360-digit Decimal sqrt on the exact radicands.
        for (exponent, reference) in [
            (
                76,
                "141421356237309504880168872420969807856.9671875376948073176679737990732478462107038850387534327641572735013846230912297024924836055850737212",
            ),
            (
                78,
                "1414213562373095048801688724209698078569.6718753769480731766797379907324784621070388503875343276415727350138462309122970249248360558507372126",
            ),
        ] {
            let value = sqrt(positive(2, exponent), 38).unwrap();
            crate::test_support::assert_normalized(&value, "sqrt(2*10^e)");
            assert_stored_general(value, reference, 38, &format!("sqrt(2*10^{exponent})"));
        }
    }
}
