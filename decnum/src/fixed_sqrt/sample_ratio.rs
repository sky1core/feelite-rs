// SPDX-License-Identifier: Apache-2.0

use super::{
    FixedSqrtError, compare, decimal_grid_bits_upper, general_root_publication,
    restoring_root_into, store_scaled_root,
};
use crate::{
    DecimalScale,
    decimal_discard::discard,
    decimal_factors::reduce_denominator,
    fixed_division::mean_quotient::{append_stream_digit, decimal_digit_words, divide_and_trim},
    fixed_exact::FixedExactDecimal,
};
use core::{cmp::Ordering, num::NonZeroU64};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

fn workspace(words: &[u64], capacity: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(capacity);
    out.extend_from_slice(words);
    out
}

#[derive(Clone, Copy)]
enum RatioScaling {
    RoundedZero,
    ExactOnly,
    Scaled(ScaledGrid),
}

#[derive(Clone, Copy)]
enum ScaleDirection {
    Down(i128),
    Up(i128),
}

#[derive(Clone, Copy)]
struct ScaledGrid {
    direction: ScaleDirection,
    extra_root_places: i128,
    general_candidates: bool,
}

// Strict directed bounds on log2(10), with one simple rational grid.
// The ratio workspace domain bounds shifted exponents before calling.
const DECIMAL_BITS_DENOMINATOR: i128 = 1_000_000;
const DECIMAL_BITS_LOWER: i128 = 3_321_928;

fn removed_decimal_bits(places: i128) -> i128 {
    places * DECIMAL_BITS_LOWER / DECIMAL_BITS_DENOMINATOR
}

fn general_grid_may_need_neighbor(words: &[u64], shift: i128, denominator: NonZeroU64) -> bool {
    // The leading word gives a bound without scanning the coefficient.
    // A zero final word simply lowers the length-only bound by one word.
    let bits = (words.len() as i128) * 64
        - words
            .last()
            .map_or(0, |top| i128::from(top.leading_zeros()));
    let scaled = if shift < 0 {
        bits - removed_decimal_bits(-shift)
    } else {
        bits + decimal_grid_bits_upper(shift)
    };
    // 2^252 < 10^76 - 4*10^38. If the radicand is below that
    // power of two, its rounded root is safely below 10^38 ticks.
    scaled - i128::from(denominator.get().ilog2()) > 252
}

fn exact_only_shift(words: i128) -> i128 {
    words * 20 + 400
}

fn ratio_scaling(
    words: &[u64],
    exponent: i128,
    denominator: NonZeroU64,
    scale: DecimalScale,
) -> RatioScaling {
    // With N < 10^(20*words), 1 <= d < 10^20, and shift > 20*words+400,
    // a fitting rounded root q = K*10^j (K < 10^78) is only possible
    // if exact: q must be within 1/2 of t = sqrt(N*10^shift/d).
    // From t/2 < q < 2*t we have 2j > shift-178. Unless zero, the
    // difference N*10^shift - d*q² has magnitude >=10^min(shift,2j),
    // while rounding demands a magnitude <= d*(q+1/4)
    // < 10^(21+(20*words+shift)/2). The bounds cannot overlap.
    // Compare in the original exponent coordinate. Only the
    // middle interval needs the shifted exponent, and its endpoints fit.
    let offset = 2 * i128::from(scale.get());
    let length = words.len() as i128;
    if exponent > exact_only_shift(length) - offset {
        RatioScaling::ExactOnly
    } else if exponent < -(length * 20 + 2) - offset {
        RatioScaling::RoundedZero
    } else {
        let shift = exponent + offset;
        // If a 38-digit publication could matter, keep enough additional
        // places to distinguish an exact finite root from an irrational
        // or recurring root in the SAME restoring pass. A finite ratio's
        // denominator divides 10^floor(log2(d)), and a decimal square
        // normalized to an integer has even decimal scale.
        let general_candidates = general_grid_may_need_neighbor(words, shift, denominator);
        let extra_root_places = if general_candidates {
            let needed = (i128::from(denominator.get().ilog2()) - shift).max(0);
            (needed + 1) / 2
        } else {
            0
        };
        let fine_shift = shift + 2 * extra_root_places;
        let direction = if fine_shift < 0 {
            ScaleDirection::Down(-fine_shift)
        } else {
            ScaleDirection::Up(fine_shift)
        };
        RatioScaling::Scaled(ScaledGrid {
            direction,
            extra_root_places,
            general_candidates,
        })
    }
}

fn exact_target(coefficient: &mut Vec<u64>, exponent: i128, mut delta: i128) -> Option<i128> {
    // Decimal zero padding can hide a fitting square. The exponent of
    // a normalized decimal square is even, because its root has an
    // integral decimal exponent and its squared coefficient still ends
    // in a nonzero digit. Remove a zero rather than adding one to make
    // an odd exponent even; adding it can overflow an eight-word square.

    while coefficient.len() > 8 || (exponent ^ delta) & 1 != 0 {
        if divide_and_trim(coefficient, NonZeroU64::new(10).unwrap()) != 0 {
            return None;
        }

        delta += 1;
    }
    // The normalization loop leaves an even exponent.

    Some((exponent >> 1u32) + (((exponent & 1) + delta) >> 1u32))
}

struct PreparedRadicand {
    input: Vec<u64>,
    remainder: u64,
    discarded: u64,
    sticky: bool,
    target: i128,
}

fn prepare_radicand(
    words: &[u64],
    denominator: NonZeroU64,
    exponent: i128,
    target: i64,
    grid: Option<ScaledGrid>,
) -> Option<PreparedRadicand> {
    let (mut coefficient, discarded, sticky) = match grid.map(|grid| grid.direction) {
        Some(ScaleDirection::Down(places)) => {
            let mut coefficient = words.to_vec();
            let dropped = discard(&mut coefficient, places as u128);
            coefficient.truncate(dropped.used);
            (coefficient, dropped.leading_two, dropped.sticky)
        }
        Some(ScaleDirection::Up(places)) => {
            let appended = ((places + 18) / 19) as usize;
            (workspace(words, words.len() + appended + 1), 0, false)
        }
        None => (workspace(words, words.len() + 5), 0, false),
    };
    let remainder = divide_and_trim(&mut coefficient, denominator);
    let (mut remainder, divisor, places) = match grid.map(|grid| grid.direction) {
        Some(ScaleDirection::Down(_)) => (remainder, denominator.get(), 0),
        Some(ScaleDirection::Up(places)) => (remainder, denominator.get(), places),
        None => {
            let parts = reduce_denominator(remainder, denominator);
            if parts.residual != 1 {
                return None;
            }
            (
                parts.numerator,
                parts.denominator,
                i128::from(parts.twos.max(parts.fives)),
            )
        }
    };
    let divisor = u128::from(divisor);
    for _ in 0..places {
        let (digit, rest) = decimal_digit_words(remainder, divisor);
        append_stream_digit(&mut coefficient, digit);
        remainder = rest;
    }
    let target = if grid.is_some() {
        i128::from(target)
    } else {
        debug_assert_eq!(remainder, 0);
        exact_target(&mut coefficient, exponent, -places)?
    };
    Some(PreparedRadicand {
        input: coefficient,
        remainder,
        discarded,
        sticky,
        target,
    })
}

/// Round sqrt(words * 10^exponent / denominator); compare the
/// discarded fraction with the midpoint exactly.
pub fn sample_ratio(
    words: &[u64],
    denominator: NonZeroU64,
    exponent: i128,
    scale: DecimalScale,
) -> Result<FixedExactDecimal, FixedSqrtError> {
    let significant_words = crate::payload::integer_words(words);
    if significant_words == 0 {
        return Ok(FixedExactDecimal::from_u64(0));
    }

    let grid = match ratio_scaling(words, exponent, denominator, scale) {
        RatioScaling::ExactOnly => None,
        RatioScaling::RoundedZero => return Ok(FixedExactDecimal::from_u64(0)),
        RatioScaling::Scaled(grid) => Some(grid),
    };
    let target = -i64::from(scale.get());
    let PreparedRadicand {
        input,
        remainder,
        discarded,
        sticky,
        target: stored_exponent,
    } = prepare_radicand(
        &words[..significant_words],
        denominator,
        exponent,
        target,
        grid,
    )
    .ok_or(FixedSqrtError::CoefficientOverflow)?;
    let root_len = (input.len()).div_ceil(2) + 1;

    let total = root_len * 3 + 2;
    let mut scratch = vec![0; total];

    let (root, remaining) = scratch.split_at_mut(root_len);
    let (integer_remainder, trial) = remaining.split_at_mut(root_len + 1);

    restoring_root_into(&input, root, integer_remainder, trial);

    let exact = crate::payload::integer_words(integer_remainder) == 0
        && remainder == 0
        && discarded == 0
        && !sticky;
    let Some(grid) = grid else {
        if !exact {
            return Err(FixedSqrtError::CoefficientOverflow);
        }
        return store_scaled_root(root, stored_exponent).ok_or(FixedSqrtError::CoefficientOverflow);
    };
    let (up, on_grid) = if grid.extra_root_places != 0 {
        let dropped = discard(root, grid.extra_root_places as u128);
        let midpoint = dropped.midpoint(!exact);
        let up =
            crate::round::half_even_increment(midpoint.is_gt(), midpoint.is_eq(), root[0] & 1 != 0);
        (up, exact && !dropped.nonzero())
    } else if exact {
        (false, true)
    } else {
        trial[..root_len].copy_from_slice(root);
        trial[root_len] = 0;
        let midpoint = match compare(integer_remainder, trial) {
            Ordering::Equal => {
                let compare = (400 * u128::from(remainder) + 4 * u128::from(discarded))
                    .cmp(&(100 * u128::from(denominator.get())));
                if compare == Ordering::Equal && sticky {
                    Ordering::Greater
                } else {
                    compare
                }
            }
            order => order,
        };
        (
            crate::round::half_even_increment(midpoint.is_gt(), midpoint.is_eq(), root[0] & 1 != 0),
            false,
        )
    };
    if !on_grid && !crate::round::automatic_coefficient_fits(root, up) {
        return Err(FixedSqrtError::CoefficientOverflow);
    }
    if grid.general_candidates && !exact {
        return general_root_publication(root, up, target);
    }
    if up {
        crate::radix_carry::add_one(root);
    }
    store_scaled_root(root, stored_exponent).ok_or(FixedSqrtError::CoefficientOverflow)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_stored_general;

    fn run_ratio(
        words: &[u64],
        denominator: NonZeroU64,
        exponent: i128,
        scale: DecimalScale,
    ) -> Result<FixedExactDecimal, FixedSqrtError> {
        sample_ratio(words, denominator, exponent, scale)
    }

    // An exact root outside the coefficient limit cannot be approximated.
    #[test]
    fn exact_square_above_the_coefficient_limit_is_not_approximated() {
        // The exact square root of 2^512 is 2^256, unrepresentable in
        // four limbs at any decimal exponent. No GENERAL alternative.
        assert_eq!(
            run_ratio(
                &[0, 0, 0, 0, 0, 0, 0, 0, 1],
                NonZeroU64::MIN,
                0,
                DecimalScale::new(0).unwrap(),
            )
            .err(),
            Some(FixedSqrtError::CoefficientOverflow),
        );
    }

    // The exact root (2^448−1) does not fit a
    // 256-bit coefficient and has no removable decimal zero.
    #[test]
    fn wide_exact_radicand_does_not_fit_the_stored_root() {
        // Ratio of x²/1 at scale 0. x=B^7-1, B=2^64, so
        // x²=B^14-2*B^7+1 occupies 14 limbs and requires 448 pairs.
        let mut words = [u64::MAX; 14];
        words[..7].fill(0);
        words[0] = 1;
        words[7] -= 1;
        assert!(matches!(
            run_ratio(&words, NonZeroU64::MIN, 0, DecimalScale::new(0).unwrap()),
            Err(FixedSqrtError::CoefficientOverflow)
        ));
    }

    #[test]
    fn decimal_upshift_matches_independent_wide_rational_quotients() {
        // Compute the exact quotient independently in radix 256:
        // expand N to N*10^j first, then divide it by d.
        fn quotient(mut bytes: Vec<u8>, denominator: u64) -> (Vec<u8>, u64) {
            let mut remainder = 0u128;
            for byte in bytes.iter_mut().rev() {
                let current = remainder * 256 + u128::from(*byte);
                *byte = (current / u128::from(denominator)) as u8;
                remainder = current % u128::from(denominator);
            }
            while bytes.last() == Some(&0) {
                bytes.pop();
            }
            (bytes, remainder as u64)
        }
        fn scale_ten(bytes: &mut Vec<u8>) {
            let mut carry = 0u16;
            for byte in bytes.iter_mut() {
                let current = u16::from(*byte) * 10 + carry;
                *byte = current as u8;
                carry = current >> 8;
            }
            if carry != 0 {
                bytes.push(carry as u8);
            }
        }
        for (width, places) in [(31, 19), (32, 20), (33, 76), (65, 400)] {
            let words = vec![u64::MAX; width];
            for divisor in [NonZeroU64::MIN, NonZeroU64::new(u64::MAX).unwrap()] {
                let mut numerator = vec![u8::MAX; width * 8];
                for _ in 0..places {
                    scale_ten(&mut numerator);
                }
                let (expected, remainder) = quotient(numerator, divisor.get());
                let direction = ScaleDirection::Up(places);
                let actual = prepare_radicand(
                    &words,
                    divisor,
                    0,
                    0,
                    Some(ScaledGrid {
                        direction,
                        extra_root_places: 0,
                        general_candidates: false,
                    }),
                )
                .unwrap();
                let mut bytes: Vec<_> = actual
                    .input
                    .iter()
                    .flat_map(|word| word.to_le_bytes())
                    .collect();
                while bytes.last() == Some(&0) {
                    bytes.pop();
                }
                assert_eq!(bytes, expected);
                assert_eq!(actual.remainder, remainder);
            }
        }
    }

    #[test]
    fn exhausted_downshift_retains_discarded_nonzero_information() {
        // (2^4096-1) / 10^1340 is below 0.01 but is not zero. The
        // coefficient vanishes before all full 19-place steps finish.
        let words = [u64::MAX; 64];
        let scaled = prepare_radicand(
            &words,
            NonZeroU64::new(7).unwrap(),
            0,
            0,
            Some(ScaledGrid {
                direction: ScaleDirection::Down(1340),
                extra_root_places: 0,
                general_candidates: false,
            }),
        )
        .unwrap();
        assert!(scaled.input.is_empty());
        assert_eq!((scaled.remainder, scaled.discarded), (0, 0));
        assert!(scaled.sticky);
    }

    #[test]
    fn supplied_padded_root_tick_and_exact_ratio_store_one() {
        let exact = run_ratio(&[1], NonZeroU64::MIN, 0, DecimalScale::new(1).unwrap()).unwrap();
        let stored = store_scaled_root(&mut [10, 0], -1).unwrap();
        assert_eq!(
            crate::test_support::decimal_parts(&exact),
            ([1, 0, 0, 0], 0, false)
        );
        assert_eq!(
            crate::test_support::decimal_parts(&stored),
            ([1, 0, 0, 0], 0, false)
        );
    }

    // Squaring the bounds shows that no storable tick lies
    // within ±2 ULP after normalization at scale 38.
    #[test]
    fn exact_fraction_keeps_its_exponent_even_when_scaled_scratch_cannot_fit() {
        let run = |n, d, e, scale| {
            run_ratio(
                &[n],
                NonZeroU64::new(d).unwrap(),
                e,
                DecimalScale::new(scale).unwrap(),
            )
        };
        // (3/4)^2 = 9/16; scale can retain or round that exact root.
        assert_eq!(
            crate::test_support::decimal_parts(&run(9, 16, 0, 38).unwrap()),
            ([75, 0, 0, 0], -2, false)
        );
        assert_eq!(
            crate::test_support::decimal_parts(&run(9, 16, 0, 1).unwrap()),
            ([8, 0, 0, 0], -1, false)
        );
        // sqrt((9/4) * 10^500) = 15 * 10^249.
        assert_eq!(
            crate::test_support::decimal_parts(&run(9, 4, 500, 38).unwrap()),
            ([15, 0, 0, 0], 249, false)
        );
        // sqrt((63/28) × 10^500) = 15 × 10^249.
        assert_eq!(
            crate::test_support::decimal_parts(&run(63, 28, 500, 38).unwrap()),
            ([15, 0, 0, 0], 249, false)
        );
        // At scale 38 the squared tick is N = 3×10^576/4. Its floor
        // root has 288 digits, so any storable tick needs at least 211
        // trailing zeros. The squares of the bounding multiples of
        // 10^211, shifted inward by 2, still straddle N.
        assert_eq!(
            run(3, 4, 500, 38).err(),
            Some(FixedSqrtError::CoefficientOverflow)
        );
    }

    #[test]
    fn exact_root_retains_coefficient_padding_at_maximum_exponent() {
        // sqrt(100 × 10^(2 × MAX)) = 10 × 10^MAX. Removing the
        // final zero would require an exponent that storage cannot encode.
        let value = run_ratio(
            &[100],
            NonZeroU64::MIN,
            2 * i128::from(i64::MAX),
            DecimalScale::new(0).unwrap(),
        )
        .unwrap();
        assert_eq!(
            crate::test_support::decimal_parts(&value),
            ([10, 0, 0, 0], i64::MAX, false)
        );
    }

    #[test]
    fn exact_root_pads_above_maximum_exponent_when_storage_allows_it() {
        // sqrt(100 × 10^(2 × (MAX+1))) = 100 × 10^MAX.
        let value = run_ratio(
            &[100],
            NonZeroU64::MIN,
            2 * (i128::from(i64::MAX) + 1),
            DecimalScale::new(0).unwrap(),
        )
        .unwrap();
        assert_eq!(
            crate::test_support::decimal_parts(&value),
            ([100, 0, 0, 0], i64::MAX, false)
        );
    }

    #[test]
    fn sample_ratio_handles_both_stored_operand_exponent_limits() {
        // For samples [-a, 0, a], the product variance numerator is
        // 6*a^2 and the divisor is 6. Take a = 10 * 10^MAX and
        // a = 1 * 10^MIN, both storable as input coefficients.
        let divisor = NonZeroU64::new(6).unwrap();
        let scale = DecimalScale::new(38).unwrap();
        let tiny = run_ratio(&[6], divisor, 2 * i128::from(i64::MIN), scale).unwrap();
        // The nonzero exact root is smaller than half of the quantum.
        assert_eq!(
            crate::test_support::decimal_parts(&tiny),
            ([0, 0, 0, 0], 0, false)
        );

        let wide = run_ratio(&[600], divisor, 2 * i128::from(i64::MAX), scale).unwrap();
        // Taking even one zero from the root coefficient would require
        // a stored exponent above MAX, so the exact root keeps it.
        assert_eq!(
            crate::test_support::decimal_parts(&wide),
            ([10, 0, 0, 0], i64::MAX, false)
        );
    }

    #[test]
    fn exact_only_removes_zeros_until_both_width_and_parity_fit() {
        // N = 100*(2*10^76-1)^2. N is 514 bits; N/10 is 511 bits
        // but an exponent of 1001 is odd. One more decimal reduction
        // permits the exact root to fit.
        let input = [
            0x0000000000000064,
            0x582cb6be87170000,
            0x310d039071ef3235,
            0x89a3144156136bff,
            0x9f2f4bf988517bfe,
            0x7291f93e23514dc4,
            0xabed543feb3f63e9,
            0xfbbbed612bfe180e,
            0x0000000000000002,
        ];
        let value = run_ratio(
            &input,
            NonZeroU64::MIN,
            1000,
            DecimalScale::new(38).unwrap(),
        )
        .unwrap();
        assert_eq!(value.exponent(), 501);
        assert_eq!(
            value.coefficient.0,
            [
                0xffffffffffffffff,
                0xeeeb4be2e32a1fff,
                0x0ec96957d0ca52f2,
                0x2c37994e23322b6a,
            ]
        );
    }

    #[test]
    fn inexact_wide_root_cannot_use_padding_to_fit() {
        // sqrt(10^240 + 1)/2 exceeds 5*10^119 by less than 10^-120:
        // scale 38 cannot distinguish them.
        let input = [
            0x0000000000000001,
            0,
            0,
            0x1c41000000000000,
            0xec62ae576e174a27,
            0xb6a2fbddef2289aa,
            0x3366bdf217e1efe4,
            0xbfb82c3e37b48880,
            0xd4f4640819acde91,
            0x67566a0e35ff6a4e,
            0x782a3bca40dbb914,
            0xf5afc5d96b329b68,
            0x00000000266469bc,
        ];
        let value = run_ratio(
            &input,
            NonZeroU64::new(4).unwrap(),
            0,
            DecimalScale::new(38).unwrap(),
        );
        assert_eq!(value.err(), Some(FixedSqrtError::CoefficientOverflow));
    }

    #[test]
    fn half_even_ratio_root_uses_the_discarded_fraction() {
        let run = |num, den, exponent, scale| {
            run_ratio(
                &[num],
                NonZeroU64::new(den).unwrap(),
                exponent,
                DecimalScale::new(scale).unwrap(),
            )
            .unwrap()
        };
        for (a, b, exp, want) in [
            (25, 4, 0, 2),
            (25, 4, -2, 0),
            (225, 100, 0, 2),
            (625, 100, 0, 2),
        ] {
            assert_eq!(
                run(a, b, exp, 0).coefficient.0,
                [want, 0, 0, 0],
                "{a}/{b} exp {exp}"
            );
        }
        // Independent 360-digit Decimal sqrt of (num/den)*10^exponent.
        for (num, den, exponent, reference) in [
            (
                625000001,
                100,
                -6,
                "2.5000000019999999992000000006399999993600000007167999991398400010813439985942528018743295974509117475",
            ),
            (
                624999999,
                100,
                -6,
                "2.4999999979999999991999999993599999993599999992831999991398399989186559985942527981256703974509117404",
            ),
            (
                2601,
                8,
                0,
                "18.0312229202569618722215312336736505017633164110560879330026666593818391003918647453424410626774300523",
            ),
        ] {
            let root = run(num, den, exponent, 0);
            assert!(!root.negative);
            assert_stored_general(
                root,
                reference,
                0,
                &format!("sqrt(({num}/{den})*10^{exponent})"),
            );
        }
        assert_eq!(
            crate::test_support::decimal_parts(&run(1190, 1190, 74, 38)),
            ([1, 0, 0, 0], 37, false)
        );
    }
}
