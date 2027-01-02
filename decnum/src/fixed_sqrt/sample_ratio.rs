// SPDX-License-Identifier: Apache-2.0

use super::{FixedSqrtError, compare, restoring_root_into, store_scaled_root};
use crate::{
    DecimalScale,
    decimal_discard::discard,
    fixed_division::{
        mean_quotient::{append_stream_digit, decimal_digit_words, divide_and_trim},
        restoring_limb_div_rem,
    },
    fixed_exact::FixedExactDecimal,
};
use core::{
    cmp::Ordering,
    num::{NonZeroU64, NonZeroU128},
};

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
    Scaled(ScaleDirection),
}

#[derive(Clone, Copy)]
enum ScaleDirection {
    Down(i128),
    Up(i128),
}

fn ratio_scaling(words: &[u64], exponent: i128, scale: DecimalScale) -> RatioScaling {
    let shift = exponent + 2 * i128::from(scale.get());
    if shift < -(words.len() as i128 * 20 + 2) {
        RatioScaling::RoundedZero
    } else if shift < 0 {
        RatioScaling::Scaled(ScaleDirection::Down(-shift))
    } else {
        RatioScaling::Scaled(ScaleDirection::Up(shift))
    }
}

struct PreparedRadicand {
    input: Vec<u64>,
    remainder: u128,
    discarded: u64,
    sticky: bool,
}

fn ratio_words(value: u128) -> [u64; 2] {
    [value as u64, (value >> 64) as u64]
}

fn divide_ratio(words: &mut Vec<u64>, divisor: NonZeroU128) -> u128 {
    let [low, high] = ratio_words(divisor.get());
    if high == 0 {
        return u128::from(divide_and_trim(
            words,
            NonZeroU64::new(low).expect("positive divisor"),
        ));
    }
    let mut remainder = [0, 0];
    for word in words.iter_mut().rev() {
        let ([digit, _, _], rest) =
            restoring_limb_div_rem([*word, remainder[0], remainder[1]], [low, high]);
        *word = digit;
        remainder = rest;
    }
    words.truncate(crate::payload::integer_words(words));
    u128::from(remainder[0]) | (u128::from(remainder[1]) << 64)
}

fn scale_fraction(value: u128, multiplier: u64, offset: u64) -> [u64; 3] {
    let mut words = ratio_words(value);
    let carry = crate::radix_carry::multiply_add(&mut words, multiplier, offset);
    [words[0], words[1], carry]
}

fn ratio_digit(remainder: u128, divisor: u128) -> (u64, u128) {
    if divisor <= u128::from(u64::MAX) {
        let (digit, rest) = decimal_digit_words(remainder as u64, divisor);
        return (digit, u128::from(rest));
    }
    let ([digit, _, _], [low, high]) =
        restoring_limb_div_rem(scale_fraction(remainder, 10, 0), ratio_words(divisor));
    (digit, u128::from(low) | (u128::from(high) << 64))
}

fn prepare_radicand(
    words: &[u64],
    denominator: NonZeroU128,
    grid: ScaleDirection,
) -> PreparedRadicand {
    let (mut input, discarded, sticky, places) = match grid {
        ScaleDirection::Down(places) => {
            let mut coefficient = words.to_vec();
            let dropped = discard(&mut coefficient, places as u128);
            coefficient.truncate(dropped.used);
            (coefficient, dropped.leading_two, dropped.sticky, 0)
        }
        ScaleDirection::Up(places) => {
            let appended = ((places + 18) / 19) as usize;
            (
                workspace(words, words.len() + appended + 1),
                0,
                false,
                places,
            )
        }
    };
    let mut remainder = divide_ratio(&mut input, denominator);
    let divisor = denominator.get();
    for _ in 0..places {
        let (digit, rest) = ratio_digit(remainder, divisor);
        append_stream_digit(&mut input, digit);
        remainder = rest;
    }
    PreparedRadicand {
        input,
        remainder,
        discarded,
        sticky,
    }
}

/// Round sqrt(words * 10^exponent / denominator); compare the
/// discarded fraction with the midpoint exactly. For a nonzero numerator
/// `exponent` is at most 152, twice the 76 digits of a stored value.
pub fn sample_ratio(
    words: &[u64],
    denominator: NonZeroU128,
    exponent: i128,
    scale: DecimalScale,
) -> Result<FixedExactDecimal, FixedSqrtError> {
    let significant_words = crate::payload::integer_words(words);
    if significant_words == 0 {
        return Ok(FixedExactDecimal::from_u64(0));
    }
    debug_assert!(exponent <= 152);

    let grid = match ratio_scaling(words, exponent, scale) {
        RatioScaling::RoundedZero => return Ok(FixedExactDecimal::from_u64(0)),
        RatioScaling::Scaled(grid) => grid,
    };
    let PreparedRadicand {
        input,
        remainder,
        discarded,
        sticky,
    } = prepare_radicand(&words[..significant_words], denominator, grid);
    let stored_exponent = -i128::from(scale.get());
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
    if exact {
        return store_scaled_root(scratch, root_len, stored_exponent);
    }
    trial[..root_len].copy_from_slice(root);
    trial[root_len] = 0;
    let midpoint = match compare(integer_remainder, trial) {
        Ordering::Equal => {
            let compare = compare(
                &scale_fraction(remainder, 400, 4 * discarded),
                &scale_fraction(denominator.get(), 100, 0),
            );
            if compare == Ordering::Equal && sticky {
                Ordering::Greater
            } else {
                compare
            }
        }
        order => order,
    };
    let up =
        crate::round::half_even_increment(midpoint.is_gt(), midpoint.is_eq(), root[0] & 1 != 0);
    if !crate::round::automatic_coefficient_fits(root, up) {
        return Err(FixedSqrtError::CoefficientOverflow);
    }
    if up {
        crate::radix_carry::add_one(root);
    }
    store_scaled_root(scratch, root_len, stored_exponent)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_stored_general;

    fn run_ratio(
        words: &[u64],
        denominator: NonZeroU128,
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
                NonZeroU128::MIN,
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
            run_ratio(&words, NonZeroU128::MIN, 0, DecimalScale::new(0).unwrap()),
            Err(FixedSqrtError::CoefficientOverflow)
        ));
    }

    #[test]
    fn decimal_upshift_matches_independent_wide_rational_quotients() {
        // Compute the exact quotient independently in radix 256:
        // expand N to N*10^j first, then divide it by d.
        fn quotient(mut bytes: Vec<u8>, denominator: u128) -> (Vec<u8>, u128) {
            let mut remainder = 0u128;
            for byte in bytes.iter_mut().rev() {
                let current = remainder * 256 + u128::from(*byte);
                *byte = (current / denominator) as u8;
                remainder = current % denominator;
            }
            while bytes.last() == Some(&0) {
                bytes.pop();
            }
            (bytes, remainder)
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
            for divisor in [
                NonZeroU128::MIN,
                NonZeroU128::new(u128::from(u64::MAX)).unwrap(),
            ] {
                let mut numerator = vec![u8::MAX; width * 8];
                for _ in 0..places {
                    scale_ten(&mut numerator);
                }
                let (expected, remainder) = quotient(numerator, divisor.get());
                let direction = ScaleDirection::Up(places);
                let actual = prepare_radicand(&words, divisor, direction);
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
            NonZeroU128::new(7).unwrap(),
            ScaleDirection::Down(1340),
        );
        assert!(scaled.input.is_empty());
        assert_eq!((scaled.remainder, scaled.discarded), (0, 0));
        assert!(scaled.sticky);
    }

    #[test]
    fn supplied_padded_root_tick_and_exact_ratio_store_one() {
        let exact = run_ratio(&[1], NonZeroU128::MIN, 0, DecimalScale::new(1).unwrap()).unwrap();
        let stored = store_scaled_root(vec![10, 0, 0, 0], 2, -1).unwrap();
        assert_eq!(
            crate::test_support::decimal_parts(&exact),
            ([1, 0, 0, 0], 0, false)
        );
        assert_eq!(
            crate::test_support::decimal_parts(&stored),
            ([1, 0, 0, 0], 0, false)
        );
    }

    #[test]
    fn exact_fraction_keeps_or_rounds_its_decimal_root() {
        // (3/4)^2 = 9/16.
        for (scale, expected) in [(38, ([75, 0, 0, 0], -2)), (1, ([8, 0, 0, 0], -1))] {
            let root = run_ratio(
                &[9],
                NonZeroU128::new(16).unwrap(),
                0,
                DecimalScale::new(scale).unwrap(),
            )
            .unwrap();
            assert_eq!(
                crate::test_support::decimal_parts(&root),
                (expected.0, expected.1, false)
            );
        }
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
            NonZeroU128::new(4).unwrap(),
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
                NonZeroU128::new(den).unwrap(),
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

#[cfg(test)]
#[test]
fn sample_ratio_rounds_with_a_two_word_denominator() {
    // sqrt((9 * 2^125) / 2^127) = 1.5 exactly. A unit below
    // this numerator is below the half-even boundary.
    let divisor = NonZeroU128::new(1 << 127).unwrap();
    let scale = DecimalScale::new(0).unwrap();
    for (words, expected) in [([0, 1 << 61, 1], 2), ([u64::MAX, (1 << 61) - 1, 1], 1)] {
        let result = sample_ratio(&words, divisor, 0, scale).unwrap();
        assert_eq!(result.coefficient.0, [expected, 0, 0, 0]);
        assert_eq!(result.exponent, 0);
        assert!(!result.negative);
    }
    let result = sample_ratio(&[0, 1 << 61, 1], divisor, 0, DecimalScale::new(1).unwrap()).unwrap();
    assert_eq!(result.coefficient.0, [15, 0, 0, 0]);
    assert_eq!(result.exponent, -1);
}
