// SPDX-License-Identifier: Apache-2.0

use crate::{
    Uint256,
    decimal_factors::{DecimalFactor, remove_factors},
    decimal_limb::scale_words,
    radix_carry::LimbOp,
};
use std::cmp::Ordering;

/// The three exact binary operations share one bounded coefficient kernel.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FixedExactOperation {
    Add,
    Subtract,
    Multiply,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct FixedExactDecimal {
    pub coefficient: Uint256,
    pub exponent: i64,
    pub negative: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FixedExactError {
    Unrepresentable,
}

use FixedExactError::Unrepresentable;
use FixedExactOperation::{Add, Multiply, Subtract};

type Scratch = [u64; 8];

fn scratch(Uint256([a, b, c, d]): Uint256) -> Scratch {
    [a, b, c, d, 0, 0, 0, 0]
}

impl FixedExactDecimal {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.coefficient == coefficient,
            out.exponent == if crate::magnitude(coefficient) == 0 { 0 } else { exponent },
            out.negative == (crate::magnitude(coefficient) != 0 && negative),
            (if out.negative { -crate::magnitude(out.coefficient) } else { crate::magnitude(out.coefficient) })
                == (if negative { -crate::magnitude(coefficient) } else { crate::magnitude(coefficient) }),
    ))]
    #[cfg_attr(verus_keep_ghost, allow(verus_impl_method_marker))]
    pub fn from_parts(coefficient: Uint256, exponent: i64, negative: bool) -> Self {
        let is_zero = coefficient.is_zero();
        Self {
            coefficient,
            exponent: if is_zero { 0 } else { exponent },
            negative: !is_zero && negative,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures
            (if out.negative { -crate::magnitude(out.coefficient) } else { crate::magnitude(out.coefficient) }) == value as int,
            out.exponent == 0,
            out.negative == (value < 0),
            (crate::magnitude(out.coefficient) == 0) <==> value == 0,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(verus_impl_method_marker))]
    pub fn from_i64(value: i64) -> Self {
        let wide = value as i128;
        let magnitude = if wide < 0 { -wide } else { wide };
        Self::from_parts(Uint256([magnitude as u64, 0, 0, 0]), 0, value < 0)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures
            crate::magnitude(out.coefficient) == value as int,
            out.exponent == 0,
            !out.negative,
            (crate::magnitude(out.coefficient) == 0) <==> value == 0,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(verus_impl_method_marker))]
    pub fn from_u64(value: u64) -> Self {
        Self::from_parts(Uint256([value, 0, 0, 0]), 0, false)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out <==> crate::magnitude(self.coefficient) == 0,
    ))]
    pub fn is_zero(&self) -> bool {
        self.coefficient.is_zero()
    }

    pub fn exponent(&self) -> i64 {
        self.exponent
    }

    pub fn negative(&self) -> bool {
        self.negative
    }

    pub fn coefficient_bit_len(&self) -> u128 {
        crate::payload::coefficient_width(&self.coefficient.0)
    }
}

pub(crate) fn normalize_fixed(
    original: Uint256,
    exp: i128,
    negative: bool,
) -> Result<FixedExactDecimal, FixedExactError> {
    normalize(scratch(original), exp, negative)
}

fn normalize(
    original: Scratch,
    exp: i128,
    negative: bool,
) -> Result<FixedExactDecimal, FixedExactError> {
    let mut words = original;
    let used = crate::payload::integer_words(&words);
    normalize_words(&mut words[..used], &mut [0; 8], exp, negative)
}

#[inline]
pub(crate) fn normalize_words<'a>(
    mut words: &'a mut [u64],
    mut scratch: &'a mut [u64],
    mut exponent: i128,
    negative: bool,
) -> Result<FixedExactDecimal, FixedExactError> {
    let max = i128::from(i64::MAX);
    while !words.is_empty() && exponent < max {
        let places = (max - exponent).min(i128::from(words[0].trailing_zeros().min(19)));
        if places == 0 {
            break;
        }
        let divisor = crate::decimal_limb::small_power10(places as u32);
        let mut remainder = crate::div_word::div_word(words, divisor, scratch);
        if remainder == 0 {
            let used = crate::payload::integer_words(&scratch[..words.len()]);
            core::mem::swap(&mut words, &mut scratch);
            words = &mut words[..used];
            exponent += places;
        } else {
            let mut places = 0;
            while remainder.is_multiple_of(10) {
                remainder /= 10;
                places += 1;
            }
            if places != 0 {
                let exact_remainder = crate::div_word::div_word_in_place(
                    words,
                    crate::decimal_limb::small_power10(places),
                );
                debug_assert_eq!(exact_remainder, 0);
                let used = crate::payload::integer_words(words);
                words = &mut words[..used];
                exponent += i128::from(places);
            }
            break;
        }
    }
    if words.len() > 4 {
        return Err(Unrepresentable);
    }
    let mut coefficient = Uint256([0; 4]);
    coefficient.0[..words.len()].copy_from_slice(words);
    if words.is_empty() {
        return Ok(FixedExactDecimal::from_parts(coefficient, 0, false));
    }
    if exponent > max {
        let distance = u64::try_from(exponent - max).map_err(|_| Unrepresentable)?;
        let (scaled, fits) = coefficient.scale(distance);
        return fits
            .then(|| FixedExactDecimal::from_parts(scaled, i64::MAX, negative))
            .ok_or(Unrepresentable);
    }
    Ok(FixedExactDecimal {
        coefficient,
        exponent: i64::try_from(exponent).map_err(|_| Unrepresentable)?,
        negative,
    })
}

impl FixedExactDecimal {
    /// Remove coefficient padding without exceeding the stored exponent range.
    /// Zero retains its exponent and sign.
    #[doc(hidden)]
    pub fn without_padding(self) -> Self {
        if self.coefficient.is_zero() {
            return self;
        }
        let (coefficient, removed) = remove_factors(
            self.coefficient,
            DecimalFactor::Ten,
            i64::MAX.abs_diff(self.exponent),
        );
        Self {
            coefficient,
            exponent: self.exponent + i64::from(removed),
            negative: self.negative,
        }
    }
}

fn exponent_without_padding(words: Uint256, exp: i128) -> (Uint256, i128) {
    let (coefficient, removed) = remove_factors(words, DecimalFactor::Ten, 255);
    (coefficient, exp + i128::from(removed))
}

// A gap through 77 means (2^256 - 1) * (10^77 + 1) < 2^512,
// so the aligned operands and their sum fit the scratch width exactly.

fn align(words: Uint256, gap: u32) -> Scratch {
    let mut out = scratch(words);
    let (_, carry) = scale_words(&mut out, 4, u64::from(gap));
    debug_assert_eq!(carry, 0);
    out
}

pub(crate) fn product_coefficient_words(a: Uint256, b: Uint256) -> Scratch {
    let al = crate::payload::integer_words(&a.0);
    let bl = crate::payload::integer_words(&b.0);
    let mut out = [0; 8];
    mul_active(&a.0[..al], &b.0[..bl], &mut out);
    out
}

/// Multiply two radix-2^64 prefixes into a zeroed destination covering
/// both input widths. The caller owns allocation and result trimming.
pub(crate) fn mul_active(a: &[u64], b: &[u64], out: &mut [u64]) {
    for (i, &y) in b.iter().enumerate() {
        let (words, rest) = out[i..].split_at_mut(a.len());
        let mut carry = 0;
        for (word, &x) in words.iter_mut().zip(a) {
            (*word, carry) = x.carrying_mul_add(y, carry, *word);
        }
        debug_assert_eq!(rest[0], 0);
        rest[0] = carry;
    }
}

fn combine(a: Scratch, b: Scratch, op: LimbOp) -> Scratch {
    let (value, propagated) = crate::radix_carry::combine(a, b, op);
    debug_assert!(!propagated);
    value
}

/// Whether two nonzero decimal bands force a wider-than-storable exact sum.
///
/// The lower coefficient magnitude must be less than half of
/// 10^lower_magnitude_bound; it has at most maximum_padding trailing
/// decimal zeros. The upper band starts gap places above it. It cannot
/// cancel the lower band's last nonzero place, and subtracting the
/// lower magnitude leaves at least half of the upper unit. After
/// removing any exact decimal padding, this is at least 10^78 / 2,
/// greater than every 256-bit coefficient.
#[doc(hidden)]
pub fn separated_exact_sum_cannot_fit(
    gap: u128,
    lower_magnitude_bound: u128,
    maximum_padding: u128,
) -> bool {
    gap >= lower_magnitude_bound && gap >= maximum_padding.saturating_add(78)
}

/// The lower operand is an already canonical nonzero 256-bit coefficient.
#[doc(hidden)]
pub fn separated_fixed_sum_cannot_fit(gap: u128) -> bool {
    separated_exact_sum_cannot_fit(gap, 78, 0)
}

fn nonzero_sum(
    mut a: Uint256,
    mut ae: i128,
    an: bool,
    mut b: Uint256,
    mut be: i128,
    bn: bool,
) -> Result<FixedExactDecimal, FixedExactError> {
    if separated_fixed_sum_cannot_fit((ae - be).unsigned_abs()) {
        (a, ae) = exponent_without_padding(a, ae);
        (b, be) = exponent_without_padding(b, be);
        // The low operand is now indivisible by ten. The exact sum is
        // indivisible too, and even subtraction of the largest possible
        // low coefficient cannot make 10^78 fit four words.
        if separated_fixed_sum_cannot_fit((ae - be).unsigned_abs()) {
            return Err(Unrepresentable);
        }
    }

    let exp = ae.min(be);

    let a = align(a, (ae - exp) as u32);
    let b = align(b, (be - exp) as u32);
    if an == bn {
        normalize(combine(a, b, LimbOp::Add), exp, an)
    } else {
        match crate::payload::compare_equal_width(&a, &b) {
            Ordering::Equal => Ok(FixedExactDecimal::from_parts(Uint256([0; 4]), 0, false)),
            Ordering::Greater => normalize(combine(a, b, LimbOp::Subtract), exp, an),
            Ordering::Less => normalize(combine(b, a, LimbOp::Subtract), exp, bn),
        }
    }
}

fn multiply_exact(
    a: FixedExactDecimal,
    b: FixedExactDecimal,
) -> Result<FixedExactDecimal, FixedExactError> {
    normalize(
        product_coefficient_words(a.coefficient, b.coefficient),
        i128::from(a.exponent) + i128::from(b.exponent),
        a.negative != b.negative,
    )
}

/// Computes a single exact sum, difference or product without rounding.
/// Eight words suffice for all possibly representable nonzero outcomes;
/// the result uses one exact storage policy at either exponent boundary.
#[doc(hidden)]
pub fn fixed_decimal_arithmetic(
    op: FixedExactOperation,
    a: FixedExactDecimal,
    b: FixedExactDecimal,
) -> Result<FixedExactDecimal, FixedExactError> {
    let (an, bn) = (a.negative, b.negative != (op == Subtract));
    match (op, a.coefficient.is_zero(), b.coefficient.is_zero()) {
        (Add | Subtract, true, true) | (Multiply, true, _) | (Multiply, _, true) => {
            Ok(FixedExactDecimal::from_parts(Uint256([0; 4]), 0, false))
        }
        (Add | Subtract, false, true) => normalize_fixed(a.coefficient, i128::from(a.exponent), an),
        (Add | Subtract, true, false) => normalize_fixed(b.coefficient, i128::from(b.exponent), bn),
        (Add | Subtract, false, false) => nonzero_sum(
            a.coefficient,
            a.exponent.into(),
            an,
            b.coefficient,
            b.exponent.into(),
            bn,
        ),
        (Multiply, false, false) => multiply_exact(a, b),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn input(words: [u64; 4], exponent: i64, negative: bool) -> FixedExactDecimal {
        FixedExactDecimal {
            coefficient: Uint256(words),
            exponent,
            negative,
        }
    }

    fn run(
        op: u8,
        a: &FixedExactDecimal,
        b: &FixedExactDecimal,
    ) -> Result<FixedExactDecimal, FixedExactError> {
        let op = match op {
            b'+' => Add,
            b'-' => Subtract,
            b'*' => Multiply,
            _ => panic!("test operation"),
        };
        fixed_decimal_arithmetic(op, *a, *b)
    }

    fn scalar(x: u128) -> [u64; 4] {
        [x as u64, (x >> 64) as u64, 0, 0]
    }

    fn check(actual: FixedExactDecimal, words: [u64; 4], exp: i64, neg: bool) {
        assert_eq!(
            (actual.coefficient.0, actual.exponent, actual.negative),
            (words, exp, neg)
        );
    }

    #[test]
    fn exact_product_reaches_both_storage_exponent_edges() {
        let tenth = input(scalar(1), -1, false);
        let raw = input(scalar(10), i64::MIN, false);
        let canonical = input(scalar(1), i64::MIN + 1, false);
        for a in [raw, canonical] {
            check(run(b'*', &a, &tenth).unwrap(), scalar(1), i64::MIN, false);
        }
        let plain_max = input(scalar(1), i64::MAX, false);
        let ten = input(scalar(1), 1, false);
        check(
            run(b'*', &plain_max, &ten).unwrap(),
            scalar(10),
            i64::MAX,
            false,
        );
        let two = input(scalar(2), i64::MIN, false);
        let half = input(scalar(5), -1, false);
        check(run(b'*', &two, &half).unwrap(), scalar(1), i64::MIN, false);
    }

    #[test]
    fn decimal_padding_removal_preserves_zero_and_stops_at_the_exponent_limit() {
        check(
            input([0; 4], -17, true).without_padding(),
            [0; 4],
            -17,
            true,
        );
        check(
            input(scalar(12_300), i64::MAX - 1, true).without_padding(),
            scalar(1_230),
            i64::MAX,
            true,
        );
        check(
            input(scalar(12_300), i64::MAX, false).without_padding(),
            scalar(12_300),
            i64::MAX,
            false,
        );
        check(
            input(scalar(12_300), i64::MIN, false).without_padding(),
            scalar(123),
            i64::MIN + 2,
            false,
        );

        // Little-endian base-2^64 decomposition of 10^77.
        let ten_to_77 = [
            0,
            0xaa98_7b6e_6fd2_a000,
            0x49ef_0eb7_13f3_9ebe,
            0xdd15_fe86_affa_d912,
        ];
        check(
            input(ten_to_77, -77, false).without_padding(),
            scalar(1),
            0,
            false,
        );
        assert_eq!(
            exponent_without_padding(Uint256(ten_to_77), i128::from(i64::MAX)),
            (Uint256(scalar(1)), i128::from(i64::MAX) + 77)
        );
    }

    #[test]
    fn fixed_normalization_matches_independent_signed_integer_grid() {
        let vals = [0, 1, 10, (1 << 51) - 1, 1 << 51];
        for a in vals {
            for b in vals {
                for ae in [-6, -1, 0, 1, 6] {
                    for be in [-6, -1, 0, 1, 6] {
                        for (an, bn) in [(false, false), (false, true), (true, false), (true, true)]
                        {
                            let exp = if a == 0 || b == 0 {
                                0.min(if a == 0 { be } else { ae })
                            } else {
                                ae.min(be)
                            };
                            let x = a as i128 * if an { -1 } else { 1 };
                            let y = b as i128 * if bn { -1 } else { 1 };
                            let v = input(scalar(a), ae, an);
                            let w = input(scalar(b), be, bn);
                            for op in *b"+-*" {
                                let (want, exp) = if op == b'*' {
                                    (x * y, ae + be)
                                } else {
                                    let x = if x == 0 {
                                        0
                                    } else {
                                        x * 10_i128.pow((ae - exp) as u32)
                                    };
                                    let y = if y == 0 {
                                        0
                                    } else {
                                        y * 10_i128.pow((be - exp) as u32)
                                    };
                                    (if op == b'+' { x + y } else { x - y }, exp)
                                };
                                let actual = run(op, &v, &w).unwrap();
                                assert_eq!(actual.negative, want < 0);
                                let [lo, hi, 0, 0] = actual.coefficient.0 else {
                                    panic!("integer-grid result must fit u128");
                                };
                                let coefficient = (u128::from(hi) << 64) | u128::from(lo);
                                if want == 0 {
                                    assert_eq!(coefficient, 0);
                                    continue;
                                }
                                let common = actual.exponent.min(exp);
                                assert_eq!(
                                    coefficient * 10_u128.pow((actual.exponent - common) as u32),
                                    want.unsigned_abs() * 10_u128.pow((exp - common) as u32),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    const TEN77: [u64; 4] = [
        0,
        0xaa987b6e6fd2a000,
        0x49ef0eb713f39ebe,
        0xdd15fe86affad912,
    ];
    // (2^256 + 4) / 10; decimal divisor chosen so 10 * B is four over radix.
    const RADIX_CEIL_TENTH: [u64; 4] = [
        0x999999999999999a,
        0x9999999999999999,
        0x9999999999999999,
        0x1999999999999999,
    ];

    // The exact canonical coefficient determines whether the result fits.
    // Check the numeric domain of each integer input independently.
    #[test]
    fn exact_alignment_can_cancel_a_widened_operand_or_all_digits() {
        let max = input([u64::MAX; 4], 0, false);
        let above_radix = input(RADIX_CEIL_TENTH, 1, false);
        check(run(b'-', &above_radix, &max).unwrap(), scalar(5), 0, false);
        check(run(b'-', &max, &above_radix).unwrap(), scalar(5), 0, true);
        let one_high = input(scalar(1), 78, false);
        let ten77 = input(TEN77, 0, false);
        check(run(b'-', &one_high, &ten77).unwrap(), scalar(9), 77, false);
        let equal = input(TEN77, 1, false);
        check(run(b'-', &one_high, &equal).unwrap(), [0; 4], 0, false);
        check(
            run(b'-', &input([0; 4], 0, false), &one_high).unwrap(),
            scalar(1),
            78,
            true,
        );
        let add_five = input(scalar(5), 0, false);
        check(
            run(b'+', &max, &add_five).unwrap(),
            RADIX_CEIL_TENTH,
            1,
            false,
        );
        // (2^256−1)+6 = 2^256+5, ending in 1.
        assert!(matches!(
            run(b'+', &max, &input(scalar(6), 0, false)),
            Err(Unrepresentable)
        ));
    }

    // (2^256−1)^2 exceeds 256 bits and ends in 5, so division by 10
    // cannot make it fit exactly.
    #[test]
    fn multiplication_preserves_exact_value_when_reducing_storage() {
        let ten38 = input(scalar(10_u128.pow(38)), 0, true);
        let ten40 = input([0xb9f5610000000000, 0x6329f1c35ca4bfab, 0x1d, 0], 0, false);
        check(run(b'*', &ten38, &ten40).unwrap(), scalar(1), 78, true);
        let ten76 = input(
            [
                0,
                0x7775a5f171951000,
                0x0764b4abe8652979,
                0x161bcca7119915b5,
            ],
            0,
            false,
        );
        check(
            run(b'*', &ten76, &input(scalar(10), 0, false)).unwrap(),
            scalar(1),
            77,
            false,
        );

        // 2^200 * 5^40 = 2^160 * 10^40, exactly.
        let two200 = input([0, 0, 0, 256], 0, false);
        let five40 = input(scalar(5_u128.pow(40)), 0, false);
        check(
            run(b'*', &two200, &five40).unwrap(),
            [0, 0, 1 << 32, 0],
            40,
            false,
        );
        let max = input([u64::MAX; 4], 0, false);
        assert!(matches!(run(b'*', &max, &max), Err(Unrepresentable)));
    }

    // For all three operations, only the width of the normalized exact result counts.
    #[test]
    fn all_operations_share_one_wide_result_policy() {
        // x=10(2^128+3), y=2^128+5. These expectations follow by
        // expanding the indicated sums and products over radix 2^64.
        let x = input([3, 0, 1, 0], 1, false);
        let y = input([5, 0, 1, 0], 0, false);
        let minus_x = input(x.coefficient.0, x.exponent, true);
        let z = input([11, 0, 0, 0], -3, true);
        check(
            fixed_decimal_arithmetic(Add, x, y).unwrap(),
            [35, 0, 11, 0],
            0,
            false,
        );
        check(
            fixed_decimal_arithmetic(Add, y, minus_x).unwrap(),
            [25, 0, 9, 0],
            0,
            true,
        );
        check(
            fixed_decimal_arithmetic(Subtract, y, x).unwrap(),
            [25, 0, 9, 0],
            0,
            true,
        );
        check(
            fixed_decimal_arithmetic(Multiply, x, z).unwrap(),
            [33, 0, 11, 0],
            -2,
            true,
        );
        // After removing the factor ten from x, the product of the
        // two odd coefficients exceeds 2^256 and is 9×1 ≡ 9 mod 10.
        assert!(matches!(
            fixed_decimal_arithmetic(Multiply, x, y),
            Err(Unrepresentable)
        ));
    }

    #[test]
    fn arithmetic_results_use_one_exact_storage_policy() {
        let x = input(scalar(120), -2, false);
        let zero = input([0; 4], 0, false);
        let one = input(scalar(100), -2, false);
        // All three operations have the exact value 12/10. No input
        // padding decides which storage representation the result uses.
        for (op, other) in [(Add, zero), (Subtract, zero), (Multiply, one)] {
            check(
                fixed_decimal_arithmetic(op, x, other).unwrap(),
                scalar(12),
                -1,
                false,
            );
        }

        let one = input(scalar(1), 0, false);
        for (raw, expected) in [
            (
                input(scalar(10), i64::MAX, false),
                input(scalar(10), i64::MAX, false),
            ),
            (
                input(scalar(100), i64::MAX - 1, false),
                input(scalar(10), i64::MAX, false),
            ),
            (
                input(scalar(1), i64::MIN, true),
                input(scalar(1), i64::MIN, true),
            ),
            (
                input(scalar(10), i64::MIN, true),
                input(scalar(1), i64::MIN + 1, true),
            ),
        ] {
            for (op, other) in [(Add, zero), (Subtract, zero), (Multiply, one)] {
                check(
                    fixed_decimal_arithmetic(op, raw, other).unwrap(),
                    expected.coefficient.0,
                    expected.exponent,
                    expected.negative,
                );
            }
        }
    }

    #[test]
    fn unrepresentable_exact_results_have_one_failure() {
        let high = input(scalar(1), i64::MAX, false);
        // Storing 10^78 times the coefficient at MAX
        // requires more than 256 bits, even with maximal headroom.
        let positive = input(scalar(1), 78, false);
        let low = input(scalar(1), i64::MIN, false);
        assert!(matches!(run(b'*', &high, &positive), Err(Unrepresentable)));
        // An extra negative exponent place cannot be stored
        // for this nonzero exact result, just as an overwide coefficient
        // cannot be stored. Neither direction permits silent rounding.
        let tenth = input(scalar(1), -1, false);
        assert!(matches!(run(b'*', &low, &tenth), Err(Unrepresentable)));
        // The aligned sum coefficient is 10^(MAX−MIN)+1,
        // wider than four words and with no trailing zero.
        assert!(matches!(run(b'+', &high, &low), Err(Unrepresentable)));
        // 10^78−(2^256−1) > 2^256 and ends in 5, so it cannot be reduced.
        assert!(matches!(
            run(
                b'-',
                &input(scalar(1), 78, false),
                &input([u64::MAX; 4], 0, false)
            ),
            Err(Unrepresentable)
        ));
        check(
            run(b'*', &high, &input([0; 4], 0, true)).unwrap(),
            [0; 4],
            0,
            false,
        );
    }
}

#[cfg(test)]
mod storage_tests {
    use super::*;

    #[test]
    fn values_preserve_full_exponents_and_sign() {
        for (limbs, exponent) in [([17, u64::MAX, 0, 0], i64::MIN), ([17, 0, 1, 0], i64::MAX)] {
            let value = FixedExactDecimal::from_parts(Uint256(limbs), exponent, true);
            let copy = value;
            assert!(copy.negative());
            assert_eq!(copy.exponent(), exponent);
            assert_eq!(copy.coefficient.0, limbs);
        }
        let zero = FixedExactDecimal::from_parts(Uint256([0; 4]), i64::MAX, true);
        assert!(zero.is_zero());
        assert_eq!(zero.exponent(), 0);
        assert!(!zero.negative());
    }

    #[test]
    fn integer_construction_preserves_extreme_values() {
        let signed = FixedExactDecimal::from_i64(i64::MIN);
        assert_eq!(signed.coefficient.0, [1u64 << 63, 0, 0, 0]);
        assert_eq!((signed.exponent(), signed.negative()), (0, true));
        let unsigned = FixedExactDecimal::from_u64(u64::MAX);
        assert_eq!(unsigned.coefficient.0, [u64::MAX, 0, 0, 0]);
        assert_eq!((unsigned.exponent(), unsigned.negative()), (0, false));
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn limb_radix() -> int {
        18446744073709551616int
    }

    pub open spec fn limb_weight(power: nat) -> int
        decreases power,
    {
        if power == 0 { 1 } else { limb_radix() * limb_weight((power - 1) as nat) }
    }

    pub open spec fn limb_value(words: Seq<int>) -> int
        decreases words.len(),
    {
        if words.len() == 0 { 0 }
        else { words[0] + limb_radix() * limb_value(words.drop_first()) }
    }

    pub proof fn append_limb_values(left: Seq<int>, right: Seq<int>)
        ensures limb_value(left + right) == limb_value(left) + limb_weight(left.len()) * limb_value(right),
        decreases left.len(),
    {
        if left.len() == 0 {
            assert((left + right) =~= right);
        } else {
            let tail = left.drop_first();
            assert((left + right).drop_first() =~= tail + right);
            append_limb_values(tail, right);
            assert(limb_weight(left.len()) == limb_radix() * limb_weight(tail.len()));
            assert(limb_radix() * (limb_weight(tail.len()) * limb_value(right)) ==
                (limb_radix() * limb_weight(tail.len())) * limb_value(right)) by(nonlinear_arith);
        }
    }

    pub proof fn singleton_limb_value(x: int)
        ensures limb_value(seq![x]) == x,
    {
        let xs = seq![x];
        assert(xs.len() == 1 && xs[0] == x);
        assert(xs.drop_first() =~= Seq::<int>::empty());
        reveal_with_fuel(limb_value, 2);
    }

    pub proof fn row_digits(a: Seq<int>, word: Seq<int>, low: Seq<int>, carry: Seq<int>, y: int)
        requires
            word.len() == a.len(), low.len() == a.len(), carry.len() == a.len() + 1,
            forall |i: int| 0 <= i < a.len() ==>
                (#[trigger] a[i]) * y + carry[i] + word[i] == low[i] + limb_radix() * carry[i+1],
        ensures limb_value(low) + limb_weight(a.len()) * carry[a.len() as int]
            == limb_value(word) + limb_value(a) * y + carry[0],
        decreases a.len(),
    {
        if a.len() > 0 {
            let a1 = a.drop_first();
            let w1 = word.drop_first();
            let l1 = low.drop_first();
            let c1 = carry.drop_first();
            assert forall |i: int| 0 <= i < a1.len() implies
                (#[trigger] a1[i]) * y + c1[i] + w1[i] == l1[i] + limb_radix() * c1[i+1] by {
                assert(a[i+1] * y + carry[i+1] + word[i+1] == low[i+1] + limb_radix() * carry[i+2]);
            }
            row_digits(a1, w1, l1, c1, y);
            assert(c1[a1.len() as int] == carry[a.len() as int]);
            assert(a[0] * y + carry[0] + word[0] == low[0] + limb_radix() * carry[1]);
            assert(limb_weight(a.len()) == limb_radix() * limb_weight(a1.len()));
            assert(limb_value(a) == a[0] + limb_radix() * limb_value(a1));
            assert(limb_value(low) == low[0] + limb_radix() * limb_value(l1));
            assert(limb_value(word) == word[0] + limb_radix() * limb_value(w1));
            let r = limb_radix();
            let x = a[0];
            let tail = limb_value(a1);
            let weight = limb_weight(a1.len());
            let final_carry = carry[a.len() as int];
            assert((x + r * tail) * y == x*y + r * (tail*y)) by(nonlinear_arith);
            assert((r * weight) * final_carry == r * (weight * final_carry)) by(nonlinear_arith);

        }
    }

    pub proof fn row_update(
        a: Seq<int>, y: int, prefix: Seq<int>, word: Seq<int>, low: Seq<int>,
        carry: Seq<int>, suffix: Seq<int>,
    )
        requires
            word.len() == a.len(), low.len() == a.len(), carry.len() == a.len() + 1,
            carry[0] == 0,
            forall |i: int| 0 <= i < a.len() ==>
                (#[trigger] a[i]) * y + carry[i] + word[i] == low[i] + limb_radix() * carry[i+1],
        ensures
            limb_value(prefix + ((low + seq![carry[a.len() as int]]) + suffix)) ==
            limb_value(prefix + ((word + seq![0int]) + suffix)) + limb_weight(prefix.len()) * (limb_value(a) * y),
    {
        let high = seq![carry[a.len() as int]];
        let zero = seq![0int];
        row_digits(a, word, low, carry, y);
        append_limb_values(low, high);
        append_limb_values(word, zero);
        append_limb_values(low + high, suffix);
        append_limb_values(word + zero, suffix);
        append_limb_values(prefix, (low + high) + suffix);
        append_limb_values(prefix, (word + zero) + suffix);
        singleton_limb_value(carry[a.len() as int]);
        singleton_limb_value(0);
        assert((low + high).len() == (word + zero).len());
        assert(limb_value((low + high) + suffix) == limb_value((word + zero) + suffix) + limb_value(a) * y);
        let before = limb_value((word + zero) + suffix);
        let delta = limb_value(a) * y;
        let w = limb_weight(prefix.len());
        assert(w * (before + delta) == w * before + w * delta) by(nonlinear_arith);

    }

    pub proof fn compose_rows(a: Seq<int>, b: Seq<int>, rows: Seq<int>)
        requires
            rows.len() == b.len() + 1, rows[0] == 0,
            forall |j: int| 0 <= j < b.len() ==>
                #[trigger] rows[j+1] == rows[j] + limb_weight(j as nat) * (limb_value(a) * b[j]),
        ensures rows[b.len() as int] == limb_value(a) * limb_value(b),
        decreases b.len(),
    {
        if b.len() > 0 {
            let leading = b.drop_last();
            let prior = rows.drop_last();
            let j = leading.len() as int;
            assert forall |i: int| 0 <= i < leading.len() implies
                #[trigger] prior[i+1] == prior[i] + limb_weight(i as nat) * (limb_value(a) * leading[i]) by {
                assert(rows[i+1] == rows[i] + limb_weight(i as nat) * (limb_value(a) * b[i]));
            }
            compose_rows(a, leading, prior);
            assert((leading + seq![b[j]]) =~= b);
            append_limb_values(leading, seq![b[j]]);
            singleton_limb_value(b[j]);
            let left = limb_value(a);
            let before = limb_value(leading);
            let w = limb_weight(leading.len());
            let digit = b[j];
            assert(left * (before + w * digit) == left*before + w*(left*digit)) by(nonlinear_arith);
            assert(rows[j+1] == rows[j] + limb_weight(j as nat) * (limb_value(a) * b[j]));
        }
    }
    pub proof fn zero_limb_value(words: Seq<int>)
        requires forall |i: int| 0 <= i < words.len() ==> #[trigger] words[i] == 0,
        ensures limb_value(words) == 0,
        decreases words.len(),
    {
        if words.len() > 0 {
            let tail = words.drop_first();
            assert forall |i: int| 0 <= i < tail.len() implies #[trigger] tail[i] == 0 by {
                assert(words[i + 1] == 0);
            }
            zero_limb_value(tail);
            assert(words[0] == 0);
        }
    }

    pub open spec fn row_matches(
        a: Seq<int>, y: int, j: int, before: Seq<int>, after: Seq<int>, c: Seq<int>,
    ) -> bool
    {
        let end = j + a.len() as int;
        let prefix = before.subrange(0, j);
        let word = before.subrange(j, end);
        let low = after.subrange(j, end);
        let suffix = before.subrange(end + 1, 8);
        &&& 0 <= j && end < 8
        &&& before.len() == 8 && after.len() == 8
        &&& c.len() == a.len() + 1 && c[0] == 0
        &&& before == prefix + ((word + seq![0int]) + suffix)
        &&& after == prefix + ((low + seq![c[a.len() as int]]) + suffix)
        &&& forall |i: int| 0 <= i < a.len() ==>
            (#[trigger] a[i]) * y + c[i] + word[i] == low[i] + limb_radix() * c[i+1]
    }

    pub proof fn row_trace_matches_product(
        a: Seq<int>, b: Seq<int>, snapshots: Seq<Seq<int>>, carries: Seq<Seq<int>>,
    )
        requires
            a.len() <= 4, b.len() <= 4,
            snapshots.len() == b.len() + 1, carries.len() == b.len(),
            snapshots[0].len() == 8,
            forall |i: int| 0 <= i < 8 ==> #[trigger] snapshots[0][i] == 0,
            forall |j: int| 0 <= j < b.len() ==>
                row_matches(a, b[j], j, snapshots[j], snapshots[j+1], #[trigger] carries[j]),
        ensures limb_value(snapshots[b.len() as int]) == limb_value(a) * limb_value(b),
    {
        zero_limb_value(snapshots[0]);
        let values = Seq::new(snapshots.len(), |i: int| limb_value(snapshots[i]));
        assert forall |j: int| 0 <= j < b.len() implies
            #[trigger] values[j+1] == values[j] + limb_weight(j as nat) * (limb_value(a) * b[j]) by {
            let before = snapshots[j];
            let after = snapshots[j+1];
            let c = carries[j];
            assert(row_matches(a, b[j], j, before, after, c));
            let end = j + a.len() as int;
            let prefix = before.subrange(0, j);
            let word = before.subrange(j, end);
            let low = after.subrange(j, end);
            let suffix = before.subrange(end + 1, 8);
            row_update(a, b[j], prefix, word, low, c, suffix);
            assert(prefix.len() == j);
        }
        compose_rows(a, b, values);
    }

}

#[cfg(kani)]
mod normalization_checks;

#[cfg(kani)]
mod upper_exponent_checks;
