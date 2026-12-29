// SPDX-License-Identifier: Apache-2.0
//! Exact floor modulo over the stored decimal coefficients. Exponent gaps
//! are never materialized as unbounded coefficients or iterated linearly.

use crate::{
    Uint256,
    decimal_factors::{strip_u64_trailing_zeros, strip_u128_trailing_zeros},
    decimal_limb::{MAX_POWER10_SHIFT, power10_u128, scaled_bit_bound, small_power10},
    fixed_division::{DivisorAlignment, NonzeroDivisor, fixed_limb_div_rem},
    fixed_exact::{
        ExactDecimal, ExactDecimalRef,
        normalized::{Coefficient, Width, normalize},
        product_coefficient_words,
    },
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum FixedModuloError {
    DivisionByZero,
    CoefficientOverflow,
}

fn remainder(n: Uint256, modulus: NonzeroDivisor) -> Uint256 {
    fixed_limb_div_rem(n.0, modulus).1
}

fn multiply_mod(x: Uint256, y: Uint256, modulus: NonzeroDivisor) -> Uint256 {
    fixed_limb_div_rem(product_coefficient_words(x, y), modulus).1
}

fn shifted_remainder(n: Uint256, mut shift: u64, modulus: NonzeroDivisor) -> Uint256 {
    let mut r = remainder(n, modulus);
    if shift == 0 || r.is_zero() {
        return r;
    }
    let mut factor = remainder(Uint256([10, 0, 0, 0]), modulus);
    while shift != 0 && !r.is_zero() {
        if shift & 1 != 0 {
            r = multiply_mod(r, factor, modulus);
        }
        shift >>= 1;
        if shift != 0 {
            factor = multiply_mod(factor, factor, modulus);
        }
    }
    r
}

enum AlignedDivisor<M, C> {
    Exact(M),
    OneCarry(C),
    Wider,
}

trait Workspace: Coefficient {
    type Modulus: Copy;

    fn modulus_value(modulus: Self::Modulus) -> Self;
    fn align(modulus: Self::Modulus, gap: u64) -> AlignedDivisor<Self::Modulus, Self>;
    fn shifted(self, gap: u64, modulus: Self::Modulus) -> Self;
    fn less_than(&self, other: &Self) -> bool;
    fn subtract(self, other: Self) -> Self;
}

macro_rules! scalar_workspace {
    ($scalar:ty, $power:ident) => {
        impl Workspace for $scalar {
            type Modulus = Self;

            fn modulus_value(modulus: Self::Modulus) -> Self {
                modulus
            }

            fn align(modulus: Self::Modulus, gap: u64) -> AlignedDivisor<Self::Modulus, Self> {
                AlignedDivisor::Exact(modulus * $power(gap as u32))
            }

            fn shifted(self, gap: u64, modulus: Self::Modulus) -> Self {
                let aligned = if gap == 0 {
                    self
                } else {
                    self * $power(gap as u32)
                };
                aligned % modulus
            }

            fn less_than(&self, other: &Self) -> bool {
                self < other
            }

            fn subtract(self, other: Self) -> Self {
                self.wrapping_sub(other)
            }
        }
    };
}

scalar_workspace!(u64, small_power10);
scalar_workspace!(u128, power10_u128);

impl Workspace for Uint256 {
    type Modulus = NonzeroDivisor;

    fn modulus_value(modulus: Self::Modulus) -> Self {
        modulus.value()
    }

    fn align(modulus: Self::Modulus, gap: u64) -> AlignedDivisor<Self::Modulus, Self> {
        match modulus.decimal_shift(gap) {
            DivisorAlignment::Exact(scaled) => AlignedDivisor::Exact(scaled),
            DivisorAlignment::OneCarry(low) => AlignedDivisor::OneCarry(low),
            DivisorAlignment::Wider => AlignedDivisor::Wider,
        }
    }

    fn shifted(self, gap: u64, modulus: Self::Modulus) -> Self {
        shifted_remainder(self, gap, modulus)
    }

    fn less_than(&self, other: &Self) -> bool {
        self.cmp_mag(*other) < 0
    }

    fn subtract(self, other: Self) -> Self {
        self.wrapping_sub(other)
    }
}

fn floor_remainder<W: Workspace>(remainder: W, divisor: W, opposite: bool) -> W {
    if opposite && !remainder.is_zero() {
        divisor.subtract(remainder)
    } else {
        remainder
    }
}

fn result<W: Workspace>(
    coefficient: W,
    exponent: i64,
    negative: bool,
) -> Result<ExactDecimal, FixedModuloError> {
    normalize(coefficient, i128::from(exponent), negative)
        .map_err(|_| FixedModuloError::CoefficientOverflow)
}

enum Alignment {
    Dividend(u64),
    Divisor(u64),
}

#[inline]
fn modulo_in<W: Workspace>(
    a: W,
    b: W::Modulus,
    alignment: Alignment,
    exponent: i64,
    opposite: bool,
    negative: bool,
) -> Result<ExactDecimal, FixedModuloError> {
    let (gap, aligned) = match alignment {
        Alignment::Dividend(gap) => (gap, AlignedDivisor::Exact(b)),
        Alignment::Divisor(gap) => (0, W::align(b, gap)),
    };
    let r = match aligned {
        AlignedDivisor::Exact(modulus) => {
            floor_remainder(a.shifted(gap, modulus), W::modulus_value(modulus), opposite)
        }
        AlignedDivisor::OneCarry(_) | AlignedDivisor::Wider if !opposite => a,
        AlignedDivisor::OneCarry(low) if low.less_than(&a) => low.subtract(a),
        AlignedDivisor::OneCarry(_) | AlignedDivisor::Wider => {
            return Err(FixedModuloError::CoefficientOverflow);
        }
    };
    result(r, exponent, negative)
}

#[inline]
fn modulo_aligned(
    dividend: ExactDecimalRef<'_>,
    divisor: ExactDecimalRef<'_>,
    gap: u64,
    removed: u32,
) -> Result<ExactDecimal, FixedModuloError> {
    let (a, ea, na) = dividend.parts();
    let ea = ea + i64::from(removed);
    let gap = gap - u64::from(removed);
    let (b, eb, nb) = divisor.parts();
    let (alignment, exponent, scaled_bits, unscaled_bits) = if ea >= eb {
        (
            Alignment::Dividend(gap),
            eb,
            dividend.bit_len(),
            divisor.bit_len(),
        )
    } else {
        (
            Alignment::Divisor(gap),
            ea,
            divisor.bit_len(),
            dividend.bit_len(),
        )
    };
    let width = if gap <= MAX_POWER10_SHIFT {
        Width::for_bits(scaled_bit_bound(scaled_bits, gap as usize).max(unscaled_bits))
    } else {
        Width::EightWords
    };
    let opposite = na != nb;
    match width {
        Width::Word => modulo_in(
            u64::read(a),
            u64::read(b),
            alignment,
            exponent,
            opposite,
            nb,
        ),
        Width::DoubleWord => modulo_in(
            u128::read(a),
            u128::read(b),
            alignment,
            exponent,
            opposite,
            nb,
        ),
        Width::EightWords => {
            let modulus =
                NonzeroDivisor::new(Uint256::read(b)).ok_or(FixedModuloError::DivisionByZero)?;
            modulo_in(Uint256::read(a), modulus, alignment, exponent, opposite, nb)
        }
    }
}

#[inline]
#[doc(hidden)]
pub fn decimal_modulo(
    dividend: ExactDecimalRef<'_>,
    divisor: ExactDecimalRef<'_>,
) -> Result<ExactDecimal, FixedModuloError> {
    if divisor.is_zero() {
        return Err(FixedModuloError::DivisionByZero);
    }
    if dividend.is_zero() {
        return Ok(ExactDecimal::ZERO);
    }
    let (words, ea, negative) = dividend.parts();
    let (_, eb, _) = divisor.parts();
    let gap = ea.abs_diff(eb);
    if ea >= eb {
        return modulo_aligned(dividend, divisor, gap, 0);
    }

    // Removing shared padding first preserves a complement that fits only
    // after its trailing decimal zeros have been removed.
    let narrow;
    let wide;
    let (dividend, removed) = match words.len() {
        1 => {
            let (coefficient, removed) = strip_u64_trailing_zeros(words[0], gap);
            narrow = [coefficient, 0];
            (ExactDecimalRef::from_narrow(&narrow, ea, negative), removed)
        }
        2 => {
            let (coefficient, removed) = strip_u128_trailing_zeros(u128::read(words), gap);
            narrow = [coefficient as u64, (coefficient >> 64) as u64];
            (ExactDecimalRef::from_narrow(&narrow, ea, negative), removed)
        }
        _ => {
            let (coefficient, removed) = Uint256::read(words).remove_decimal_padding(gap);
            wide = coefficient.0;
            (ExactDecimalRef::from_wide(&wide, ea, negative), removed)
        }
    };
    modulo_aligned(dividend, divisor, gap, removed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fixed_exact::FixedExactDecimal;

    #[test]
    fn modulo_of_equivalent_cohorts_preserves_the_remainder() {
        let positive = |coefficient, exponent| FixedExactDecimal {
            coefficient: Uint256([coefficient, 0, 0, 0]),
            exponent,
            negative: false,
        };
        let a = positive(123, 0);
        let a_padded = positive(123_000, -3);
        let b = positive(17, 0);
        let b_padded = positive(170, -1);
        // 123 = 7 × 17 + 4, independent of either stored cohort.
        for (dividend, divisor) in [(a, b), (a_padded, b), (a, b_padded), (a_padded, b_padded)] {
            let result = decimal_modulo(dividend.as_operand(), divisor.as_operand())
                .unwrap()
                .into_fixed();
            assert_eq!(result.coefficient, Uint256([4, 0, 0, 0]));
            assert_eq!(result.exponent, 0);
        }
    }

    fn number(coefficient: i64, exponent: i64) -> FixedExactDecimal {
        FixedExactDecimal::from_parts(
            Uint256([coefficient.unsigned_abs(), 0, 0, 0]),
            exponent,
            coefficient.is_negative(),
        )
    }

    #[test]
    fn signed_floor_remainders_match_independent_integer_oracle() {
        for a in -12i64..=12 {
            for b in (-8i64..=8).filter(|&n| n != 0) {
                for ea in -3i64..=3 {
                    for eb in -3i64..=3 {
                        let e = ea.min(eb);
                        let x = i128::from(a) * 10i128.pow((ea - e) as u32);
                        let y = i128::from(b) * 10i128.pow((eb - e) as u32);
                        let floor = if y < 0 {
                            (-x).div_euclid(-y)
                        } else {
                            x.div_euclid(y)
                        };
                        let expected = x - y * floor;
                        let n =
                            decimal_modulo(number(a, ea).as_operand(), number(b, eb).as_operand())
                                .unwrap()
                                .into_fixed();
                        if expected == 0 {
                            assert_eq!(crate::test_support::decimal_parts(&n), ([0; 4], 0, false));
                            continue;
                        }
                        let mut normalized = expected.unsigned_abs();
                        let mut exponent = e;
                        while normalized.is_multiple_of(10) {
                            normalized /= 10;
                            exponent += 1;
                        }
                        assert_eq!(
                            crate::test_support::decimal_parts(&n),
                            ([normalized as u64, 0, 0, 0], exponent, b < 0)
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn modulo_preserves_coefficients_across_workspace_widths() {
        let divisor = number(17, 0);
        for (words, remainder) in [
            ([u64::MAX, 0, 0, 0], 0),
            ([0, 1, 0, 0], 1),
            ([u64::MAX, u64::MAX, 0, 0], 0),
            ([0, 0, 1, 0], 1),
        ] {
            let dividend = FixedExactDecimal::from_parts(Uint256(words), 0, false);
            let value = decimal_modulo(dividend.as_operand(), divisor.as_operand())
                .unwrap()
                .into_fixed();
            assert_eq!(
                crate::test_support::decimal_parts(&value),
                ([remainder, 0, 0, 0], 0, false)
            );
        }

        for bound in [1u128 << 60, 1u128 << 124] {
            for (coefficient, remainder) in [(bound - 1, 14), (bound, 7)] {
                let words = [coefficient as u64, (coefficient >> 64) as u64];
                let scaled = ExactDecimalRef::from_narrow(&words, 1, false);
                let value = decimal_modulo(scaled, divisor.as_operand())
                    .unwrap()
                    .into_fixed();
                assert_eq!(
                    crate::test_support::decimal_parts(&value),
                    ([remainder, 0, 0, 0], 0, false)
                );

                let aligned_complement = 10 * coefficient - 7;
                let value = decimal_modulo(number(-7, 0).as_operand(), scaled)
                    .unwrap()
                    .into_fixed();
                assert_eq!(
                    crate::test_support::decimal_parts(&value),
                    (
                        [
                            aligned_complement as u64,
                            (aligned_complement >> 64) as u64,
                            0,
                            0
                        ],
                        0,
                        false
                    )
                );
            }
        }
    }

    #[test]
    fn wide_modulo_uses_the_same_storage_as_scalar_modulo() {
        let wide = FixedExactDecimal::from_parts(Uint256([0, 0, 1, 0]), 0, false);
        let small = number(4, 0);
        let divisor = number(3, 0);
        for dividend in [small, wide] {
            let value = decimal_modulo(dividend.as_operand(), divisor.as_operand()).unwrap();
            let ExactDecimal::Narrow(value) = value else {
                panic!("the remainder 1 fits in a narrow coefficient");
            };
            assert_eq!(
                (value.coefficient, value.exponent, value.negative),
                (1, 0, false)
            );
        }
    }

    #[test]
    fn modulo_preserves_zero_and_padding_at_exponent_ceiling() {
        let divisor = number(-100, i64::MAX);
        for (dividend, parts) in [
            (number(-30, i64::MAX), ([30, 0, 0, 0], i64::MAX, true)),
            (number(200, i64::MAX), ([0; 4], 0, false)),
            (number(0, 0), ([0; 4], 0, false)),
        ] {
            let value = decimal_modulo(dividend.as_operand(), divisor.as_operand())
                .unwrap()
                .into_fixed();
            assert_eq!(crate::test_support::decimal_parts(&value), parts);
        }
        let dividend = number(0, 0);
        assert_eq!(
            decimal_modulo(dividend.as_operand(), dividend.as_operand()).err(),
            Some(FixedModuloError::DivisionByZero)
        );
    }

    // For negative input and positive divisor, the exact floor remainder
    // has wide coefficient from extreme exponent separation.
    #[test]
    fn extreme_exponent_gaps_preserve_sign_and_width() {
        let n = decimal_modulo(
            number(7, i64::MAX).as_operand(),
            number(97, i64::MIN).as_operand(),
        )
        .unwrap()
        .into_fixed();
        // Independently derived as 7 * pow(10, 2^64-1, 97) % 97.
        assert_eq!(
            crate::test_support::decimal_parts(&n),
            ([73, 0, 0, 0], i64::MIN, false)
        );
        let x = FixedExactDecimal::from_parts(
            Uint256([u64::MAX - 11, u64::MAX, u64::MAX, u64::MAX]),
            i64::MAX,
            false,
        );
        let m = FixedExactDecimal::from_parts(Uint256([145, 0, 0, 1 << 63]), i64::MIN, true);
        let n = decimal_modulo(x.as_operand(), m.as_operand())
            .unwrap()
            .into_fixed();
        // Independently derived as (2^255+145) minus the nonzero truncated
        // magnitude (2^256-12)*10^(2^64-1) mod (2^255+145).
        assert_eq!(
            n.coefficient.0,
            [
                0x9493f4e499bafcd8,
                0xb958f8436300324b,
                0x60d918a4dacdd5ee,
                0x1532acd7bc97d060,
            ]
        );
        assert_eq!(n.exponent(), i64::MIN);
        assert!(n.negative());
        let n = decimal_modulo(
            number(-7, i64::MIN).as_operand(),
            number(-1, i64::MAX).as_operand(),
        )
        .unwrap()
        .into_fixed();
        assert_eq!(
            crate::test_support::decimal_parts(&n),
            ([7, 0, 0, 0], i64::MIN, true)
        );
        // floor(-7×10^(MIN−MAX)) = -1, so the
        // aligned coefficient is 10^(MAX−MIN)−7. It ends in 3 and
        // is far wider than four words, with no decimal factor to strip.
        assert_eq!(
            decimal_modulo(
                number(-7, i64::MIN).as_operand(),
                number(1, i64::MAX).as_operand()
            )
            .err(),
            Some(FixedModuloError::CoefficientOverflow),
        );
    }

    // (2^256+4)−3 = 2^256+1 has no removable zero; exact modulo
    // by 0 has no result.
    #[test]
    fn complement_can_fit_even_when_the_aligned_divisor_needs_one_carry() {
        let b = FixedExactDecimal::from_parts(
            Uint256([
                0x999999999999999a,
                0x9999999999999999,
                0x9999999999999999,
                0x1999999999999999,
            ]),
            1,
            false,
        );
        // b = 2^256 + 4. The floor remainder for -7 is 2^256 - 3.
        let value = decimal_modulo(number(-7, 0).as_operand(), b.as_operand())
            .unwrap()
            .into_fixed();
        assert_eq!(
            value.coefficient.0,
            [u64::MAX - 2, u64::MAX, u64::MAX, u64::MAX]
        );
        assert_eq!(value.exponent(), 0);
        let normalized = decimal_modulo(number(-70, -1).as_operand(), b.as_operand())
            .unwrap()
            .into_fixed();
        assert_eq!(normalized.exponent(), 0);
        assert_eq!(normalized.coefficient.0, value.coefficient.0);
        assert_eq!(
            decimal_modulo(number(-3, 0).as_operand(), b.as_operand()).err(),
            Some(FixedModuloError::CoefficientOverflow)
        );
        // Modulo requires a nonzero divisor.
        assert_eq!(
            decimal_modulo(number(1, 0).as_operand(), number(0, 0).as_operand()).err(),
            Some(FixedModuloError::DivisionByZero)
        );
    }
}
