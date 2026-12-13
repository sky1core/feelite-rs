// SPDX-License-Identifier: Apache-2.0
//! Exact floor modulo over the stored decimal coefficients. Exponent gaps
//! are never materialized as unbounded coefficients or iterated linearly.

use crate::{
    Uint256,
    decimal_factors::{DecimalFactor, remove_factors},
    fixed_division::{DivisorAlignment, NonzeroDivisor, fixed_limb_div_rem},
    fixed_exact::{FixedExactDecimal, product_coefficient_words},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum FixedModuloError {
    DivisionByZero,
    CoefficientOverflow,
}

const ZERO: Uint256 = Uint256([0; 4]);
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

fn floor_remainder(remainder: Uint256, divisor: Uint256, opposite: bool) -> Uint256 {
    if opposite && !remainder.is_zero() {
        divisor.wrapping_sub(remainder)
    } else {
        remainder
    }
}

fn result(coefficient: Uint256, exponent: i64, negative: bool) -> FixedExactDecimal {
    if coefficient.is_zero() {
        return FixedExactDecimal {
            coefficient: ZERO,
            exponent: 0,
            negative: false,
        };
    }
    FixedExactDecimal {
        coefficient,
        exponent,
        negative,
    }
    .without_padding()
}

#[doc(hidden)]
pub fn decimal_modulo(
    dividend: FixedExactDecimal,
    divisor: FixedExactDecimal,
) -> Result<FixedExactDecimal, FixedModuloError> {
    let (a, b) = (dividend.coefficient, divisor.coefficient);
    let modulus = NonzeroDivisor::new(b).ok_or(FixedModuloError::DivisionByZero)?;
    if a.is_zero() {
        return Ok(result(ZERO, 0, false));
    }
    let ea = dividend.exponent;
    let eb = divisor.exponent;
    let opposite = dividend.negative != divisor.negative;

    // Remove factors common to both aligned coefficients before deciding
    // whether a complement needs too much storage. Once A is not divisible
    // by ten and the scale gap is positive, B*10^gap-A cannot end in zero.
    let (a, ea) = if ea < eb {
        let (coefficient, removed) = remove_factors(a, DecimalFactor::Ten, ea.abs_diff(eb));
        (coefficient, ea + i64::from(removed))
    } else {
        (a, ea)
    };
    let gap = ea.abs_diff(eb);
    let (r, exponent) = if ea >= eb {
        (
            floor_remainder(shifted_remainder(a, gap, modulus), b, opposite),
            eb,
        )
    } else {
        match modulus.decimal_shift(gap) {
            DivisorAlignment::Exact(scaled) => (
                floor_remainder(remainder(a, scaled), scaled.value(), opposite),
                ea,
            ),
            DivisorAlignment::OneCarry(_) | DivisorAlignment::Wider if !opposite => (a, ea),
            DivisorAlignment::OneCarry(low) if low.cmp_mag(a) < 0 => {
                // The subtraction borrows the sole extra bit; the
                // mathematical complement fits in four words.
                (low.wrapping_sub(a), ea)
            }
            DivisorAlignment::OneCarry(_) | DivisorAlignment::Wider => {
                return Err(FixedModuloError::CoefficientOverflow);
            }
        }
    };
    Ok(result(r, exponent, divisor.negative))
}

#[cfg(test)]
mod tests {
    use super::*;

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
            let result = decimal_modulo(dividend, divisor).unwrap();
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
                        let n = decimal_modulo(number(a, ea), number(b, eb)).unwrap();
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

    // For negative input and positive divisor, the exact floor remainder
    // has wide coefficient from extreme exponent separation.
    #[test]
    fn extreme_exponent_gaps_preserve_sign_and_width() {
        let n = decimal_modulo(number(7, i64::MAX), number(97, i64::MIN)).unwrap();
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
        let n = decimal_modulo(x, m).unwrap();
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
        let n = decimal_modulo(number(-7, i64::MIN), number(-1, i64::MAX)).unwrap();
        assert_eq!(
            crate::test_support::decimal_parts(&n),
            ([7, 0, 0, 0], i64::MIN, true)
        );
        // floor(-7×10^(MIN−MAX)) = -1, so the
        // aligned coefficient is 10^(MAX−MIN)−7. It ends in 3 and
        // is far wider than four words, with no decimal factor to strip.
        assert_eq!(
            decimal_modulo(number(-7, i64::MIN), number(1, i64::MAX)).err(),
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
        let value = decimal_modulo(number(-7, 0), b).unwrap();
        assert_eq!(
            value.coefficient.0,
            [u64::MAX - 2, u64::MAX, u64::MAX, u64::MAX]
        );
        assert_eq!(value.exponent(), 0);
        let normalized = decimal_modulo(number(-70, -1), b).unwrap();
        assert_eq!(normalized.exponent(), 0);
        assert_eq!(normalized.coefficient.0, value.coefficient.0);
        assert_eq!(
            decimal_modulo(number(-3, 0), b).err(),
            Some(FixedModuloError::CoefficientOverflow)
        );
        // Modulo requires a nonzero divisor.
        assert_eq!(
            decimal_modulo(number(1, 0), number(0, 0)).err(),
            Some(FixedModuloError::DivisionByZero)
        );
    }
}
