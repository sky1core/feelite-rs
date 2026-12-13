// SPDX-License-Identifier: Apache-2.0
use crate::{
    Uint256, decimal_discard::discard, decimal_limb::MAX_POWER10_SHIFT,
    fixed_exact::FixedExactDecimal,
};
#[cfg(verus_keep_ghost)]
use {
    crate::magnitude as coefficient_value,
    vstd::{arithmetic::power::pow, prelude::*},
};

/// Integer classification for a coefficient whose width is already known.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FixedI64 {
    Integer(i64),
    Fractional,
    Range,
}

/// Project a bounded decimal to i64 without rounding or coefficient checks.
pub fn fixed_i64(
    FixedExactDecimal {
        coefficient: mut magnitude,
        exponent,
        negative,
    }: FixedExactDecimal,
) -> FixedI64 {
    if magnitude.is_zero() {
        return FixedI64::Integer(0);
    }
    if exponent < 0 {
        let Some(whole) = strip_fraction(
            magnitude,
            if exponent < 0 {
                0_u64.wrapping_sub(exponent as u64)
            } else {
                exponent as u64
            },
        ) else {
            return FixedI64::Fractional;
        };
        magnitude = whole;
    } else {
        if exponent >= 19 {
            return FixedI64::Range;
        }
        let (scaled, ok) = magnitude.scale(exponent as u64);
        if !ok {
            return FixedI64::Range;
        }
        magnitude = scaled;
    }
    let [value, h1, h2, h3] = magnitude.0;
    if h1 | h2 | h3 != 0 {
        return FixedI64::Range;
    }
    let limit = if negative {
        1u64 << 63
    } else {
        i64::MAX as u64
    };
    if value > limit {
        FixedI64::Range
    } else if negative {
        FixedI64::Integer(if value == 1u64 << 63 {
            i64::MIN
        } else {
            -(value as i64)
        })
    } else {
        FixedI64::Integer(value as i64)
    }
}

#[derive(PartialEq, Debug)]
pub enum IntegerParity {
    Even,
    Odd,
    Fractional,
}

pub fn integer_parity(input: FixedExactDecimal) -> IntegerParity {
    let FixedExactDecimal {
        coefficient,
        exponent,
        ..
    } = input;
    if coefficient.is_zero() {
        return IntegerParity::Even;
    }
    if exponent >= 0 {
        return if exponent == 0 && coefficient.0[0] & 1 != 0 {
            IntegerParity::Odd
        } else {
            IntegerParity::Even
        };
    }
    match strip_fraction(
        coefficient,
        if exponent < 0 {
            0_u64.wrapping_sub(exponent as u64)
        } else {
            exponent as u64
        },
    ) {
        Some(value) if value.0[0] & 1 != 0 => IntegerParity::Odd,
        Some(_) => IntegerParity::Even,
        None => IntegerParity::Fractional,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntegerEndpointError {
    Fractional,
    Magnitude,
}

pub fn bounded_integer_endpoint(input: FixedExactDecimal) -> Result<i128, IntegerEndpointError> {
    const LIMIT: u128 = 10u128.pow(38);
    let FixedExactDecimal {
        mut coefficient,
        exponent,
        negative,
    } = input;
    if coefficient.is_zero() {
        return Ok(0);
    }
    if exponent < 0 {
        coefficient = strip_fraction(
            coefficient,
            if exponent < 0 {
                0_u64.wrapping_sub(exponent as u64)
            } else {
                exponent as u64
            },
        )
        .ok_or(IntegerEndpointError::Fractional)?;
    }

    let [lo, hi, extra0, extra1] = coefficient.0;
    let compact = (u128::from(hi) << 64) | u128::from(lo);
    if extra0 | extra1 != 0 || compact >= LIMIT || exponent >= 38 {
        return Err(IntegerEndpointError::Magnitude);
    }
    let value = if exponent > 0 {
        compact
            .checked_mul(10u128.pow(exponent as u32))
            .filter(|&value| value < LIMIT)
            .ok_or(IntegerEndpointError::Magnitude)?
    } else {
        compact
    };
    // 10^38 is below i128::MAX; either signed endpoint is natively exact.
    let value = value as i128;
    Ok(if negative { -value } else { value })
}

fn strip_fraction(mut magnitude: Uint256, drop: u64) -> Option<Uint256> {
    if drop > MAX_POWER10_SHIFT {
        return None;
    }
    (!discard(&mut magnitude.0, u128::from(drop)).nonzero()).then_some(magnitude)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixed(words: &[u64], exponent: i64, negative: bool) -> FixedExactDecimal {
        let mut coefficient = [0; 4];
        coefficient[..words.len()].copy_from_slice(words);
        FixedExactDecimal {
            coefficient: Uint256(coefficient),
            exponent,
            negative,
        }
    }

    // Endpoints of magnitude 10^38 exceed the allowed range.
    // The values 10^MIN and −12.001 are fractional.
    #[test]
    fn bounded_iteration_endpoints_preserve_integer_value_and_distinguish_refusals() {
        use IntegerEndpointError::*;

        let padded = fixed(&[12_000], -3, true);
        assert_eq!(bounded_integer_endpoint(padded), Ok(-12));

        let implicit = fixed(&[5], 37, false);
        assert_eq!(bounded_integer_endpoint(implicit), Ok(5 * 10i128.pow(37)));
        let cases = [
            (fixed(&[1], 38, false), Magnitude),
            (fixed(&[1], i64::MIN, false), Fractional),
            (fixed(&[12_001], -3, true), Fractional),
        ];
        for (value, expected) in cases {
            assert!(matches!(bounded_integer_endpoint(value), Err(got) if got == expected));
        }
        assert_eq!(bounded_integer_endpoint(fixed(&[0], i64::MIN, true)), Ok(0));
    }

    #[test]
    fn parity_distinguishes_large_integer_and_fraction() {
        for (words, exponent, expected) in [
            (&[0][..], i64::MIN, IntegerParity::Even),
            (&[1][..], i64::MAX, IntegerParity::Even),
            (&[u64::MAX, 5][..], -1, IntegerParity::Fractional),
            (&[3000][..], -3, IntegerParity::Odd),
            (&[3000][..], -2, IntegerParity::Even),
            (&[1, 0, 0, 1][..], 0, IntegerParity::Odd),
            (&[0, 0, 0, 1][..], 0, IntegerParity::Even),
        ] {
            for negative in [false, true] {
                assert_eq!(integer_parity(fixed(words, exponent, negative)), expected);
            }
        }
    }

    #[test]
    fn typed_projection_preserves_fraction_before_magnitude_and_sign_bounds() {
        // Fractional values are rejected without truncation. 2^192/10 has a
        // nonzero residue, 10^MIN is between 0 and 1, and positive
        // 2^192 and 2^63 exceed the i64 projection range.
        for (coefficient, exponent, negative, expected) in [
            ([0; 4], i64::MAX, true, FixedI64::Integer(0)),
            ([0, 0, 0, 1], -1, false, FixedI64::Fractional),
            ([0, 0, 0, 1], 0, false, FixedI64::Range),
            ([1 << 63, 0, 0, 0], 0, true, FixedI64::Integer(i64::MIN)),
            ([1 << 63, 0, 0, 0], 0, false, FixedI64::Range),
            ([30_000, 0, 0, 0], -4, true, FixedI64::Integer(-3)),
            ([1, 0, 0, 0], i64::MIN, true, FixedI64::Fractional),
        ] {
            assert_eq!(
                fixed_i64(FixedExactDecimal {
                    coefficient: Uint256(coefficient),
                    exponent,
                    negative
                }),
                expected
            );
        }
    }

    #[test]
    fn exact_i64_distinguishes_value_fraction_and_range() {
        // In signed 64-bit projection, (6×2^64−1)/10 has
        // remainder 5; 10^MIN is fractional, and 10^MAX and +2^63
        // exceed i64::MAX. The negative boundary -2^63 is in range.
        for (words, exponent, negative, expected) in [
            (&[0][..], i64::MIN, true, FixedI64::Integer(0)),
            (&[1][..], i64::MIN, false, FixedI64::Fractional),
            (&[1][..], i64::MAX, false, FixedI64::Range),
            (&[1 << 63][..], 0, true, FixedI64::Integer(i64::MIN)),
            (&[1 << 63][..], 0, false, FixedI64::Range),
            (&[u64::MAX, 5][..], -1, false, FixedI64::Fractional),
            (
                &[2_000_000_000_000_000_000][..],
                -18,
                true,
                FixedI64::Integer(-2),
            ),
        ] {
            assert_eq!(fixed_i64(fixed(words, exponent, negative)), expected);
        }
    }
}
