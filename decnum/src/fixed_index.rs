// SPDX-License-Identifier: Apache-2.0
#[cfg(test)]
use crate::fixed_exact::FixedExactDecimal;
use crate::{
    Uint256,
    decimal_discard::discard,
    decimal_limb::{MAX_POWER10_SHIFT, power10_u128, small_power10},
    fixed_exact::ExactDecimalRef,
    payload::{read_u128, read_uint256},
};

/// Integer classification for a coefficient whose width is already known.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FixedI64 {
    Integer(i64),
    Fractional,
    Range,
}

/// Project a bounded decimal to i64 without rounding or coefficient checks.
#[inline]
pub fn fixed_i64(input: ExactDecimalRef<'_>) -> FixedI64 {
    let (words, exponent, negative) = input.parts();
    let value = if words.is_empty() {
        return FixedI64::Integer(0);
    } else if exponent < 0 {
        match strip_fraction(words, 0_u64.wrapping_sub(exponent as u64)) {
            Some(WholeMagnitude {
                low,
                fits_word: true,
            }) => low,
            Some(_) => return FixedI64::Range,
            None => return FixedI64::Fractional,
        }
    } else {
        if words.len() != 1 {
            return FixedI64::Range;
        }
        let word = words[0];
        match exponent {
            0 => word,
            1..=18 => match word.checked_mul(small_power10(exponent as u32)) {
                Some(scaled) => scaled,
                None => return FixedI64::Range,
            },
            _ => return FixedI64::Range,
        }
    };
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

#[inline]
pub fn integer_parity(input: ExactDecimalRef<'_>) -> IntegerParity {
    let (words, exponent, _) = input.parts();
    let Some(&low) = words.first() else {
        return IntegerParity::Even;
    };
    let word = match exponent.cmp(&0) {
        std::cmp::Ordering::Greater => return IntegerParity::Even,
        std::cmp::Ordering::Equal => low,
        std::cmp::Ordering::Less => {
            match strip_fraction(words, 0_u64.wrapping_sub(exponent as u64)) {
                Some(whole) => whole.low,
                None => return IntegerParity::Fractional,
            }
        }
    };
    if word & 1 != 0 {
        IntegerParity::Odd
    } else {
        IntegerParity::Even
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntegerEndpointError {
    Fractional,
    Magnitude,
}

pub fn bounded_integer_endpoint(input: ExactDecimalRef<'_>) -> Result<i64, IntegerEndpointError> {
    const LIMIT: i64 = 1_000_000_000_000_000_000;
    match fixed_i64(input) {
        FixedI64::Integer(n) if -LIMIT < n && n < LIMIT => Ok(n),
        FixedI64::Fractional => Err(IntegerEndpointError::Fractional),
        FixedI64::Integer(_) | FixedI64::Range => Err(IntegerEndpointError::Magnitude),
    }
}

struct WholeMagnitude {
    low: u64,
    fits_word: bool,
}

trait IntegerCoefficient {
    fn divide_exact(self, drop: u64) -> Option<WholeMagnitude>;
}

macro_rules! scalar_coefficient {
    ($scalar:ty, $max_drop:literal, $power:ident) => {
        impl IntegerCoefficient for $scalar {
            fn divide_exact(self, drop: u64) -> Option<WholeMagnitude> {
                if drop > $max_drop {
                    return None;
                }
                let divisor = $power(drop as u32);
                if !self.is_multiple_of(divisor) {
                    return None;
                }
                let whole = self / divisor;
                let low = whole as u64;
                Some(WholeMagnitude {
                    low,
                    fits_word: whole == <$scalar>::from(low),
                })
            }
        }
    };
}

scalar_coefficient!(u64, 19, small_power10);
scalar_coefficient!(u128, 38, power10_u128);

impl IntegerCoefficient for Uint256 {
    fn divide_exact(mut self, drop: u64) -> Option<WholeMagnitude> {
        if discard(&mut self.0, u128::from(drop)).nonzero() {
            return None;
        }
        let [low, h1, h2, h3] = self.0;
        Some(WholeMagnitude {
            low,
            fits_word: h1 | h2 | h3 == 0,
        })
    }
}

fn strip_fraction(words: &[u64], drop: u64) -> Option<WholeMagnitude> {
    if drop > MAX_POWER10_SHIFT {
        return None;
    }
    match words.len() {
        1 => words[0].divide_exact(drop),
        2 => read_u128(words).divide_exact(drop),
        _ => read_uint256(words).divide_exact(drop),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixed(words: &[u64], exponent: i64, negative: bool) -> FixedExactDecimal {
        FixedExactDecimal {
            coefficient: read_uint256(words),
            exponent,
            negative,
        }
    }

    #[test]
    fn bounded_iteration_endpoints_preserve_integer_value_and_distinguish_refusals() {
        use IntegerEndpointError::*;

        let padded = fixed(&[12_000], -3, true);
        assert_eq!(bounded_integer_endpoint(padded.as_operand()), Ok(-12));

        let implicit = fixed(&[5], 17, false);
        assert_eq!(
            bounded_integer_endpoint(implicit.as_operand()),
            Ok(5 * 10i64.pow(17))
        );
        let cases = [
            (fixed(&[1], 18, false), Magnitude),
            (fixed(&[1], 18, true), Magnitude),
            (fixed(&[5], 37, false), Magnitude),
            (fixed(&[1], 38, false), Magnitude),
            (fixed(&[1], i64::MIN, false), Fractional),
            (fixed(&[12_001], -3, true), Fractional),
        ];
        for (value, expected) in cases {
            assert!(
                matches!(bounded_integer_endpoint(value.as_operand()), Err(got) if got == expected)
            );
        }
        assert_eq!(
            bounded_integer_endpoint(fixed(&[0], i64::MIN, true).as_operand()),
            Ok(0)
        );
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
                assert_eq!(
                    integer_parity(fixed(words, exponent, negative).as_operand()),
                    expected
                );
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
                fixed_i64(
                    FixedExactDecimal {
                        coefficient: Uint256(coefficient),
                        exponent,
                        negative
                    }
                    .as_operand()
                ),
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
            assert_eq!(
                fixed_i64(fixed(words, exponent, negative).as_operand()),
                expected
            );
        }
    }
}
