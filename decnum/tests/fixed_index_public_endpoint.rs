// SPDX-License-Identifier: Apache-2.0
use feelite_decnum::{
    Uint256,
    fixed_exact::{ExactDecimalRef, FixedExactDecimal},
    fixed_index::{
        FixedI64, IntegerEndpointError, IntegerParity, bounded_integer_endpoint, fixed_i64,
        integer_parity,
    },
};

// Endpoints with |n| >= 10^18 are rejected in every exact representation.
#[test]
fn endpoint_magnitude_limit_rejects_each_exact_representation() {
    for limit in [10u128.pow(18), 10u128.pow(38)] {
        for (coefficient, exponent) in [(limit, 0), (limit / 10, 1), (limit / 100, 2)] {
            for negative in [false, true] {
                let number = FixedExactDecimal::from_parts(
                    Uint256([coefficient as u64, (coefficient >> 64) as u64, 0, 0]),
                    exponent,
                    negative,
                );
                assert_eq!(
                    bounded_integer_endpoint(number.as_operand()),
                    Err(IntegerEndpointError::Magnitude)
                );
            }
        }
    }
}

// 10^77 * 10^-77 is exactly 1.
#[test]
fn integer_projection_accepts_a_four_limb_exact_decimal_one() {
    // The limbs are 10^77 in little-endian radix 2^64.
    let coefficient = Uint256([
        0,
        0xaa98_7b6e_6fd2_a000,
        0x49ef_0eb7_13f3_9ebe,
        0xdd15_fe86_affa_d912,
    ]);
    for (value, negative) in [(1, false), (-1, true)] {
        let input = FixedExactDecimal::from_parts(coefficient, -77, negative);
        assert_eq!(fixed_i64(input.as_operand()), FixedI64::Integer(value));
        assert_eq!(integer_parity(input.as_operand()), IntegerParity::Odd);
        assert_eq!(bounded_integer_endpoint(input.as_operand()), Ok(value));
    }
}

#[test]
fn integer_projection_preserves_signed_bounds_and_padded_cohorts() {
    for (coefficient, exponent, negative, expected, parity) in [
        (
            i64::MAX as u128,
            0,
            false,
            FixedI64::Integer(i64::MAX),
            IntegerParity::Odd,
        ),
        (1 << 63, 0, false, FixedI64::Range, IntegerParity::Even),
        (
            1 << 63,
            0,
            true,
            FixedI64::Integer(i64::MIN),
            IntegerParity::Even,
        ),
        ((1 << 63) + 1, 0, true, FixedI64::Range, IntegerParity::Odd),
        (
            10 * i64::MAX as u128,
            -1,
            false,
            FixedI64::Integer(i64::MAX),
            IntegerParity::Odd,
        ),
        (
            10 * (1 << 63),
            -1,
            true,
            FixedI64::Integer(i64::MIN),
            IntegerParity::Even,
        ),
        (
            10 * (1 << 63) + 1,
            -1,
            true,
            FixedI64::Fractional,
            IntegerParity::Fractional,
        ),
        (
            10u128.pow(19),
            -19,
            false,
            FixedI64::Integer(1),
            IntegerParity::Odd,
        ),
        (
            10u128.pow(19),
            -20,
            false,
            FixedI64::Fractional,
            IntegerParity::Fractional,
        ),
        (
            10u128.pow(38),
            -38,
            false,
            FixedI64::Integer(1),
            IntegerParity::Odd,
        ),
        (
            10u128.pow(38),
            -39,
            false,
            FixedI64::Fractional,
            IntegerParity::Fractional,
        ),
        (1200, -2, false, FixedI64::Integer(12), IntegerParity::Even),
        (
            1201,
            -2,
            false,
            FixedI64::Fractional,
            IntegerParity::Fractional,
        ),
    ] {
        let words = [coefficient as u64, (coefficient >> 64) as u64];
        let value = ExactDecimalRef::from_narrow(&words, exponent, negative);
        assert_eq!(fixed_i64(value), expected);
        assert_eq!(integer_parity(value), parity);
    }
}

#[test]
fn integer_classification_preserves_parity_across_coefficient_widths() {
    for (words, parity) in [
        ([u64::MAX, 0, 0, 0], IntegerParity::Odd),
        ([0, 1, 0, 0], IntegerParity::Even),
        ([u64::MAX, u64::MAX, 0, 0], IntegerParity::Odd),
        ([0, 0, 1, 0], IntegerParity::Even),
    ] {
        let integer = ExactDecimalRef::from_wide(&words, 0, false);
        assert_eq!(fixed_i64(integer), FixedI64::Range);
        assert_eq!(integer_parity(integer), parity);
        let fractional = ExactDecimalRef::from_wide(&words, -1, false);
        assert_eq!(fixed_i64(fractional), FixedI64::Fractional);
        assert_eq!(integer_parity(fractional), IntegerParity::Fractional);
    }
}
