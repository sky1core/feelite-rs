// SPDX-License-Identifier: Apache-2.0
use feelite_decnum::{
    Uint256,
    fixed_exact::FixedExactDecimal,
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
                    bounded_integer_endpoint(number),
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
        assert_eq!(fixed_i64(input), FixedI64::Integer(value));
        assert_eq!(integer_parity(input), IntegerParity::Odd);
        assert_eq!(bounded_integer_endpoint(input), Ok(value));
    }
}
