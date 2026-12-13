// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::test_support::decimal_limbs;

const MODES: [RoundingMode; 7] = [
    RoundingMode::HalfEven,
    RoundingMode::HalfUp,
    RoundingMode::HalfDown,
    RoundingMode::AwayFromZero,
    RoundingMode::TowardZero,
    RoundingMode::Floor,
    RoundingMode::Ceil,
];

// An independent integer model of rounding c*10^e to a multiple of 10^target.
// Every power in this test is at most 10^8 and fits in primitive u128.
fn rounded(c: u128, e: i64, target: i64, mode: RoundingMode, negative: bool) -> (u128, i64) {
    if c == 0 {
        return (0, 0);
    }
    if target <= e {
        return (c, e);
    }
    let divisor = 10u128.pow((target - e) as u32);
    let q = c / divisor;
    let remainder = c % divisor;
    let increment = match mode {
        RoundingMode::HalfEven => {
            2 * remainder > divisor || (2 * remainder == divisor && !q.is_multiple_of(2))
        }
        RoundingMode::HalfUp => 2 * remainder >= divisor,
        RoundingMode::HalfDown => 2 * remainder > divisor,
        RoundingMode::AwayFromZero => remainder != 0,
        RoundingMode::TowardZero => false,
        RoundingMode::Floor => remainder != 0 && negative,
        RoundingMode::Ceil => remainder != 0 && !negative,
    };
    let coefficient = q + u128::from(increment);
    (coefficient, if coefficient == 0 { 0 } else { target })
}

fn assert_fixed_parts(actual: crate::Uint256, exponent: i64, expected: (u128, i64)) {
    let want = [expected.0 as u64, (expected.0 >> 64) as u64, 0, 0];
    assert_eq!(actual.0, want);
    assert_eq!(exponent, expected.1);
}

#[test]
fn all_rounding_modes_match_integer_quotient_and_remainder() {
    for c in [
        0, 1, 4, 5, 6, 9, 10, 15, 25, 49, 50, 51, 99, 100, 101, 125, 995, 1000, 1001,
    ] {
        for e in -3..=3 {
            for target in -5..=5 {
                for negative in [false, true] {
                    for mode in MODES {
                        let expected = rounded(c, e, target, mode, negative);
                        let (fixed, exponent) = quantize_fixed(
                            crate::Uint256([c as u64, (c >> 64) as u64, 0, 0]),
                            e,
                            target,
                            mode,
                            negative,
                        );
                        assert_fixed_parts(fixed, exponent, expected);
                    }
                }
            }
        }
    }
}

#[test]
fn finer_quantum_preserves_owned_coefficient_and_full_exponent_range() {
    for digits in [1, 38, 39, 77] {
        let words = decimal_limbs(&format!("1{}7", "0".repeat(digits - 1)));
        for (exponent, target) in [
            (0, -1),
            (0, i64::MIN),
            (i64::MIN, i64::MIN),
            (i64::MAX, i64::MIN),
        ] {
            let mut raw = [0; 4];
            raw[..words.len()].copy_from_slice(&words);
            let (fixed, output_exponent) = quantize_fixed(
                crate::Uint256(raw),
                exponent,
                target,
                RoundingMode::HalfEven,
                true,
            );
            assert_eq!((fixed.0, output_exponent), (raw, exponent));
        }
    }
}

#[test]
fn enormous_quantum_gap_uses_direction_without_expanding_a_power() {
    for negative in [false, true] {
        for mode in MODES {
            let up = mode == RoundingMode::AwayFromZero
                || mode == RoundingMode::Floor && negative
                || mode == RoundingMode::Ceil && !negative;
            let expected = (u128::from(up), if up { i64::MAX } else { 0 });
            let (fixed, exponent) = quantize_fixed(
                crate::Uint256([125, 0, 0, 0]),
                i64::MIN,
                i64::MAX,
                mode,
                negative,
            );
            assert_fixed_parts(fixed, exponent, expected);
        }
    }
}

#[test]
fn full_width_midpoint_uses_the_typed_direction() {
    // Independent: (2^256 − 1) / 10 has remainder 5 and odd quotient.
    let lower = [
        0x9999999999999999,
        0x9999999999999999,
        0x9999999999999999,
        0x1999999999999999,
    ];
    let mut upper = lower;
    upper[0] += 1;
    for (mode, positive_upper, negative_upper) in [
        (RoundingMode::HalfEven, true, true),
        (RoundingMode::HalfUp, true, true),
        (RoundingMode::HalfDown, false, false),
        (RoundingMode::AwayFromZero, true, true),
        (RoundingMode::TowardZero, false, false),
        (RoundingMode::Floor, false, true),
        (RoundingMode::Ceil, true, false),
    ] {
        for (negative, increment) in [(false, positive_upper), (true, negative_upper)] {
            let (value, exponent) =
                quantize_fixed(crate::Uint256([u64::MAX; 4]), 0, 1, mode, negative);
            assert_eq!(value.0, if increment { upper } else { lower });
            assert_eq!(exponent, 1);
        }
    }
}
