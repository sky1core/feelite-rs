// SPDX-License-Identifier: Apache-2.0

use super::{ExactDecimal, FixedExactError, WideNormalization, normalize};

type Packet = ([u64; 4], i64, bool);
const MAX: i128 = i64::MAX as i128;

fn active_words(words: &[u64; 4]) -> usize {
    if words[3] != 0 {
        4
    } else if words[2] != 0 {
        3
    } else if words[1] != 0 {
        2
    } else if words[0] != 0 {
        1
    } else {
        0
    }
}

// In base 2^64, split each widened term into a digit and a carry.
// The fifth digit is nonzero exactly when the exact product is >= 2^256.
fn wide_product<const FACTOR: u128>(words: [u64; 4]) -> ([u64; 4], u128) {
    let a = u128::from(words[0]) * FACTOR;
    let b = u128::from(words[1]) * FACTOR + (a >> 64);
    let c = u128::from(words[2]) * FACTOR + (b >> 64);
    let d = u128::from(words[3]) * FACTOR + (c >> 64);
    ([a as u64, b as u64, c as u64, d as u64], d >> 64)
}

fn actual(
    coefficient: [u64; 4],
    active: usize,
    exponent: i128,
    negative: bool,
) -> Result<Packet, FixedExactError> {
    let [a, b, c, d] = coefficient;
    normalize(
        WideNormalization {
            words: [a, b, c, d, 0, 0, 0, 0],
            used: active,
        },
        exponent,
        negative,
    )
    .map(ExactDecimal::into_fixed)
    .map(|stored| (stored.coefficient.0, stored.exponent, stored.negative))
}

fn assert_packet(
    actual: Result<Packet, FixedExactError>,
    expected: Result<Packet, FixedExactError>,
) {
    match (actual, expected) {
        (Ok((a, ae, an)), Ok((b, be, bn))) => {
            assert_eq!(a[0], b[0]);
            assert_eq!(a[1], b[1]);
            assert_eq!(a[2], b[2]);
            assert_eq!(a[3], b[3]);
            assert_eq!(ae, be);
            assert_eq!(an, bn);
        }
        (Err(FixedExactError::Unrepresentable), Err(FixedExactError::Unrepresentable)) => {}
        _ => panic!("normalization result differs from the independent reference"),
    }
}

fn check_upper<const OFFSET: i128, const FACTOR: u128>() {
    let coefficient: [u64; 4] = kani::any();
    let negative: bool = kani::any();
    let active = active_words(&coefficient);
    kani::assume(active != 0);

    // MAX gives the smallest possible stored coefficient. Any smaller
    // stored exponent would multiply this coefficient by another power of ten.
    let (scaled, high) = wide_product::<FACTOR>(coefficient);
    let expected = if high == 0 {
        Ok((scaled, i64::MAX, negative))
    } else {
        Err(FixedExactError::Unrepresentable)
    };
    assert_packet(
        actual(coefficient, active, MAX + OFFSET, negative),
        expected,
    );

    kani::cover!(active == 1 && !negative && high == 0);
    kani::cover!(active == 2 && negative && high == 0);
    kani::cover!(active == 3 && !negative && high == 0);
    kani::cover!(active == 4 && negative && high == 0);
    kani::cover!(active == 4 && !negative && high != 0);
    kani::cover!(active == 4 && negative && high != 0);
}

#[kani::proof]
#[kani::unwind(8)]
fn normalize_upper_exponent_max_plus_one() {
    check_upper::<1, 10>();
}

#[kani::proof]
#[kani::unwind(8)]
fn normalize_upper_exponent_max_plus_two() {
    check_upper::<2, 100>();
}

#[kani::proof]
#[kani::unwind(8)]
fn normalize_upper_exponent_upper_cohort() {
    let coefficient: [u64; 4] = kani::any();
    let negative: bool = kani::any();
    let active = active_words(&coefficient);
    kani::assume(active != 0);

    let (times_ten, high) = wide_product::<10>(coefficient);
    kani::assume(high == 0);
    let other_active = active_words(&times_ten);

    let left = actual(coefficient, active, MAX + 2, negative);
    let right = actual(times_ten, other_active, MAX + 1, negative);
    let (scaled, high) = wide_product::<100>(coefficient);
    let expected = if high == 0 {
        Ok((scaled, i64::MAX, negative))
    } else {
        Err(FixedExactError::Unrepresentable)
    };
    assert_packet(left, expected);
    assert_packet(right, expected);

    kani::cover!(active == 1 && other_active == 2 && !negative && high == 0);
    kani::cover!(active == 2 && negative && high == 0);
    kani::cover!(active == 3 && !negative && high == 0);
    kani::cover!(active == 4 && negative && high == 0);
    kani::cover!(active == 4 && !negative && high != 0);
    kani::cover!(active == 4 && negative && high != 0);
}
