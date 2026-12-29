// SPDX-License-Identifier: Apache-2.0

#![cfg(extended_decimal_checks)]

use super::{NonzeroDivisor, Uint256, quantum_quotient};
use core::cmp::Ordering;

const fn powers10() -> [u128; 20] {
    let mut p = [1; 20];
    let mut j = 1;
    while j < 20 {
        p[j] = p[j - 1] * 10;
        j += 1;
    }
    p
}

const POW10: [u128; 20] = powers10();

fn oracle(n: u64, d: u64, shift: i8, quantum: i8) -> (u128, i128, Ordering, bool) {
    let n = u128::from(n);
    let d = u128::from(d);
    if shift < 0 {
        let denom = d * POW10[shift.unsigned_abs() as usize];
        let r = n % denom;
        return (n / denom, i128::from(quantum), (2 * r).cmp(&denom), r != 0);
    }
    let last = shift as usize;
    let mut first_stop = 0;
    while first_stop < last && (n * POW10[first_stop]) % d != 0 {
        first_stop += 1;
    }
    let scaled = n * POW10[first_stop];
    let r = scaled % d;
    // u64 * 10^19 is below 2^128 and therefore below the 256-bit cutoff.
    (
        scaled / d,
        i128::from(quantum) + i128::from(shift) - first_stop as i128,
        (2 * r).cmp(&d),
        r != 0,
    )
}

fn check(n: u64, d: u64, shift: i8, quantum: i8) -> (Ordering, bool) {
    check_packet(n, d, shift, quantum, oracle(n, d, shift, quantum))
}

fn check_packet(
    n: u64,
    d: u64,
    shift: i8,
    quantum: i8,
    expected: (u128, i128, Ordering, bool),
) -> (Ordering, bool) {
    let result = quantum_quotient(
        Uint256([n, 0, 0, 0]),
        Uint256([d, 0, 0, 0]),
        i128::from(quantum) + i128::from(shift),
        i128::from(quantum),
    )
    .unwrap();
    assert_eq!(result.coefficient.0[0], expected.0 as u64);
    assert_eq!(result.coefficient.0[1], (expected.0 >> 64) as u64);
    assert_eq!(result.coefficient.0[2], 0);
    assert_eq!(result.coefficient.0[3], 0);
    assert_eq!(result.exponent, expected.1);
    assert_eq!(result.midpoint, expected.2);
    assert_eq!(result.inexact, expected.3);
    (result.midpoint, result.inexact)
}

#[kani::proof]
#[kani::unwind(70)]
#[kani::solver(kissat)]
fn quantum_one_word_operands() {
    let (n, d, shift, quantum): (u64, u64, i8, i8) = kani::any();
    kani::assume(n > 0 && d > 0);
    kani::assume((-19..=19).contains(&shift) && (-38..=0).contains(&quantum));
    let (mid, inexact) = check(n, d, shift, quantum);
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
    kani::cover!(!inexact);
}

#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(kissat)]
fn quantum_small_both_shifts() {
    let (n, d, shift, quantum): (u8, u8, i8, i8) = kani::any();
    kani::assume((1..=7).contains(&n) && (1..=7).contains(&d));
    kani::assume((-1..=1).contains(&shift) && (-38..=0).contains(&quantum));
    let (mid, inexact) = check(n.into(), d.into(), shift, quantum);
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
    kani::cover!(!inexact);
}

fn check_scalar_packet<W: super::DivisionCoefficient>(
    n: W,
    d: W,
    shift: i8,
    quantum: i8,
    expected: (u128, i128, Ordering, bool),
) -> (Ordering, bool) {
    let result = quantum_quotient::<W>(
        n,
        d,
        i128::from(quantum) + i128::from(shift),
        i128::from(quantum),
    )
    .unwrap();
    assert_eq!(result.coefficient.low_double_word(), expected.0);
    assert_eq!(result.exponent, expected.1);
    assert_eq!(result.midpoint, expected.2);
    assert_eq!(result.inexact, expected.3);
    (result.midpoint, result.inexact)
}

macro_rules! scalar_quantum_small_nonpositive_shifts {
    ($name:ident, $word:ty) => {
        #[kani::proof]
        #[kani::unwind(12)]
        #[kani::solver(kissat)]
        fn $name() {
            let (n, d, shift, quantum): (u8, u8, i8, i8) = kani::any();
            kani::assume((1..=7).contains(&n) && (1..=7).contains(&d));
            kani::assume((-1..=0).contains(&shift) && (-38..=0).contains(&quantum));
            let (mid, inexact) = check_scalar_packet(
                <$word>::from(n),
                <$word>::from(d),
                shift,
                quantum,
                oracle(n.into(), d.into(), shift, quantum),
            );
            kani::cover!(inexact && mid == Ordering::Less);
            kani::cover!(inexact && mid == Ordering::Equal);
            kani::cover!(inexact && mid == Ordering::Greater);
            kani::cover!(!inexact);
        }
    };
}

scalar_quantum_small_nonpositive_shifts!(quantum_scalar_u64_small_nonpositive_shifts, u64);
scalar_quantum_small_nonpositive_shifts!(quantum_scalar_u128_small_nonpositive_shifts, u128);

fn check_positive_scalar<W: super::DivisionCoefficient>(
    n: W,
    d: W,
    delta: i128,
    quantum: i128,
    scaled: u16,
    divisor: u16,
    negative: bool,
) -> (Ordering, bool) {
    use super::{QuantumRounding, finish_rounded_quantum};

    let quotient = scaled / divisor;
    let remainder = scaled % divisor;
    let midpoint = (2 * remainder).cmp(&divisor);
    let inexact = remainder != 0;
    let packet = quantum_quotient(n, d, delta, quantum).unwrap();
    assert_eq!(packet.midpoint, midpoint);
    assert_eq!(packet.inexact, inexact);
    let increment =
        midpoint == Ordering::Greater || midpoint == Ordering::Equal && quotient % 2 != 0;
    let actual = finish_rounded_quantum(packet, QuantumRounding::HalfEven, negative)
        .unwrap()
        .into_fixed();

    let mut coefficient = quotient + u16::from(increment);
    let mut exponent = quantum;
    if coefficient == 0 {
        exponent = 0;
    } else {
        for _ in 0..2 {
            if coefficient % 10 == 0 {
                coefficient /= 10;
                exponent += 1;
            }
        }
    }
    let [low, high, upper, top] = actual.coefficient.0;
    assert_eq!(low, u64::from(coefficient));
    assert_eq!(high | upper | top, 0);
    assert_eq!(i128::from(actual.exponent), exponent);
    assert_eq!(actual.negative, coefficient != 0 && negative);
    (midpoint, inexact)
}

#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(kissat)]
fn quantum_scalar_u64_small_positive_shifts() {
    let (n, d, shift, negative): (u8, u8, i8, bool) = kani::any();
    let quantum: i8 = kani::any();
    kani::assume((1..=7).contains(&n) && (1..=7).contains(&d));
    kani::assume((1..=2).contains(&shift) && (-38..=0).contains(&quantum));
    let scaled = u16::from(n) * if shift == 1 { 10 } else { 100 };
    let (mid, inexact) = check_positive_scalar(
        u64::from(n),
        u64::from(d),
        i128::from(quantum) + i128::from(shift),
        i128::from(quantum),
        scaled,
        u16::from(d),
        negative,
    );
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
    kani::cover!(!inexact && shift == 1);
    kani::cover!(!inexact && shift == 2);
}

// Closed form for the high-word-fixed slice n=(2^256-1)-offset, d=11, shift=2.
// Q floor tables are derived from integer Euclidean division, never Rust helpers.
fn check_width(offset: u64) {
    const M11: [u64; 4] = [
        0x5d1745d1745d1745,
        0x45d1745d1745d174,
        0x745d1745d1745d17,
        0x1745d1745d1745d1,
    ];
    fn subtract_low_word(mut base: [u64; 4], decrement: u64) -> [u64; 4] {
        let (low, borrow) = base[0].overflowing_sub(decrement);
        base[0] = low;
        base[1] -= u64::from(borrow);
        base
    }

    let n = Uint256([u64::MAX - offset, u64::MAX, u64::MAX, u64::MAX]);
    let result = quantum_quotient(n, Uint256([11, 0, 0, 0]), 2, 0);
    let r0 = (19 - offset % 11) % 11;
    let r1 = (10 * r0) % 11;
    let digit = 10 * r1 / 11;
    let wanted = if r0 == 0 {
        let decrement = ((u128::from(offset) + 2) / 11) as u64;
        Some((subtract_low_word(M11, decrement), 2))
    } else {
        None
    };
    match (wanted, result) {
        (None, Err(super::CompactDivisionError::Unrepresentable)) => {}
        (Some((q, e)), Ok(out)) => {
            for (i, v) in q.into_iter().enumerate() {
                assert_eq!(out.coefficient.0[i], v);
            }
            assert_eq!(out.exponent, e);
            // 100 ≡ 1 (mod 11), so the terminal residue equals the initial one.
            assert_eq!(out.midpoint, (2 * r0).cmp(&11));
            assert_eq!(out.inexact, r0 != 0);
        }
        _ => panic!("wrong width-boundary result"),
    }
    kani::cover!(r0 == 0);
    kani::cover!(r0 != 0 && digit == 0);
    kani::cover!(r0 != 0 && digit == 9);
    kani::cover!(wanted.is_none() && digit != 0 && digit != 9);
}

#[kani::proof]
#[kani::unwind(70)]
#[kani::solver(kissat)]
fn quantum_fixed_top_width() {
    check_width(u64::from(kani::any::<u8>() & 31));
}

#[kani::proof]
#[kani::unwind(70)]
#[kani::solver(kissat)]
fn quantum_fixed_top_all_low_words() {
    check_width(kani::any::<u64>());
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::solver(kissat)]
fn quantum_zero_shift_lt() {
    let (n, d, quantum): (u64, u64, i8) = kani::any();
    kani::assume(n > 0 && n < d && (-38..=0).contains(&quantum));
    let midpoint = (2 * u128::from(n)).cmp(&u128::from(d));
    let (mid, inexact) = check_packet(n, d, 0, quantum, (0, quantum.into(), midpoint, true));
    assert!(inexact);
    kani::cover!(mid == Ordering::Less);
    kani::cover!(mid == Ordering::Equal);
    kani::cover!(mid == Ordering::Greater);
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::solver(kissat)]
fn quantum_zero_shift_unit_n() {
    let (d, quantum): (u64, i8) = kani::any();
    kani::assume(d >= 2 && (-38..=0).contains(&quantum));
    let midpoint = 2u64.cmp(&d);
    let (mid, inexact) = check_packet(1, d, 0, quantum, (0, quantum.into(), midpoint, true));
    kani::cover!(mid == Ordering::Less && inexact && d == u64::MAX);
    kani::cover!(mid == Ordering::Equal && inexact && d == 2);
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::solver(kissat)]
fn quantum_tenths_zero_shift() {
    let (n, quantum): (u8, i8) = kani::any();
    kani::assume((1..=9).contains(&n) && (-38..=0).contains(&quantum));
    let (mid, inexact) = check_packet(
        n.into(),
        10,
        0,
        quantum,
        (0, i128::from(quantum), (2 * n).cmp(&10), true),
    );
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
}

fn check_euclidean<const SHIFT: i8>(n: u64, d: u64, quantum: i8) -> (Ordering, bool) {
    let quantum = i128::from(quantum);
    let delta = quantum + i128::from(SHIFT);
    let out =
        quantum_quotient(Uint256([n, 0, 0, 0]), Uint256([d, 0, 0, 0]), delta, quantum).unwrap();
    assert!(out.coefficient.0[2] == 0 && out.coefficient.0[3] == 0);
    let q = (u128::from(out.coefficient.0[1]) << 64) | u128::from(out.coefficient.0[0]);
    let (numerator, denominator, advanced) = if SHIFT < 0 {
        assert_eq!(out.exponent, quantum);
        (
            u128::from(n),
            u128::from(d) * POW10[SHIFT.unsigned_abs() as usize],
            0,
        )
    } else {
        assert!((quantum..=delta).contains(&out.exponent));
        let advanced = (delta - out.exponent) as usize;
        (u128::from(n) * POW10[advanced], u128::from(d), advanced)
    };

    // Euclidean uniqueness checks the quotient independently, without
    // implementing a second symbolic divider in the assertion.
    let assigned = q.checked_mul(denominator).unwrap();
    let residue = numerator.checked_sub(assigned).unwrap();
    assert!(residue < denominator);
    assert_eq!(out.inexact, residue != 0);
    assert_eq!(out.midpoint, residue.cmp(&(denominator - residue)));
    if SHIFT >= 0 {
        if residue != 0 {
            assert_eq!(advanced, SHIFT as usize);
        } else if advanced > 0 {
            // An exact earlier decimal prefix exists iff this exact
            // coefficient has a factor of ten.
            assert!(q % 10 != 0);
        }
    }

    (out.midpoint, out.inexact)
}

// The disjoint union is exactly shift=-19..=19. Each lane keeps
// the complete nonzero u64 numerator/denominator and quantum.
macro_rules! exact_shift_harnesses {
    ($($name:ident => $shift:expr),+ $(,)?) => {$(
        #[kani::proof]
        #[kani::unwind(66)]
        #[kani::solver(kissat)]
        fn $name() {
            let (n, d, quantum): (u64, u64, i8) = kani::any();
            kani::assume(n != 0 && d != 0 && (-38..=0).contains(&quantum));
            let (mid, inexact) = check_euclidean::<{ $shift }>(n, d, quantum);
            kani::cover!(inexact && mid == Ordering::Less);
            kani::cover!(inexact && mid == Ordering::Equal);
            kani::cover!(inexact && mid == Ordering::Greater);
            kani::cover!(!inexact);
        }
    )+};
}

exact_shift_harnesses!(
    quotient_shift_m19 => -19, quotient_shift_m18 => -18, quotient_shift_m17 => -17,
    quotient_shift_m16 => -16, quotient_shift_m15 => -15, quotient_shift_m14 => -14,
    quotient_shift_m13 => -13, quotient_shift_m12 => -12, quotient_shift_m11 => -11,
    quotient_shift_m10 => -10, quotient_shift_m09 => -9,  quotient_shift_m08 => -8,
    quotient_shift_m07 => -7,  quotient_shift_m06 => -6,  quotient_shift_m05 => -5,
    quotient_shift_m04 => -4,  quotient_shift_m03 => -3,  quotient_shift_m02 => -2,
    quotient_shift_m01 => -1,  quotient_shift_z00 => 0,   quotient_shift_p01 => 1,
    quotient_shift_p02 => 2,   quotient_shift_p03 => 3,   quotient_shift_p04 => 4,
    quotient_shift_p05 => 5,   quotient_shift_p06 => 6,   quotient_shift_p07 => 7,
    quotient_shift_p08 => 8,   quotient_shift_p09 => 9,   quotient_shift_p10 => 10,
    quotient_shift_p11 => 11,  quotient_shift_p12 => 12,  quotient_shift_p13 => 13,
    quotient_shift_p14 => 14,  quotient_shift_p15 => 15,  quotient_shift_p16 => 16,
    quotient_shift_p17 => 17,  quotient_shift_p18 => 18,  quotient_shift_p19 => 19,
);

// Exhaustive trichotomy of the 5-shift operands.
#[kani::proof]
#[kani::unwind(66)]
#[kani::solver(kissat)]
fn quotient_shift_p05_n_lt_d() {
    check_shift_five_less();
}

fn check_shift_five_less() {
    let (n, d, quantum): (u64, u64, i8) = kani::any();
    kani::assume(n != 0 && n < d && (-38..=0).contains(&quantum));
    let (mid, inexact) = check_euclidean::<5>(n, d, quantum);
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
    kani::cover!(!inexact);
}

#[kani::proof]
#[kani::unwind(66)]
#[kani::solver(kissat)]
fn quotient_shift_p05_n_eq_d() {
    let (d, quantum): (u64, i8) = kani::any();
    kani::assume(d != 0 && (-38..=0).contains(&quantum));
    let (_, inexact) = check_euclidean::<5>(d, d, quantum);
    kani::cover!(!inexact && d == 1);
    kani::cover!(!inexact && d == u64::MAX);
}

#[kani::proof]
#[kani::unwind(66)]
#[kani::solver(kissat)]
fn quotient_shift_p05_n_gt_d() {
    let (n, d, quantum): (u64, u64, i8) = kani::any();
    kani::assume(d != 0 && n > d && (-38..=0).contains(&quantum));
    let (mid, inexact) = check_euclidean::<5>(n, d, quantum);
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
    kani::cover!(!inexact);
}
