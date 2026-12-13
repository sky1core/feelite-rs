// SPDX-License-Identifier: Apache-2.0

use super::{NonzeroDivisor, Uint256, quantum_quotient};
use core::cmp::Ordering;

#[cfg(extended_decimal_checks)]
const fn powers10() -> [u128; 20] {
    let mut p = [1; 20];
    let mut j = 1;
    while j < 20 {
        p[j] = p[j - 1] * 10;
        j += 1;
    }
    p
}

#[cfg(extended_decimal_checks)]
const POW10: [u128; 20] = powers10();

#[cfg(extended_decimal_checks)]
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

#[cfg(extended_decimal_checks)]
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
        NonzeroDivisor(Uint256([d, 0, 0, 0])),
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
    assert!(result.tail.is_none());
    (result.midpoint, result.inexact)
}

#[cfg(extended_decimal_checks)]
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

#[cfg(extended_decimal_checks)]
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

// Closed form for the high-word-fixed slice n=(2^256-1)-offset, d=11, shift=2.
// Q floor tables are derived from integer Euclidean division, never Rust helpers.
#[cfg(extended_decimal_checks)]
fn check_width(offset: u64) {
    const M11: [u64; 4] = [
        0x5d1745d1745d1745,
        0x45d1745d1745d174,
        0x745d1745d1745d17,
        0x1745d1745d1745d1,
    ];
    const M10_11: [u64; 4] = [
        0xa2e8ba2e8ba2e8b9,
        0xba2e8ba2e8ba2e8b,
        0x8ba2e8ba2e8ba2e8,
        0xe8ba2e8ba2e8ba2e,
    ];
    fn subtract_low_word(mut base: [u64; 4], decrement: u64) -> [u64; 4] {
        let (low, borrow) = base[0].overflowing_sub(decrement);
        base[0] = low;
        // Both independently computed base quotients have a nonzero second word.
        base[1] -= u64::from(borrow);
        base
    }

    let n = Uint256([u64::MAX - offset, u64::MAX, u64::MAX, u64::MAX]);
    let result = quantum_quotient(n, NonzeroDivisor(Uint256([11, 0, 0, 0])), 2, 0);
    let r0 = (19 - offset % 11) % 11;
    let r1 = (10 * r0) % 11;
    let digit = 10 * r1 / 11;
    let wanted = if r0 == 0 {
        let decrement = ((u128::from(offset) + 2) / 11) as u64;
        Some((subtract_low_word(M11, decrement), 2))
    } else if digit == 0 || digit == 9 {
        let decrement = ((10 * u128::from(offset) + 7) / 11) as u64;
        Some((subtract_low_word(M10_11, decrement), 1))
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
            match (r0 == 0, digit, out.tail) {
                (true, _, None)
                | (false, 0, Some(super::RetainedTail::Zeroes))
                | (false, 9, Some(super::RetainedTail::Nines)) => {}
                _ => panic!("wrong retained tail"),
            }
        }
        _ => panic!("wrong width-boundary result"),
    }
    kani::cover!(r0 == 0);
    kani::cover!(r0 != 0 && digit == 0);
    kani::cover!(r0 != 0 && digit == 9);
    kani::cover!(wanted.is_none());
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(70)]
#[kani::solver(kissat)]
fn quantum_fixed_top_width() {
    check_width(u64::from(kani::any::<u8>() & 31));
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(70)]
#[kani::solver(kissat)]
fn quantum_fixed_top_all_low_words() {
    check_width(kani::any::<u64>());
}

#[cfg(extended_decimal_checks)]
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

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(kissat)]
fn quantum_one_digit_lt_small() {
    let (n, d, quantum): (u8, u8, i8) = kani::any();
    kani::assume(n > 0 && n < d && d <= 15 && (-38..=0).contains(&quantum));
    let (mid, inexact) = check(n.into(), d.into(), 1, quantum);
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
    kani::cover!(!inexact);
}

#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(kissat)]
fn quantum_half_all_shifts() {
    let (shift, quantum): (i8, i8) = kani::any();
    kani::assume((-19..=19).contains(&shift) && (-38..=0).contains(&quantum));
    let expected = if shift < 0 {
        (0, i128::from(quantum), Ordering::Less, true)
    } else if shift == 0 {
        (0, i128::from(quantum), Ordering::Equal, true)
    } else {
        (
            5,
            i128::from(quantum) + i128::from(shift) - 1,
            Ordering::Less,
            false,
        )
    };
    let (mid, inexact) = check_packet(1, 2, shift, quantum, expected);
    kani::cover!(shift == -19 && quantum == -38 && inexact && mid == Ordering::Less);
    kani::cover!(shift == 0 && inexact && mid == Ordering::Equal);
    kani::cover!(shift == 19 && quantum == 0 && !inexact);
}

#[cfg(extended_decimal_checks)]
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

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(kissat)]
fn quantum_tenths_all_shifts() {
    let (n, shift, quantum): (u8, i8, i8) = kani::any();
    kani::assume((1..=9).contains(&n));
    kani::assume((-19..=19).contains(&shift) && (-38..=0).contains(&quantum));
    let expected = if shift < 0 {
        (0, i128::from(quantum), Ordering::Less, true)
    } else if shift == 0 {
        (0, i128::from(quantum), (2 * n).cmp(&10), true)
    } else {
        (
            u128::from(n),
            i128::from(quantum) + i128::from(shift) - 1,
            Ordering::Less,
            false,
        )
    };
    let (mid, inexact) = check_packet(u64::from(n), 10, shift, quantum, expected);
    kani::cover!(shift == -19 && quantum == -38 && inexact && mid == Ordering::Less);
    kani::cover!(shift == 0 && inexact && mid == Ordering::Equal);
    kani::cover!(shift == 0 && inexact && mid == Ordering::Greater);
    kani::cover!(shift == 19 && quantum == 0 && !inexact);
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(70)]
#[kani::solver(kissat)]
fn quantum_fixed_top_four_edges() {
    let offset = match kani::any::<u8>() & 3 {
        0 => 7,
        1 => 8,
        2 => 9,
        _ => 0,
    };
    check_width(offset);
}

#[cfg(extended_decimal_checks)]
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

#[kani::proof]
#[kani::unwind(6)]
#[kani::solver(kissat)]
fn quantum_above_midpoint() {
    let quantum: i8 = kani::any();
    kani::assume((-38..=0).contains(&quantum));
    let (mid, inexact) = check_packet(
        9,
        10,
        0,
        quantum,
        (0, quantum.into(), Ordering::Greater, true),
    );
    kani::cover!(inexact && mid == Ordering::Greater && quantum == -38);
}

#[cfg(extended_decimal_checks)]
fn check_euclidean<const SHIFT: i8>(n: u64, d: u64, quantum: i8) -> (Ordering, bool) {
    let quantum = i128::from(quantum);
    let delta = quantum + i128::from(SHIFT);
    let out = quantum_quotient(
        Uint256([n, 0, 0, 0]),
        NonzeroDivisor(Uint256([d, 0, 0, 0])),
        delta,
        quantum,
    )
    .unwrap();
    assert!(out.coefficient.0[2] == 0 && out.coefficient.0[3] == 0);
    assert!(out.tail.is_none());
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
#[cfg(extended_decimal_checks)]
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

#[cfg(extended_decimal_checks)]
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

// Exhaustive trichotomy of the 5-shift operands. The < lane bypasses
// restoring division in the product; = and > cover the rest of the domain.
#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(66)]
#[kani::solver(kissat)]
fn quotient_shift_p05_n_lt_d() {
    check_shift_five_less();
}

// This lane exits fixed_limb_div_rem before restoring division. The
// digit loop has at most 5 steps, and each decimal_step has 10 iterations.
// Unwinding assertions remain enabled with this lower bound.
#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(kissat)]
fn quotient_shift_p05_n_lt_d_bounded_path() {
    check_shift_five_less();
}

#[cfg(extended_decimal_checks)]
fn check_shift_five_less() {
    let (n, d, quantum): (u64, u64, i8) = kani::any();
    kani::assume(n != 0 && n < d && (-38..=0).contains(&quantum));
    let (mid, inexact) = check_euclidean::<5>(n, d, quantum);
    kani::cover!(inexact && mid == Ordering::Less);
    kani::cover!(inexact && mid == Ordering::Equal);
    kani::cover!(inexact && mid == Ordering::Greater);
    kani::cover!(!inexact);
}

#[cfg(extended_decimal_checks)]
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

#[cfg(extended_decimal_checks)]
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
