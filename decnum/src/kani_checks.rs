// SPDX-License-Identifier: Apache-2.0

use crate::{Uint256, radix_carry::LimbOp};

#[kani::proof]
#[kani::unwind(6)]
fn limb_add_sub_preserve_carry_and_borrow() {
    let left: [u64; 4] = kani::any();
    let right: [u64; 4] = kani::any();
    let (actual_sum, no_overflow) = Uint256(left).add_with_status(Uint256(right));
    let actual_diff = Uint256(left).wrapping_sub(Uint256(right));
    let (diff_with_status, borrow) = crate::radix_carry::combine(left, right, LimbOp::Subtract);

    // Interpret each little-endian payload as H * 2^128 + L.
    fn halves([w0, w1, w2, w3]: [u64; 4]) -> (u128, u128) {
        (
            (u128::from(w3) << 64) | u128::from(w2),
            (u128::from(w1) << 64) | u128::from(w0),
        )
    }
    let (a_hi, a_lo) = halves(left);
    let (b_hi, b_lo) = halves(right);

    // A + B < 2^256 iff A <= (2^256 - 1) - B.
    let (sum_lo, lo_overflow) = a_lo.overflowing_add(b_lo);
    let sum_hi = a_hi
        .wrapping_add(b_hi)
        .wrapping_add(u128::from(lo_overflow));
    assert_eq!(halves(actual_sum.0), (sum_hi, sum_lo));
    assert_eq!(no_overflow, (a_hi, a_lo) <= (!b_hi, !b_lo));

    // The signed difference wraps modulo 2^256, and is negative iff A < B.
    let diff_lo = a_lo.wrapping_sub(b_lo);
    let diff_hi = a_hi
        .wrapping_sub(b_hi)
        .wrapping_sub(u128::from(a_lo < b_lo));
    assert_eq!(halves(actual_diff.0), (diff_hi, diff_lo));
    assert_eq!(halves(diff_with_status), (diff_hi, diff_lo));
    assert_eq!(borrow, (a_hi, a_lo) < (b_hi, b_lo));
    kani::cover!(true);
}

/// Integer conversion is exact and rejects fractional values.
/// Bounded model: every u8 coefficient plus four signed-range boundary coefficients,
/// upper three limbs zero, both signs,
/// exponents -2 through 2 plus 18, 19 and both i64 endpoints.
#[kani::proof]
#[kani::unwind(6)]
fn actual_fixed_i64_u8_boundary_unwind6() {
    use crate::fixed_exact::FixedExactDecimal;
    use crate::fixed_index::{FixedI64, fixed_i64};

    let low: u8 = kani::any();
    let cohort: u8 = kani::any();
    kani::assume(cohort < 5);
    let magnitude = match cohort {
        0 => u64::from(low),
        1 => (1u64 << 63) - 1,
        2 => 1u64 << 63,
        3 => (1u64 << 63) + 1,
        _ => u64::MAX,
    };
    let negative: bool = kani::any();
    let lane: u8 = kani::any();
    kani::assume(lane < 9);

    // Each bounded finite lane denotes numerator / denominator, independently
    // evaluated as an exact rational with i128 arithmetic.
    fn rational(magnitude: u64, negative: bool, numerator: i128, denominator: i128) -> FixedI64 {
        let signed = if negative {
            -i128::from(magnitude)
        } else {
            i128::from(magnitude)
        };
        let value = signed * numerator;
        if value % denominator != 0 {
            FixedI64::Fractional
        } else {
            match i64::try_from(value / denominator) {
                Ok(value) => FixedI64::Integer(value),
                Err(_) => FixedI64::Range,
            }
        }
    }

    #[inline(always)]
    fn project<const EXPONENT: i64>(magnitude: u64, negative: bool) -> FixedI64 {
        fixed_i64(FixedExactDecimal {
            coefficient: Uint256([magnitude, 0, 0, 0]),
            exponent: EXPONENT,
            negative,
        })
    }
    let (actual, expected) = match lane {
        0 => (
            project::<{ -2 }>(magnitude, negative),
            rational(magnitude, negative, 1, 100),
        ),
        1 => (
            project::<{ -1 }>(magnitude, negative),
            rational(magnitude, negative, 1, 10),
        ),
        2 => (
            project::<0>(magnitude, negative),
            rational(magnitude, negative, 1, 1),
        ),
        3 => (
            project::<1>(magnitude, negative),
            rational(magnitude, negative, 10, 1),
        ),
        4 => (
            project::<2>(magnitude, negative),
            rational(magnitude, negative, 100, 1),
        ),
        5 => (
            project::<18>(magnitude, negative),
            rational(magnitude, negative, 1_000_000_000_000_000_000, 1),
        ),
        6 => (
            project::<19>(magnitude, negative),
            if magnitude == 0 {
                FixedI64::Integer(0)
            } else {
                FixedI64::Range
            },
        ),
        7 => (
            project::<{ i64::MIN }>(magnitude, negative),
            if magnitude == 0 {
                FixedI64::Integer(0)
            } else {
                FixedI64::Fractional
            },
        ),
        _ => (
            project::<{ i64::MAX }>(magnitude, negative),
            if magnitude == 0 {
                FixedI64::Integer(0)
            } else {
                FixedI64::Range
            },
        ),
    };
    assert_eq!(
        actual, expected,
        "fixed_i64 agrees with signed rational projection"
    );
    kani::cover!(actual == FixedI64::Integer(i64::MIN));
    kani::cover!(actual == FixedI64::Fractional);
    kani::cover!(actual == FixedI64::Range);
}

/// Reduced numerator and denominator are the input divided by their greatest
/// common positive divisor; factors 2 and 5 exhaust the decimal radix.
#[kani::proof]
#[kani::unwind(8)]
fn actual_reduce_denominator_u4_unwind8() {
    use core::num::NonZeroU64;

    let numerator = kani::any::<u8>() & 15;
    let denominator = kani::any::<u8>() & 15;
    kani::assume(denominator != 0);
    let actual = crate::decimal_factors::reduce_denominator(
        u64::from(numerator),
        NonZeroU64::new(u64::from(denominator)).unwrap(),
    );

    // Exhaust all positive divisor candidates rather than using Euclid.
    const DIVISORS: [u16; 16] = {
        let mut table = [0; 16];
        let mut value = 0;
        while value < table.len() {
            let mut d = 1;
            while d <= 15 {
                if value % d == 0 {
                    table[value] |= 1 << d;
                }
                d += 1;
            }
            value += 1;
        }
        table
    };
    let common = DIVISORS[usize::from(numerator)] & DIVISORS[usize::from(denominator)];
    let gcd = (15 - common.leading_zeros()) as u8;
    let d = denominator / gcd;
    let (twos, power_of_two) = if d % 8 == 0 {
        (3, 8)
    } else if d % 4 == 0 {
        (2, 4)
    } else if d % 2 == 0 {
        (1, 2)
    } else {
        (0, 1)
    };
    let (fives, power_of_five) = if d % 5 == 0 { (1, 5) } else { (0, 1) };

    assert_eq!(
        actual.numerator,
        u64::from(numerator / gcd),
        "reduced numerator"
    );
    assert_eq!(actual.denominator, u64::from(d), "reduced denominator");
    assert_eq!(actual.twos, twos, "maximal power of two");
    assert_eq!(actual.fives, fives, "maximal power of five");
    assert_eq!(
        actual.residual,
        u64::from(d / (power_of_two * power_of_five)),
        "radix residual"
    );
    kani::cover!(numerator == 0 && actual.denominator == 1);
    kani::cover!(actual.residual > 1);
    kani::cover!(actual.twos > 0 && actual.fives > 0);
}

fn check_div_word<const N: usize>(divisor: u64) -> u64 {
    let original: [u64; N] = kani::any();
    let mut quotient = original;
    let words = quotient.as_mut_slice();
    let remainder = crate::div_word::div_word_in_place(words, divisor);
    assert_eq!(words.len(), N);
    assert!(remainder < divisor);

    let mut carry = u128::from(remainder);
    for i in 0..N {
        let reconstructed = u128::from(words[i]) * u128::from(divisor) + carry;
        assert_eq!(reconstructed as u64, original[i]);
        carry = reconstructed >> 64;
    }
    assert_eq!(carry, 0);
    remainder
}

macro_rules! div_word_harness {
    ($name:ident, $words:literal, $digits:literal) => {
        #[kani::proof]
        #[kani::solver(kissat)]
        #[kani::unwind(5)]
        fn $name() {
            check_div_word::<$words>(crate::decimal_limb::small_power10($digits));
            kani::cover!(true);
        }
    };
}

div_word_harness!(word_division_exact_w1_k01, 1, 1);
div_word_harness!(word_division_exact_w2_k01, 2, 1);
div_word_harness!(word_division_exact_w3_k01, 3, 1);
div_word_harness!(word_division_exact_w4_k01, 4, 1);
div_word_harness!(word_division_exact_w1_k15, 1, 15);
div_word_harness!(word_division_exact_w1_k16, 1, 16);
div_word_harness!(word_division_exact_w1_k17, 1, 17);
div_word_harness!(word_division_exact_w1_k18, 1, 18);
div_word_harness!(word_division_exact_w1_k19, 1, 19);

#[cfg(extended_numeric_checks)]
mod full_width_word_division {
    use super::check_div_word;

    const DIVISOR: u64 = 10_000_000_000_000_000_000;

    macro_rules! exact_k19 {
        ($name:ident, $words:literal) => {
            #[kani::proof]
            #[kani::solver(kissat)]
            #[kani::unwind(5)]
            fn $name() {
                let remainder = check_div_word::<$words>(DIVISOR);
                kani::cover!(remainder == 0);
                kani::cover!(remainder == DIVISOR - 1);
            }
        };
    }

    exact_k19!(word_division_exact_w2_k19, 2);
    exact_k19!(word_division_exact_w3_k19, 3);
    exact_k19!(word_division_exact_w4_k19, 4);
}

macro_rules! divide_four_words_harness {
    ($name:ident, $divisor:literal) => {
        #[kani::proof]
        #[kani::solver(kissat)]
        #[kani::unwind(6)]
        fn $name() {
            let remainder = check_div_word::<4>($divisor);
            kani::cover!(remainder == 0);
            kani::cover!(remainder == $divisor - 1);
        }
    };
}

divide_four_words_harness!(divide_four_words_by_two, 2);
divide_four_words_harness!(divide_four_words_by_five, 5);

#[kani::proof]
#[kani::unwind(5)]
fn direct_remainder_bound() {
    let n: usize = kani::any();
    let k: u32 = kani::any();
    kani::assume((1..=4).contains(&n));
    kani::assume((1..=19).contains(&k));
    let divisor = crate::decimal_limb::small_power10(k);
    let mut value: [u64; 4] = kani::any();
    let words = &mut value[..n];
    let r = crate::div_word::div_word_in_place(words, divisor);
    assert_eq!(words.len(), n);
    assert!(r < divisor);
    kani::cover!(n == 1 && k == 1);
    kani::cover!(n == 4 && k == 19);
}

use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};

static DIVISION_WORD_INDEX: AtomicUsize = AtomicUsize::new(0);
static WORD_DIVISOR: AtomicU64 = AtomicU64::new(0);
static DIVISION_REMAINDER: AtomicU64 = AtomicU64::new(0);
static DIVISION_INPUT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static DIVISION_OUTPUT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

fn divide_limb_contract(word: u64, incoming: u64, divisor: u64) -> (u64, u64) {
    let next = DIVISION_WORD_INDEX.load(Relaxed);
    assert!(next > 0);
    let at = next - 1;
    DIVISION_WORD_INDEX.store(at, Relaxed);
    assert_eq!(word, DIVISION_INPUT[at].load(Relaxed));
    assert_eq!(divisor, WORD_DIVISOR.load(Relaxed));
    assert_eq!(incoming, DIVISION_REMAINDER.load(Relaxed));
    assert!(incoming < divisor);
    let q: u64 = kani::any();
    let r: u64 = kani::any();
    kani::assume(r < divisor);
    kani::assume(
        (u128::from(incoming) << 64) + u128::from(word)
            == u128::from(q) * u128::from(divisor) + u128::from(r),
    );
    DIVISION_REMAINDER.store(r, Relaxed);
    DIVISION_OUTPUT[at].store(q, Relaxed);
    (q, r)
}

#[kani::proof]
#[kani::stub(crate::div_word::divide_limb, divide_limb_contract)]
#[kani::solver(kissat)]
#[kani::unwind(5)]
fn compose_word_division() {
    let n: usize = kani::any();
    let k: u32 = kani::any();
    kani::assume((1..=4).contains(&n));
    kani::assume((1..=19).contains(&k));
    let divisor = crate::decimal_limb::small_power10(k);
    let input: [u64; 4] = kani::any();
    let mut out = input;
    DIVISION_WORD_INDEX.store(n, Relaxed);
    WORD_DIVISOR.store(divisor, Relaxed);
    DIVISION_REMAINDER.store(0, Relaxed);
    for i in 0..4 {
        DIVISION_INPUT[i].store(input[i], Relaxed);
        DIVISION_OUTPUT[i].store(input[i], Relaxed);
    }
    let words = &mut out[..n];
    let r = crate::div_word::div_word_in_place(words, divisor);
    assert_eq!(words.len(), n);
    assert_eq!(DIVISION_WORD_INDEX.load(Relaxed), 0);
    assert_eq!(r, DIVISION_REMAINDER.load(Relaxed));
    assert!(r < divisor);
    for i in 0..4 {
        assert_eq!(out[i], DIVISION_OUTPUT[i].load(Relaxed));
    }
    kani::cover!(n == 1 && k == 1);
    kani::cover!(n == 4 && k == 19);
}

#[kani::proof]
#[kani::stub(crate::div_word::divide_limb, divide_limb_contract)]
#[kani::solver(kissat)]
#[kani::unwind(9)]
fn compose_out_of_place_word_division() {
    let n: usize = kani::any();
    let k: u32 = kani::any();
    kani::assume((1..=4).contains(&n));
    kani::assume((1..=19).contains(&k));
    let divisor = crate::decimal_limb::small_power10(k);
    let input: [u64; 4] = kani::any();
    let initial_output: [u64; 8] = kani::any();
    let mut output = initial_output;
    DIVISION_WORD_INDEX.store(n, Relaxed);
    WORD_DIVISOR.store(divisor, Relaxed);
    DIVISION_REMAINDER.store(0, Relaxed);
    for i in 0..4 {
        DIVISION_INPUT[i].store(input[i], Relaxed);
    }
    let remainder = crate::div_word::div_word(&input[..n], divisor, &mut output);
    assert_eq!(DIVISION_WORD_INDEX.load(Relaxed), 0);
    assert_eq!(remainder, DIVISION_REMAINDER.load(Relaxed));
    assert!(remainder < divisor);
    for i in 0..8 {
        if i < n {
            assert_eq!(output[i], DIVISION_OUTPUT[i].load(Relaxed));
        } else {
            assert_eq!(output[i], initial_output[i]);
        }
    }
    kani::cover!(n == 1 && k == 1);
    kani::cover!(n == 4 && k == 19);
}

static IDENTITY_NEXT: AtomicUsize = AtomicUsize::new(0);
static IDENTITY_DIVISOR: AtomicU64 = AtomicU64::new(0);
static IDENTITY_QUOTIENT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static IDENTITY_PRODUCT_LOW: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static IDENTITY_PRODUCT_HIGH: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

fn divide_limb_recording_product(word: u64, incoming: u64, divisor: u64) -> (u64, u64) {
    assert_eq!(divisor, IDENTITY_DIVISOR.load(Relaxed));
    assert!(incoming < divisor);
    let next = IDENTITY_NEXT.load(Relaxed);
    assert!(next > 0);
    let at = next - 1;
    IDENTITY_NEXT.store(at, Relaxed);
    let q: u64 = kani::any();
    let r: u64 = kani::any();
    kani::assume(r < divisor);
    let product = u128::from(q) * u128::from(divisor);
    let (sum, wrapped) = product.overflowing_add(u128::from(r));
    kani::assume(!wrapped);
    kani::assume(sum == (u128::from(incoming) << 64) | u128::from(word));
    IDENTITY_QUOTIENT[at].store(q, Relaxed);
    IDENTITY_PRODUCT_LOW[at].store(product as u64, Relaxed);
    IDENTITY_PRODUCT_HIGH[at].store((product >> 64) as u64, Relaxed);
    (q, r)
}

fn check_division_identity<const N: usize>(divisor: u64) -> u64 {
    let original: [u64; N] = kani::any();
    let mut quotient = original;
    IDENTITY_NEXT.store(N, Relaxed);
    IDENTITY_DIVISOR.store(divisor, Relaxed);
    let remainder = crate::div_word::div_word_in_place(quotient.as_mut_slice(), divisor);
    assert_eq!(IDENTITY_NEXT.load(Relaxed), 0);
    assert!(remainder < divisor);
    let mut carry = remainder;
    for i in 0..N {
        assert_eq!(quotient[i], IDENTITY_QUOTIENT[i].load(Relaxed));
        let product = (u128::from(IDENTITY_PRODUCT_HIGH[i].load(Relaxed)) << 64)
            | u128::from(IDENTITY_PRODUCT_LOW[i].load(Relaxed));
        assert_eq!(u128::from(quotient[i]) * u128::from(divisor), product);
        let (sum, wrapped) = product.overflowing_add(u128::from(carry));
        assert!(!wrapped);
        assert_eq!(sum as u64, original[i]);
        carry = (sum >> 64) as u64;
    }
    assert_eq!(carry, 0);
    remainder
}

macro_rules! word_division_identity {
    ($name:ident, $words:literal) => {
        #[kani::proof]
        #[kani::stub(crate::div_word::divide_limb, divide_limb_recording_product)]
        #[kani::solver(kissat)]
        #[kani::unwind(5)]
        fn $name() {
            let divisor: u64 = kani::any();
            kani::assume(divisor != 0);
            let remainder = check_division_identity::<$words>(divisor);
            kani::cover!(remainder == 0);
            kani::cover!(remainder == divisor - 1);
        }
    };
}
word_division_identity!(word_division_identity_w1, 1);
word_division_identity!(word_division_identity_w2, 2);
word_division_identity!(word_division_identity_w3, 3);
word_division_identity!(word_division_identity_w4, 4);

const DECIMAL_BLOCK_BASE: u64 = 10_000_000_000_000_000_000;
const DECIMAL_BLOCK_QUOTIENT_MAX: [[u64; 4]; 4] = [
    [
        4345028120788062185,
        6225051964306646474,
        15581492618384294730,
        1,
    ],
    [6601983304575035524, 7430785132738152790, 3, 0],
    [5111624795058885727, 6, 0, 0],
    [11, 0, 0, 0],
];
static DECIMAL_BLOCK_DIVISIONS: AtomicUsize = AtomicUsize::new(0);
static DECIMAL_BLOCK_QUOTIENT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static DECIMAL_LOW_BLOCKS: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

fn divide_block_contract(words: &mut [u64], divisor: u64) -> u64 {
    let i = DECIMAL_BLOCK_DIVISIONS.load(Relaxed);
    assert!(i < 4);
    assert!((1..=4).contains(&words.len()));
    assert_eq!(divisor, DECIMAL_BLOCK_BASE);
    assert!(words.len() == 1 || words[words.len() - 1] != 0);
    assert!(words.len() > 1 || words[0] >= divisor);
    let q: [u64; 4] = kani::any();
    let r: u64 = kani::any();
    kani::assume(r < divisor);
    let [a, b, c, d] = q;
    let [ma, mb, mc, md] = DECIMAL_BLOCK_QUOTIENT_MAX[i];
    kani::assume((d, c, b, a) <= (md, mc, mb, ma));
    kani::assume(a | b | c | d != 0);
    for j in 0..4 {
        let original = DECIMAL_BLOCK_QUOTIENT[j].load(Relaxed);
        if j < words.len() {
            assert_eq!(words[j], original);
            words[j] = q[j];
        } else {
            assert_eq!(original, 0);
            kani::assume(q[j] == 0);
        }
        DECIMAL_BLOCK_QUOTIENT[j].store(q[j], Relaxed);
    }
    DECIMAL_LOW_BLOCKS[i].store(r, Relaxed);
    DECIMAL_BLOCK_DIVISIONS.store(i + 1, Relaxed);
    r
}

#[kani::proof]
#[kani::stub(crate::div_word::div_word_in_place, divide_block_contract)]
#[kani::solver(kissat)]
#[kani::unwind(6)]
fn block_traversal() {
    let words: [u64; 4] = kani::any();
    for (slot, word) in DECIMAL_BLOCK_QUOTIENT.iter().zip(words) {
        slot.store(word, Relaxed);
    }
    DECIMAL_BLOCK_DIVISIONS.store(0, Relaxed);
    let mut called = 0;
    let top = Uint256(words).split_decimal_blocks(|block| {
        assert!(called < 4);
        assert_eq!(DECIMAL_BLOCK_DIVISIONS.load(Relaxed), called + 1);
        assert_eq!(block, DECIMAL_LOW_BLOCKS[called].load(Relaxed));
        assert!(block < DECIMAL_BLOCK_BASE);
        called += 1;
    });
    assert_eq!(called, DECIMAL_BLOCK_DIVISIONS.load(Relaxed));
    assert_eq!(top, DECIMAL_BLOCK_QUOTIENT[0].load(Relaxed));
    for slot in DECIMAL_BLOCK_QUOTIENT.iter().skip(1) {
        assert_eq!(slot.load(Relaxed), 0);
    }
    assert!(top < DECIMAL_BLOCK_BASE);
    if words[0] | words[1] | words[2] | words[3] != 0 {
        assert!(top != 0);
    }
    if called == 4 {
        assert!(top < 100);
    }
    kani::cover!(called == 4);
    kani::cover!(called == 0 && top == 0);
}

static WRITER_BLOCK_COUNT: AtomicUsize = AtomicUsize::new(0);
static WRITER_TOP_BLOCK: AtomicU64 = AtomicU64::new(0);
static WRITER_LOW_BLOCKS: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];

fn split_contract(_input: Uint256, mut block: impl FnMut(u64)) -> u64 {
    let count = WRITER_BLOCK_COUNT.load(Relaxed);
    for word in WRITER_LOW_BLOCKS.iter().take(count) {
        block(word.load(Relaxed));
    }
    WRITER_TOP_BLOCK.load(Relaxed)
}

fn check_write<const BLOCKS: usize>() {
    let top: u64 = kani::any();
    kani::assume(top < DECIMAL_BLOCK_BASE);
    kani::assume(BLOCKS < 4 || top < 100);
    kani::assume(BLOCKS == 0 || top != 0);
    let blocks: [u64; 4] = kani::any();
    for i in 0..BLOCKS {
        kani::assume(blocks[i] < DECIMAL_BLOCK_BASE);
        WRITER_LOW_BLOCKS[i].store(blocks[i], Relaxed);
    }
    WRITER_BLOCK_COUNT.store(BLOCKS, Relaxed);
    WRITER_TOP_BLOCK.store(top, Relaxed);
    let initial: [u8; 78] = kani::any();
    let mut out = initial;
    let first =
        crate::fixed_decimal_coefficient::coefficient_into_decimal(Uint256(kani::any()), &mut out);
    assert!(first < 78 - 19 * BLOCKS);
    assert!(first >= 78 - 19 * BLOCKS - if BLOCKS == 4 { 2 } else { 19 });
    let i: usize = kani::any();
    kani::assume(i < 78);
    if i < first {
        assert_eq!(out[i], initial[i]);
    } else {
        assert!(out[i].is_ascii_digit());
    }
}

macro_rules! writer_frame_harness {
    ($name:ident, $n:literal) => {
        #[kani::proof]
        #[kani::stub(crate::Uint256::split_decimal_blocks, split_contract)]
        #[kani::solver(kissat)]
        #[kani::unwind(21)]
        fn $name() {
            check_write::<$n>();
            kani::cover!(true);
        }
    };
}
writer_frame_harness!(writer_frame0, 0);
writer_frame_harness!(writer_frame1, 1);
writer_frame_harness!(writer_frame2, 2);
writer_frame_harness!(writer_frame3, 3);
writer_frame_harness!(writer_frame4, 4);

fn check_writer_start<const BLOCKS: usize>() {
    let top: u64 = kani::any();
    kani::assume(top < DECIMAL_BLOCK_BASE);
    kani::assume(BLOCKS < 4 || top < 100);
    kani::assume(BLOCKS == 0 || top != 0);
    let blocks: [u64; 4] = kani::any();
    for i in 0..BLOCKS {
        kani::assume(blocks[i] < DECIMAL_BLOCK_BASE);
        WRITER_LOW_BLOCKS[i].store(blocks[i], Relaxed);
    }
    WRITER_BLOCK_COUNT.store(BLOCKS, Relaxed);
    WRITER_TOP_BLOCK.store(top, Relaxed);
    let mut out: [u8; 78] = kani::any();
    let coefficient = Uint256(kani::any());
    let first = crate::fixed_decimal_coefficient::coefficient_into_decimal(coefficient, &mut out);
    assert_eq!(coefficient.digits(), (78 - first) as i64);
    kani::cover!(top == u64::from(BLOCKS != 0));
    let max_top = if BLOCKS == 4 {
        DECIMAL_BLOCK_QUOTIENT_MAX[3][0]
    } else {
        DECIMAL_BLOCK_BASE - 1
    };
    kani::cover!(top == max_top);
    let powers: [u64; 20] = [
        1,
        10,
        100,
        1_000,
        10_000,
        100_000,
        1_000_000,
        10_000_000,
        100_000_000,
        1_000_000_000,
        10_000_000_000,
        100_000_000_000,
        1_000_000_000_000,
        10_000_000_000_000,
        100_000_000_000_000,
        1_000_000_000_000_000,
        10_000_000_000_000_000,
        100_000_000_000_000_000,
        1_000_000_000_000_000_000,
        10_000_000_000_000_000_000,
    ];
    let digits: usize = kani::any();
    kani::assume((1..=19).contains(&digits));
    kani::assume(top < powers[digits]);
    kani::assume(digits == 1 || top >= powers[digits - 1]);
    assert_eq!(first + digits + 19 * BLOCKS, 78);
}

macro_rules! writer_start_harness {
    ($name:ident, $n:literal) => {
        #[kani::proof]
        #[kani::stub(crate::Uint256::split_decimal_blocks, split_contract)]
        #[kani::solver(kissat)]
        #[kani::unwind(21)]
        fn $name() {
            check_writer_start::<$n>();
            kani::cover!(true);
        }
    };
}
writer_start_harness!(writer_start0, 0);
writer_start_harness!(writer_start1, 1);
writer_start_harness!(writer_start2, 2);
writer_start_harness!(writer_start3, 3);
writer_start_harness!(writer_start4, 4);

fn check_writer_exact_width<const MIN: usize, const MAX: usize>() {
    let top: u64 = kani::any();
    let width: usize = kani::any();
    let powers = [
        1u64,
        10,
        100,
        1_000,
        10_000,
        100_000,
        1_000_000,
        10_000_000,
        100_000_000,
        1_000_000_000,
    ];
    kani::assume((MIN..=MAX).contains(&width));
    kani::assume(top < powers[width]);
    kani::assume(width == 1 || top >= powers[width - 1]);
    WRITER_BLOCK_COUNT.store(0, Relaxed);
    WRITER_TOP_BLOCK.store(top, Relaxed);
    let initial: [u8; 78] = kani::any();
    let mut out = initial;
    let first =
        crate::fixed_decimal_coefficient::coefficient_into_decimal(Uint256(kani::any()), &mut out);
    assert_eq!(first, 78 - width);
    let mut reconstructed = 0u32;
    for &byte in &out[first..] {
        assert!(byte.is_ascii_digit());
        reconstructed = reconstructed * 10 + u32::from(byte - b'0');
    }
    assert_eq!(u64::from(reconstructed), top);
    if width > 1 {
        assert_ne!(out[first], b'0');
    }
    let position: usize = kani::any();
    kani::assume(position < 78);
    if position < first {
        assert_eq!(out[position], initial[position]);
    }
}

#[kani::proof]
#[kani::stub(crate::Uint256::split_decimal_blocks, split_contract)]
#[kani::solver(kissat)]
#[kani::unwind(11)]
fn writer_exact_1_7() {
    check_writer_exact_width::<1, 7>();
    kani::cover!(true);
}
#[kani::proof]
#[kani::stub(crate::Uint256::split_decimal_blocks, split_contract)]
#[kani::solver(kissat)]
#[kani::unwind(11)]
fn writer_exact_8_8() {
    check_writer_exact_width::<8, 8>();
    kani::cover!(true);
}
#[kani::proof]
#[kani::stub(crate::Uint256::split_decimal_blocks, split_contract)]
#[kani::solver(kissat)]
#[kani::unwind(11)]
fn writer_exact_9_9() {
    check_writer_exact_width::<9, 9>();
    kani::cover!(true);
}

#[cfg(extended_numeric_checks)]
const WIDE_DECIMAL_BLOCK_BASE: u128 = 10u128.pow(19);

#[cfg(extended_numeric_checks)]
#[kani::proof]
#[kani::stub(crate::Uint256::split_decimal_blocks, split_contract)]
#[kani::solver(kissat)]
#[kani::unwind(21)]
fn writer_top_one_contract() {
    let remainder: u64 = kani::any();
    kani::assume(u128::from(remainder) < WIDE_DECIMAL_BLOCK_BASE);
    WRITER_BLOCK_COUNT.store(1, Relaxed);
    WRITER_TOP_BLOCK.store(1, Relaxed);
    WRITER_LOW_BLOCKS[0].store(remainder, Relaxed);
    let coefficient = Uint256(kani::any());
    let initial: [u8; 78] = kani::any();
    let mut out = initial;
    let first = crate::fixed_decimal_coefficient::coefficient_into_decimal(coefficient, &mut out);

    assert_eq!(first, 58);
    assert_eq!(out[first], b'1');
    let mut reconstructed = 0u128;
    for &byte in &out[first..] {
        assert!(byte.is_ascii_digit());
        reconstructed = reconstructed * 10 + u128::from(byte - b'0');
    }
    assert_eq!(
        reconstructed,
        WIDE_DECIMAL_BLOCK_BASE + u128::from(remainder)
    );
    let position: usize = kani::any();
    kani::assume(position < 58);
    assert_eq!(out[position], initial[position]);

    kani::cover!(remainder == 0);
    kani::cover!(u128::from(remainder) + 1 == WIDE_DECIMAL_BLOCK_BASE);
    kani::cover!(remainder == 7);
}

#[cfg(extended_numeric_checks)]
#[kani::proof]
#[kani::solver(kissat)]
#[kani::unwind(21)]
fn writer_real_coefficient_with_top_one() {
    let remainder: u64 = kani::any();
    kani::assume(u128::from(remainder) < WIDE_DECIMAL_BLOCK_BASE);
    let value = WIDE_DECIMAL_BLOCK_BASE + u128::from(remainder);
    let coefficient = Uint256([value as u64, (value >> 64) as u64, 0, 0]);
    let initial: [u8; 78] = kani::any();
    let mut out = initial;
    let first = crate::fixed_decimal_coefficient::coefficient_into_decimal(coefficient, &mut out);

    assert_eq!(first, 58);
    let position: usize = kani::any();
    kani::assume(position < 78);
    let expected = if position < 58 {
        initial[position]
    } else {
        let place = 10u128.pow((77 - position) as u32);
        b'0' + (value / place % 10) as u8
    };
    assert_eq!(out[position], expected);

    kani::cover!(remainder == 0);
    kani::cover!(u128::from(remainder) + 1 == WIDE_DECIMAL_BLOCK_BASE);
    kani::cover!(position < 58);
    kani::cover!(position >= 58);
}

fn column_reference(a: &[u64], b: &[u64]) -> [u64; 8] {
    let mut columns = [0u128; 8];
    for i in 0..a.len() {
        for j in 0..b.len() {
            let p = u128::from(a[i]) * u128::from(b[j]);
            columns[i + j] += u128::from(p as u64);
            columns[i + j + 1] += p >> 64;
        }
    }
    let mut out = [0; 8];
    let mut carry = 0;
    for i in 0..8 {
        let column = columns[i] + carry;
        out[i] = column as u64;
        carry = column >> 64;
    }
    assert_eq!(carry, 0);
    out
}

fn check_multiply_words<const A: usize, const B: usize>() {
    let a: [u64; A] = kani::any();
    let b: [u64; B] = kani::any();
    if A > 0 {
        kani::assume(a[A - 1] != 0);
    }
    if B > 0 {
        kani::assume(b[B - 1] != 0);
    }
    let mut out = [0u64; 8];
    crate::fixed_exact::mul_active(&a, &b, &mut out);
    let expected = column_reference(&a, &b);
    for index in 0..8 {
        assert_eq!(out[index], expected[index]);
    }
}

macro_rules! multiply_words_harness {
    ($name:ident, $a:literal, $b:literal, $solver:ident) => {
        #[kani::proof]
        #[kani::solver($solver)]
        #[kani::unwind(10)]
        fn $name() {
            check_multiply_words::<$a, $b>();
            kani::cover!(true);
        }
    };
}

#[kani::proof]
#[kani::unwind(10)]
fn multiply_words_empty_left() {
    let b: [u64; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 4);
    kani::assume(len == 0 || b[len - 1] != 0);
    let mut out = [0; 8];
    crate::fixed_exact::mul_active(&[], &b[..len], &mut out);
    for word in out {
        assert_eq!(word, 0);
    }
    kani::cover!(true);
}
#[kani::proof]
#[kani::unwind(10)]
fn multiply_words_empty_right() {
    let a: [u64; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 4);
    kani::assume(len == 0 || a[len - 1] != 0);
    let mut out = [0; 8];
    crate::fixed_exact::mul_active(&a[..len], &[], &mut out);
    for word in out {
        assert_eq!(word, 0);
    }
    kani::cover!(true);
}
multiply_words_harness!(multiply_words_1_1, 1, 1, kissat);
multiply_words_harness!(multiply_words_1_2, 1, 2, kissat);
multiply_words_harness!(multiply_words_2_1, 2, 1, kissat);
multiply_words_harness!(multiply_words_3_1, 3, 1, kissat);
#[cfg(extended_multiplication_checks)]
multiply_words_harness!(multiply_words_2_2, 2, 2, kissat);

static PRODUCT_LEFT_WORDS: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static PRODUCT_RIGHT_WORDS: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static PRODUCT_TRACE_WORDS: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];
static PRODUCT_LEFT_LEN: AtomicUsize = AtomicUsize::new(0);
static PRODUCT_RIGHT_LEN: AtomicUsize = AtomicUsize::new(0);
static PRODUCT_ROW: AtomicUsize = AtomicUsize::new(0);
static PRODUCT_COLUMN: AtomicUsize = AtomicUsize::new(0);
static PRODUCT_CARRY: AtomicU64 = AtomicU64::new(0);

fn carrying_mul_add_trace(x: u64, y: u64, carry: u64, word: u64) -> (u64, u64) {
    let row = PRODUCT_ROW.load(Relaxed);
    let col = PRODUCT_COLUMN.load(Relaxed);
    let al = PRODUCT_LEFT_LEN.load(Relaxed);
    let bl = PRODUCT_RIGHT_LEN.load(Relaxed);
    assert!(col < al && al <= 4);
    assert!(row < bl && bl <= 4);
    assert_eq!(x, PRODUCT_LEFT_WORDS[col].load(Relaxed));
    assert_eq!(y, PRODUCT_RIGHT_WORDS[row].load(Relaxed));
    assert_eq!(carry, PRODUCT_CARRY.load(Relaxed));
    assert_eq!(word, PRODUCT_TRACE_WORDS[row + col].load(Relaxed));
    let (low, high): (u64, u64) = kani::any();
    PRODUCT_TRACE_WORDS[row + col].store(low, Relaxed);
    if col + 1 == al {
        assert_eq!(PRODUCT_TRACE_WORDS[row + al].load(Relaxed), 0);
        PRODUCT_TRACE_WORDS[row + al].store(high, Relaxed);
        PRODUCT_CARRY.store(0, Relaxed);
        PRODUCT_ROW.store(row + 1, Relaxed);
        PRODUCT_COLUMN.store(0, Relaxed);
    } else {
        PRODUCT_CARRY.store(high, Relaxed);
        PRODUCT_COLUMN.store(col + 1, Relaxed);
    }
    (low, high)
}

fn check_mul_active_traversal<const AL: usize, const BL: usize>() {
    let a: [u64; AL] = kani::any();
    let b: [u64; BL] = kani::any();
    let al = AL;
    let bl = BL;
    kani::assume(a[AL - 1] != 0);
    kani::assume(b[BL - 1] != 0);
    for (slot, value) in PRODUCT_LEFT_WORDS.iter().zip(a) {
        slot.store(value, Relaxed);
    }
    for (slot, value) in PRODUCT_RIGHT_WORDS.iter().zip(b) {
        slot.store(value, Relaxed);
    }
    for slot in &PRODUCT_TRACE_WORDS {
        slot.store(0, Relaxed);
    }
    PRODUCT_LEFT_LEN.store(al, Relaxed);
    PRODUCT_RIGHT_LEN.store(bl, Relaxed);
    PRODUCT_ROW.store(0, Relaxed);
    PRODUCT_COLUMN.store(0, Relaxed);
    PRODUCT_CARRY.store(0, Relaxed);
    let mut out = [0u64; 8];
    crate::fixed_exact::mul_active(&a[..al], &b[..bl], &mut out);
    assert_eq!(PRODUCT_ROW.load(Relaxed), if al == 0 { 0 } else { bl });
    assert_eq!(PRODUCT_COLUMN.load(Relaxed), 0);
    for (word, expected) in out.into_iter().zip(&PRODUCT_TRACE_WORDS) {
        assert_eq!(word, expected.load(Relaxed));
    }
}

macro_rules! multiply_trace_harness {
    ($name:ident,$a:literal,$b:literal) => {
        #[kani::proof]
        #[kani::stub(u64::carrying_mul_add, carrying_mul_add_trace)]
        #[kani::solver(kissat)]
        #[kani::unwind(10)]
        fn $name() {
            check_mul_active_traversal::<$a, $b>();
            kani::cover!(true);
        }
    };
}
multiply_trace_harness!(multiply_trace_1_1, 1, 1);
multiply_trace_harness!(multiply_trace_1_2, 1, 2);
multiply_trace_harness!(multiply_trace_1_3, 1, 3);
multiply_trace_harness!(multiply_trace_1_4, 1, 4);
multiply_trace_harness!(multiply_trace_2_1, 2, 1);
multiply_trace_harness!(multiply_trace_2_2, 2, 2);
multiply_trace_harness!(multiply_trace_2_3, 2, 3);
multiply_trace_harness!(multiply_trace_2_4, 2, 4);
multiply_trace_harness!(multiply_trace_3_1, 3, 1);
multiply_trace_harness!(multiply_trace_3_2, 3, 2);
multiply_trace_harness!(multiply_trace_3_3, 3, 3);
multiply_trace_harness!(multiply_trace_3_4, 3, 4);
multiply_trace_harness!(multiply_trace_4_1, 4, 1);
multiply_trace_harness!(multiply_trace_4_2, 4, 2);
multiply_trace_harness!(multiply_trace_4_3, 4, 3);
multiply_trace_harness!(multiply_trace_4_4, 4, 4);

fn reference_integer_words(words: &[u64; 8], n: usize) -> usize {
    let mut last = 0;
    for i in 0..8 {
        if i < n && words[i] != 0 {
            last = i + 1;
        }
    }
    last
}

#[kani::proof]
#[kani::unwind(10)]
fn integer_words_all_prefixes() {
    let words: [u64; 8] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 8);
    let actual = crate::payload::integer_words(&words[..n]);
    assert_eq!(actual, reference_integer_words(&words, n));
    kani::cover!(n == 0 && words[0] != 0);
    kani::cover!(n > 0 && actual == 0);
    kani::cover!(n == 8 && actual == 8);
    kani::cover!(n == 4 && actual == 1 && words[7] != 0);
}

#[kani::proof]
#[kani::unwind(10)]
fn integer_words_four_unstubbed() {
    let words: [u64; 8] = kani::any();
    let actual = crate::payload::integer_words(&words[..4]);
    assert_eq!(actual, reference_integer_words(&words, 4));
    kani::cover!(actual == 0 && words[4] != 0);
    kani::cover!(actual == 4 && words[3] == u64::MAX);
}

#[kani::proof]
#[kani::unwind(10)]
fn integer_words_eight_unstubbed() {
    let words: [u64; 8] = kani::any();
    let actual = crate::payload::integer_words(&words);
    assert_eq!(actual, reference_integer_words(&words, 8));
    kani::cover!(actual == 0);
    kani::cover!(actual == 8 && words[7] == u64::MAX);
}

// 10^n for 0 <= n <= 8 in base 2^64.
// This table is independent of the product's chunking and small_power10.
const SCALE_POWERS_OF_TEN: [[u64; 8]; 9] = [
    [0x0000000000000001, 0, 0, 0, 0, 0, 0, 0],
    [0x000000000000000a, 0, 0, 0, 0, 0, 0, 0],
    [0x0000000000000064, 0, 0, 0, 0, 0, 0, 0],
    [0x00000000000003e8, 0, 0, 0, 0, 0, 0, 0],
    [0x0000000000002710, 0, 0, 0, 0, 0, 0, 0],
    [0x00000000000186a0, 0, 0, 0, 0, 0, 0, 0],
    [0x00000000000f4240, 0, 0, 0, 0, 0, 0, 0],
    [0x0000000000989680, 0, 0, 0, 0, 0, 0, 0],
    [0x0000000005f5e100, 0, 0, 0, 0, 0, 0, 0],
];
const _: () = assert!(crate::decimal_limb::MAX_POWER10_SHIFT == 77);

fn scale_check<const N: usize>() -> bool {
    let input: [u64; 4] = kani::any();
    let (actual, fits) = Uint256(input).scale(N as u64);
    let factor = SCALE_POWERS_OF_TEN[N];

    // Full 512-bit product, with no dependence on scale_words or radix_carry.
    // Each cell accumulates one 64x64 product, one destination limb, and carry.
    let mut expected = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..(8 - i) {
            let col = i + j;
            let wide =
                u128::from(input[i]) * u128::from(factor[j]) + u128::from(expected[col]) + carry;
            expected[col] = wide as u64;
            carry = wide >> 64;
        }
        assert_eq!(carry, 0, "oracle fits 512 bits");
    }
    let oracle_fits = expected[4] == 0 && expected[5] == 0 && expected[6] == 0 && expected[7] == 0;
    assert_eq!(fits, oracle_fits, "fits iff exact product < 2^256");
    for i in 0..4 {
        assert_eq!(actual.0[i], if oracle_fits { expected[i] } else { 0 });
    }

    let zero = input[0] == 0 && input[1] == 0 && input[2] == 0 && input[3] == 0;
    kani::cover!(zero && fits, "zero succeeds");
    kani::cover!(!zero && fits, "nonzero succeeds");
    fits
}

macro_rules! scale_harness {
    ($(#[$attr:meta])* $name:ident, $n:literal $(, $overflow:literal)?) => {
        $(#[$attr])*
        #[kani::proof]
        #[kani::unwind(10)]
        fn $name() {
            let _fits = scale_check::<$n>();
            $(kani::cover!($overflow && !_fits, "nonzero overflow returns zero");)?
        }
    };
}
scale_harness!(scale_n00, 0);
scale_harness!(scale_n01, 1, true);
scale_harness!(scale_n02, 2, true);
scale_harness!(scale_n03, 3, true);
scale_harness!(scale_n04, 4, true);
scale_harness!(scale_n05, 5, true);
scale_harness!(scale_n06, 6, true);
scale_harness!(scale_n07, 7, true);
scale_harness!(scale_n08, 8, true);

#[kani::proof]
#[kani::unwind(6)]
fn scale_above_max() {
    let input: [u64; 4] = kani::any();
    let n: u64 = kani::any();
    kani::assume(n > crate::decimal_limb::MAX_POWER10_SHIFT);
    let (actual, fits) = Uint256(input).scale(n);
    // A nonzero unsigned input times at least 10^78 exceeds 2^256 - 1.
    let zero = input[0] == 0 && input[1] == 0 && input[2] == 0 && input[3] == 0;
    assert_eq!(fits, zero);
    assert_eq!(actual.0[0], 0);
    assert_eq!(actual.0[1], 0);
    assert_eq!(actual.0[2], 0);
    assert_eq!(actual.0[3], 0);
    kani::cover!(zero && fits, "zero succeeds above range");
    kani::cover!(!zero && !fits, "nonzero overflows above range");
    kani::cover!(n == u64::MAX, "entire upper n interval");
}

#[kani::proof]
#[kani::unwind(6)]
fn iter_cmp_lexicographic() {
    use core::cmp::Ordering;
    let a: [u64; 4] = kani::any();
    let b: [u64; 4] = kani::any();
    let mut expected = Ordering::Equal;
    let mut i = 4;
    while i != 0 {
        i -= 1;
        if a[i] < b[i] {
            expected = Ordering::Less;
            break;
        }
        if a[i] > b[i] {
            expected = Ordering::Greater;
            break;
        }
    }
    let got = a.as_slice().iter().rev().cmp(b.as_slice().iter().rev());
    assert_eq!(got, expected);
    kani::cover!(expected == Ordering::Less);
    kani::cover!(expected == Ordering::Equal);
    kani::cover!(expected == Ordering::Greater);
    kani::cover!(a[3] == b[3] && a[2] == b[2] && a[1] == b[1] && a[0] != b[0]);
}

#[kani::proof]
fn map_or() {
    let present: bool = kani::any();
    let i: usize = kani::any();
    kani::assume(!present || i < 8);
    let input = if present { Some(i) } else { None };
    assert_eq!(input.map_or(0, |i| i + 1), if present { i + 1 } else { 0 });
    kani::cover!(!present);
    kani::cover!(present && i == 0);
    kani::cover!(present && i == 7);
}

fn rposition<const N: usize>() {
    let words: [u64; N] = kani::any();
    let mut it = words.as_slice().iter();
    let got = it.rposition(|w| *w != 0);
    let mut expected = None;
    for i in 0..N {
        if words[i] != 0 {
            expected = Some(i);
        }
    }
    assert_eq!(got, expected);
    let remaining = it.as_slice();
    assert_eq!(
        remaining.len(),
        match expected {
            Some(i) => i,
            None => 0,
        }
    );
    for i in 0..remaining.len() {
        assert_eq!(remaining[i], words[i]);
    }
    kani::cover!(expected.is_none());
    kani::cover!(expected == Some(0));
    kani::cover!(expected == Some(N - 1));
    kani::cover!(matches!(expected, Some(i) if i > 0 && i < N - 1));
}

#[kani::proof]
#[kani::unwind(10)]
fn rposition_four() {
    rposition::<4>();
}

#[kani::proof]
#[kani::unwind(10)]
fn rposition_eight() {
    rposition::<8>();
}

#[kani::proof]
#[kani::unwind(6)]
fn into_iter_mut() {
    let mut words: [u64; 4] = kani::any();
    let initial = words;
    let replacement: [u64; 4] = kani::any();
    let first = words.as_mut_ptr();
    let slice = words.as_mut_slice();
    let mut n = 0;
    for word in slice {
        assert!(n < 4);
        assert_eq!(word as *mut u64, first.wrapping_add(n));
        assert_eq!(*word, initial[n]);
        *word = replacement[n];
        n += 1;
    }
    assert_eq!(n, 4);
    for i in 0..4 {
        assert_eq!(words[i], replacement[i]);
    }
    kani::cover!(words[0] != initial[0] && words[3] != initial[3]);
}

#[kani::proof]
#[kani::unwind(5)]
fn option_and_then() {
    let present: bool = kani::any();
    let returns_some: bool = kani::any();
    let input: [u64; 4] = kani::any();
    let output: [u64; 4] = kani::any();
    let mut calls = 0;
    let input_value = if present { Some(Uint256(input)) } else { None };
    let got = input_value.and_then(|v| {
        calls += 1;
        for i in 0..4 {
            assert_eq!(v.0[i], input[i]);
        }
        if returns_some {
            Some(Uint256(output))
        } else {
            None
        }
    });
    assert_eq!(calls, if present { 1 } else { 0 });
    match got {
        None => assert!(!present || !returns_some),
        Some(v) => {
            assert!(present && returns_some);
            for i in 0..4 {
                assert_eq!(v.0[i], output[i]);
            }
        }
    }
    kani::cover!(!present && calls == 0);
    kani::cover!(present && !returns_some && calls == 1);
    kani::cover!(present && returns_some && calls == 1);
}

#[kani::proof]
#[kani::unwind(5)]
fn option_question_mark() {
    fn through_question_mark(input: Option<Uint256>, visits: &mut u32) -> Option<Uint256> {
        let mut value = input?;
        *visits += 1;
        value.0[0] = !value.0[0];
        Some(value)
    }

    let present: bool = kani::any();
    let words: [u64; 4] = kani::any();
    let mut visits = 0;
    let input = if present { Some(Uint256(words)) } else { None };
    let got = through_question_mark(input, &mut visits);
    match got {
        None => assert!(!present && visits == 0),
        Some(value) => {
            assert!(present && visits == 1);
            assert_eq!(value.0[0], !words[0]);
            for i in 1..4 {
                assert_eq!(value.0[i], words[i]);
            }
        }
    }
    kani::cover!(!present && visits == 0);
    kani::cover!(present && visits == 1);
}

#[kani::proof]
fn carrying_mul_add_zero() {
    let x: u64 = kani::any();
    let y: u64 = kani::any();
    let c: u64 = kani::any();
    let (low, high) = x.carrying_mul_add(y, c, 0);
    let expected = x as u128 * y as u128 + c as u128;
    assert_eq!((high as u128) << 64 | low as u128, expected);
    kani::cover!(expected >> 64 == 0);
    kani::cover!(expected >> 64 != 0);
}

#[kani::proof]
fn carrying_mul_add_any() {
    let x: u64 = kani::any();
    let y: u64 = kani::any();
    let c: u64 = kani::any();
    let w: u64 = kani::any();
    let (low, high) = x.carrying_mul_add(y, c, w);
    let expected = x as u128 * y as u128 + c as u128 + w as u128;
    assert_eq!((high as u128) << 64 | low as u128, expected);
    kani::cover!(expected >> 64 == 0 && w != 0);
    kani::cover!(expected >> 64 != 0 && w != 0);
}

#[kani::proof]
fn from_u32() {
    let x: u32 = kani::any();
    assert_eq!(i128::from(x), x as i128);
    kani::cover!(x == 0);
    kani::cover!(x == u32::MAX);
}

#[kani::proof]
fn from_u8() {
    let x: u8 = kani::any();
    assert_eq!(i32::from(x), x as i32);
    kani::cover!(x == 0);
    kani::cover!(x == u8::MAX);
}

#[kani::proof]
#[kani::unwind(65)]
fn bit_width() {
    let x: u64 = kani::any();
    let mut prefix = x;
    let mut expected = 0u32;
    while prefix != 0 {
        prefix >>= 1;
        expected += 1;
    }
    assert_eq!(x.bit_width(), expected);
    kani::cover!(x == 0);
    kani::cover!(x == 1);
    kani::cover!(x >> 63 == 1);
}

#[kani::proof]
#[kani::unwind(34)]
fn pow_zero_or_one() {
    let base: u64 = kani::any();
    let exponent: u32 = kani::any();
    kani::assume(base <= 1);
    let expected = if base == 0 && exponent != 0 { 0 } else { 1 };
    assert_eq!(base.pow(exponent), expected);
    kani::cover!(base == 0 && exponent == 0);
    kani::cover!(base == 0 && exponent == u32::MAX);
    kani::cover!(base == 1 && exponent == u32::MAX);
}

#[kani::proof]
fn ref_cmp() {
    use core::cmp::Ordering;
    let a: u64 = kani::any();
    let b: u64 = kani::any();
    let expected = if a < b {
        Ordering::Less
    } else if a > b {
        Ordering::Greater
    } else {
        Ordering::Equal
    };
    let actual = Ord::cmp(&&a, &&b);
    assert_eq!(actual, expected);
    kani::cover!(expected == Ordering::Less);
    kani::cover!(expected == Ordering::Equal);
    kani::cover!(expected == Ordering::Greater);
}

#[kani::proof]
fn is_ge() {
    use core::cmp::Ordering;
    let selector: u8 = kani::any();
    kani::assume(selector < 3);
    let order = match selector {
        0 => Ordering::Less,
        1 => Ordering::Equal,
        _ => Ordering::Greater,
    };
    assert_eq!(order.is_ge(), selector != 0);
    kani::cover!(selector == 0);
    kani::cover!(selector == 1);
    kani::cover!(selector == 2);
}

#[kani::proof]
#[kani::unwind(5)]
fn then_some() {
    let flag: bool = kani::any();
    let words: [u64; 4] = kani::any();
    match flag.then_some(Uint256(words)) {
        None => assert!(!flag),
        Some(value) => {
            assert!(flag);
            for i in 0..4 {
                assert_eq!(value.0[i], words[i]);
            }
        }
    }
    kani::cover!(flag);
    kani::cover!(!flag);
}

#[kani::proof]
#[kani::unwind(5)]
fn pow_ge_two_exp_zero_or_one() {
    let base: u64 = kani::any();
    let positive: bool = kani::any();
    kani::assume(base >= 2);
    let exp = positive as u32;
    let expected = if positive { base } else { 1 };
    assert_eq!(base.pow(exp), expected);
    kani::cover!(!positive);
    kani::cover!(positive && base == u64::MAX);
}

const fn fitting_power(base: u64, exp: u32) -> u64 {
    let mut e = 0;
    let mut value = 1u128;
    while e < exp {
        value *= base as u128;
        if value > u64::MAX as u128 {
            return 0;
        }
        e += 1;
    }
    value as u64
}

macro_rules! fixed_exponent {
    ($name:ident, $exp:literal, $bits:literal, $max:literal) => {
        #[kani::proof]
        #[kani::unwind(9)]
        fn $name() {
            const MAX_BASE: u64 = $max;
            const MASK: u64 = (1u64 << $bits) - 1;
            const {
                assert!(fitting_power(MAX_BASE, $exp) != 0);
                assert!(fitting_power(MAX_BASE + 1, $exp) == 0);
                assert!(MAX_BASE <= MASK);
            }
            let base = (kani::any::<u32>() as u64) & MASK;
            kani::assume(base >= 2 && base <= MAX_BASE);
            let expected = fitting_power(base, $exp);
            assert_ne!(expected, 0);
            assert_eq!(base.pow($exp), expected);
            kani::cover!(base == 2);
            kani::cover!(base == MAX_BASE);
        }
    };
}

fn primitive_word_product(a: u64, b: u64) -> Option<u64> {
    let widened = (a as u128) * (b as u128);
    if widened >> 64 == 0 {
        Some(widened as u64)
    } else {
        None
    }
}

fn word_power_factored(base: u64, exp: u32) -> Option<u64> {
    let square = primitive_word_product(base, base)?;
    match exp {
        3 => primitive_word_product(base, square),
        4 => primitive_word_product(square, square),
        5 => primitive_word_product(base, primitive_word_product(square, square)?),
        6 => primitive_word_product(square, primitive_word_product(square, square)?),
        7 => primitive_word_product(
            primitive_word_product(base, square)?,
            primitive_word_product(square, square)?,
        ),
        _ => None,
    }
}

macro_rules! pow_factored {
    ($name:ident, $exp:literal, $bits:literal, $max:literal) => {
        #[kani::proof]
        #[kani::unwind(9)]
        fn $name() {
            const MASK: u64 = (1u64 << $bits) - 1;
            const {
                assert!(fitting_power(MASK + 1, $exp) == 0);
                assert!(fitting_power($max, $exp) != 0);
                assert!(fitting_power($max + 1, $exp) == 0);
            }
            let base = (kani::any::<u32>() as u64) & MASK;
            kani::assume(base >= 2);
            let expected = word_power_factored(base, $exp);
            assert_eq!(expected.is_some(), base <= $max);
            if let Some(expected) = expected {
                assert_eq!(base.pow($exp), expected);
                kani::cover!(base == 2);
                kani::cover!(base == $max);
            }
        }
    };
}

fixed_exponent!(pow_exp_02, 2, 32, 4_294_967_295);
pow_factored!(pow_exp_03, 3, 22, 2_642_245);
pow_factored!(pow_exp_04, 4, 16, 65_535);
pow_factored!(pow_exp_05, 5, 13, 7_131);
pow_factored!(pow_exp_06, 6, 11, 1_625);
pow_factored!(pow_exp_07, 7, 10, 565);

const fn pow_table<const E: usize, const B: usize>(first: u32) -> [[u64; B]; E] {
    let mut table = [[0; B]; E];
    let mut row = 0;
    while row < E {
        let mut b = 2;
        while b < B {
            table[row][b] = fitting_power(b as u64, first + row as u32);
            b += 1;
        }
        row += 1;
    }
    table
}

macro_rules! exponent_range {
    ($name:ident, $first:literal, $count:literal, $bases:literal, $max:literal) => {
        #[kani::proof]
        #[kani::unwind(8)]
        fn $name() {
            const O: &[[u64; $bases]; $count] = &pow_table($first);
            const {
                assert!(fitting_power($bases, $first) == 0);
                assert!(fitting_power($max, $first) != 0);
            }
            let row = (kani::any::<u8>() & ($count - 1)) as usize;
            let b = (kani::any::<u8>() as usize) & ($bases - 1);
            let expected = O[row][b];
            if expected != 0 {
                let exponent = $first + row as u32;
                assert_eq!((b as u64).pow(exponent), expected);
                kani::cover!(row == 0 && b == $max);
                kani::cover!(row == $count - 1 && b == 2);
            }
        }
    };
}

exponent_range!(pow_exp_08_to_15, 8, 8, 256, 255);
exponent_range!(pow_exp_16_to_31, 16, 16, 16, 15);
exponent_range!(pow_exp_32_to_63, 32, 32, 4, 3);

fn check_rposition(words: &[u64], start: usize) {
    let mut iter = words.iter();
    if start > 0 {
        assert_eq!(iter.nth(start - 1), Some(&words[start - 1]));
    }
    let got = iter.rposition(|&word| word != 0);
    let mut expected = None;
    for i in start..words.len() {
        if words[i] != 0 {
            expected = Some(i - start);
        }
    }
    assert_eq!(got, expected);
    let remaining = iter.as_slice();
    assert_eq!(remaining.len(), expected.unwrap_or(0));
    if !remaining.is_empty() {
        assert_eq!(remaining.as_ptr(), words[start..].as_ptr());
    }
    for i in 0..remaining.len() {
        assert_eq!(remaining[i], words[start + i]);
    }
    kani::cover!(got.is_none());
    kani::cover!(got == Some(0));
    kani::cover!(got.is_some_and(|i| i > 0));
}

#[kani::proof]
#[kani::unwind(7)]
fn rposition_short_prefix() {
    let words: [u64; 3] = kani::any();
    let len: usize = kani::any_where(|n| (1..=3).contains(n));
    check_rposition(&words[..len], 0);
}

#[kani::proof]
#[kani::unwind(7)]
fn rposition_remaining_prefix() {
    let words: [u64; 4] = kani::any();
    let len: usize = kani::any_where(|n| *n <= 4);
    let start: usize = kani::any_where(|n| *n <= len);
    kani::assume(start != 0 || len == 0);
    check_rposition(&words[..len], start);
    kani::cover!(len == 0);
    kani::cover!(start > 0 && start < len);
    kani::cover!(start > 0 && start == len);
}

#[kani::proof]
fn from_u32_i64() {
    let x: u32 = kani::any();
    assert_eq!(i64::from(x), x as i64);
    kani::cover!(x == 0);
    kani::cover!(x == u32::MAX);
}

#[kani::proof]
#[kani::unwind(6)]
fn first_mut() {
    let input: [u64; 4] = kani::any();
    let len: usize = kani::any_where(|n| *n <= 4);
    let replacement: u64 = kani::any();
    let update: bool = kani::any();
    let mut got = input;
    let start = got.as_mut_ptr();
    match got[..len].first_mut() {
        None => assert_eq!(len, 0),
        Some(first) => {
            assert!(len > 0);
            assert_eq!(first as *mut u64, start);
            assert_eq!(*first, input[0]);
            if update {
                *first = replacement;
            }
        }
    }
    for i in 0..4 {
        assert_eq!(
            got[i],
            if i == 0 && len > 0 && update {
                replacement
            } else {
                input[i]
            }
        );
    }
    kani::cover!(len == 0);
    kani::cover!(len == 1 && update);
    kani::cover!(len == 4 && !update);
}

#[cfg(extended_numeric_checks)]
#[kani::proof]
#[kani::unwind(80)]
fn any_public_digits() {
    let bytes: [u8; 78] = kani::any();
    let len: usize = kani::any_where(|n| *n <= 78);
    let start: usize = kani::any_where(|n| *n <= len);
    let mut iter = bytes[..len].iter();
    if start > 0 {
        assert_eq!(iter.nth(start - 1), Some(&bytes[start - 1]));
    }
    let got = iter.any(|&digit| digit != b'0');
    let mut i = start;
    while i < len && bytes[i] == 48 {
        i += 1;
    }
    let found = i < len;
    let cursor = if found { i + 1 } else { len };
    assert_eq!(got, found);
    assert_eq!(iter.as_slice().len(), len - cursor);
    assert_eq!(iter.as_slice().as_ptr(), bytes[cursor..len].as_ptr());
    kani::cover!(start == len && !got);
    kani::cover!(start > 0 && got && i == start);
    kani::cover!(start == 0 && got && i == 77);
    kani::cover!(start < len && !got);
}

#[kani::proof]
fn abs_diff_i64() {
    let a: i64 = kani::any();
    let b: i64 = kani::any();
    let delta = i128::from(a) - i128::from(b);
    let magnitude = if delta < 0 { -delta } else { delta };
    assert_eq!(i128::from(a.abs_diff(b)), magnitude);
    kani::cover!(a == b);
    kani::cover!(a == i64::MAX && b == i64::MIN);
    kani::cover!(a < b);
}

#[kani::proof]
#[kani::unwind(6)]
fn iteration_endpoint_integer() {
    use crate::fixed_exact::FixedExactDecimal;
    use crate::fixed_index::{IntegerEndpointError, bounded_integer_endpoint};

    let words: [u64; 4] = kani::any();
    let negative: bool = kani::any();
    let result = bounded_integer_endpoint(FixedExactDecimal {
        coefficient: Uint256(words),
        exponent: 0,
        negative,
    });
    let [low, a, b, c] = words;
    let limit = 10_u64.pow(18);
    let expected = if a == 0 && b == 0 && c == 0 && low < limit {
        let value = low as i64;
        Ok(if negative { -value } else { value })
    } else {
        Err(IntegerEndpointError::Magnitude)
    };
    assert_eq!(result, expected);
    kani::cover!(result == Ok(0) && negative);
    kani::cover!(result == Ok(limit as i64 - 1));
    kani::cover!(result == Ok(1 - limit as i64));
    let at_limit = low == limit && a == 0 && b == 0 && c == 0;
    kani::cover!(at_limit && negative);
    kani::cover!(at_limit && !negative);
    kani::cover!(c != 0 && low == 0);
}

#[kani::proof]
#[kani::unwind(6)]
fn iteration_endpoint_tenths() {
    use crate::fixed_exact::FixedExactDecimal;
    use crate::fixed_index::{IntegerEndpointError, bounded_integer_endpoint};

    let low: u8 = kani::any();
    let negative: bool = kani::any();
    let result = bounded_integer_endpoint(FixedExactDecimal {
        coefficient: Uint256([u64::from(low), 0, 0, 0]),
        exponent: -1,
        negative,
    });
    let expected = if low.is_multiple_of(10) {
        let value = i64::from(low / 10);
        Ok(if negative { -value } else { value })
    } else {
        Err(IntegerEndpointError::Fractional)
    };
    assert_eq!(result, expected);
    kani::cover!(result == Ok(1));
    kani::cover!(result == Ok(-1));
    kani::cover!(result == Err(IntegerEndpointError::Fractional));
}

#[cfg(extended_numeric_checks)]
fn writer_buffer<const K: usize>() {
    let top: u64 = kani::any_where(|value| *value < DECIMAL_BLOCK_BASE);
    kani::assume(K != 4 || top < 100);
    kani::assume(K == 0 || top != 0);
    let blocks: [u64; 4] = kani::any();
    for j in 0..K {
        kani::assume(blocks[j] < DECIMAL_BLOCK_BASE);
        WRITER_LOW_BLOCKS[j].store(blocks[j], Relaxed);
    }
    WRITER_BLOCK_COUNT.store(K, Relaxed);
    WRITER_TOP_BLOCK.store(top, Relaxed);

    let initial: [u8; 78] = kani::any();
    let mut expected = initial;
    let mut f = 78;
    for j in 0..K {
        let mut w = blocks[j];
        let end = f;
        f -= 19;
        let mut p = end;
        while p > f {
            p -= 1;
            expected[p] = b'0' + (w % 10) as u8;
            w /= 10;
        }
    }
    let mut t = top;
    loop {
        f -= 1;
        expected[f] = b'0' + (t % 10) as u8;
        t /= 10;
        if t == 0 {
            break;
        }
    }

    let mut out = initial;
    let first =
        crate::fixed_decimal_coefficient::coefficient_into_decimal(Uint256(kani::any()), &mut out);
    assert_eq!(first, f);
    assert_eq!(out, expected);
    assert!(first == 78 - 19 * K - 1 || out[first] != b'0');

    kani::cover!(top == if K == 4 { 99 } else { DECIMAL_BLOCK_BASE - 1 });
    kani::cover!(f == 78 - 19 * K - 1);
    kani::cover!(f < 78 - 19 * K - 1);
    if K == 0 {
        kani::cover!(top == 0 && out[first] == b'0');
    } else {
        kani::cover!(blocks[0] == DECIMAL_BLOCK_BASE - 1);
    }
}

#[cfg(extended_numeric_checks)]
macro_rules! writer_buffer_harness {
    ($name:ident, $k:literal) => {
        #[kani::proof]
        #[kani::stub(crate::Uint256::split_decimal_blocks, split_contract)]
        #[kani::solver(bitwuzla)]
        #[kani::unwind(21)]
        fn $name() {
            writer_buffer::<$k>();
        }
    };
}

#[cfg(extended_numeric_checks)]
writer_buffer_harness!(writer_buffer_0, 0);
#[cfg(extended_numeric_checks)]
writer_buffer_harness!(writer_buffer_1, 1);
#[cfg(extended_numeric_checks)]
writer_buffer_harness!(writer_buffer_2, 2);
#[cfg(extended_numeric_checks)]
writer_buffer_harness!(writer_buffer_3, 3);
#[cfg(extended_numeric_checks)]
writer_buffer_harness!(writer_buffer_4, 4);

#[kani::proof]
#[kani::unwind(6)]
fn mul10() {
    let input: [u64; 4] = kani::any();
    let (low, fits) = Uint256(input).mul10();
    let mut carry = 0u128;
    let mut expected = [0; 4];
    for i in 0..4 {
        let value = u128::from(input[i]) * 10 + carry;
        expected[i] = value as u64;
        carry = value >> 64;
    }
    for i in 0..4 {
        assert_eq!(low.0[i], expected[i]);
    }
    assert_eq!(fits, carry == 0);

    let max = [
        0x9999_9999_9999_9999,
        0x9999_9999_9999_9999,
        0x9999_9999_9999_9999,
        0x1999_9999_9999_9999,
    ];
    let first_overflow = [max[0] + 1, max[1], max[2], max[3]];
    kani::cover!(fits);
    kani::cover!(!fits);
    kani::cover!((0..4).all(|i| input[i] == max[i]) && fits);
    kani::cover!((0..4).all(|i| input[i] == first_overflow[i]) && !fits);
}

#[kani::proof]
#[kani::unwind(6)]
fn compare_equal_width() {
    use core::cmp::Ordering;
    let left: [u64; 4] = kani::any();
    let right: [u64; 4] = kani::any();
    let mut expected = Ordering::Equal;
    for i in (0..4).rev() {
        if left[i] < right[i] {
            expected = Ordering::Less;
            break;
        }
        if left[i] > right[i] {
            expected = Ordering::Greater;
            break;
        }
    }
    let actual = crate::payload::compare_equal_width::<u64>(&left, &right);
    assert_eq!(actual, expected);
    kani::cover!(actual == Ordering::Less);
    kani::cover!(actual == Ordering::Equal);
    kani::cover!(actual == Ordering::Greater);
    kani::cover!(
        left[0] != right[0] && left[1] == right[1] && left[2] == right[2] && left[3] == right[3]
    );
}

#[kani::proof]
fn discard_midpoint() {
    use crate::decimal_discard::Discard;
    use core::cmp::Ordering;

    let leading_two: u64 = kani::any();
    kani::assume(leading_two <= 99);
    let sticky: bool = kani::any();
    let used: usize = kani::any();
    let supplied: bool = kani::any();
    let discard = Discard {
        leading_two,
        sticky,
        used,
    };
    assert_eq!(discard.nonzero(), leading_two != 0 || sticky);
    let expected = if leading_two > 50 || (leading_two == 50 && (sticky || supplied)) {
        Ordering::Greater
    } else if leading_two == 50 {
        Ordering::Equal
    } else {
        Ordering::Less
    };
    let midpoint = discard.midpoint(supplied);
    assert_eq!(midpoint, expected);
    kani::cover!(midpoint == Ordering::Less);
    kani::cover!(midpoint == Ordering::Equal);
    kani::cover!(midpoint == Ordering::Greater);
    kani::cover!(leading_two == 50 && midpoint == Ordering::Greater);
    kani::cover!(leading_two == 50 && midpoint == Ordering::Equal);
}

#[kani::proof]
fn positive_decimal_new_keeps_exactly_nonnegative_nonzero() {
    let words: [u64; 4] = kani::any();
    let exponent: i64 = kani::any();
    let negative: bool = kani::any();
    let value = crate::fixed_exact::FixedExactDecimal {
        coefficient: Uint256(words),
        exponent,
        negative,
    };
    let nonzero = words[0] != 0 || words[1] != 0 || words[2] != 0 || words[3] != 0;
    let actual = crate::positive_decimal::PositiveDecimal::new(value);
    assert_eq!(actual.is_some(), !negative && nonzero);
    if let Some(kept) = actual {
        let kept = kept.get();
        assert_eq!(kept.coefficient.0, words);
        assert_eq!(kept.exponent, exponent);
        assert_eq!(kept.negative, negative);
    }
    kani::cover!(actual.is_some() && words[0] == 0 && words[3] != 0 && exponent == i64::MIN);
    kani::cover!(actual.is_some() && words[0] != 0 && exponent == i64::MAX);
    kani::cover!(actual.is_none() && negative && nonzero);
    kani::cover!(actual.is_none() && !negative && !nonzero);
    kani::cover!(actual.is_none() && negative && !nonzero);
}

/// Checks `left + right = result + flag * 2^(64N)` for addition and
/// `result + right = left + flag * 2^(64N)` for subtraction, word by word.
fn check_combine_identity<const N: usize>(left: [u64; N], right: [u64; N], subtract: bool) -> bool {
    let mut result = left;
    let result = result.as_mut_slice();
    let op = if subtract {
        LimbOp::Subtract
    } else {
        LimbOp::Add
    };
    let flag = crate::radix_carry::combine_equal_width(result, &right, op);
    assert_eq!(result.len(), N);

    let mut carry = 0u128;
    for i in 0..N {
        let (summand, expected) = if subtract {
            (result[i], left[i])
        } else {
            (left[i], result[i])
        };
        let sum = u128::from(summand) + u128::from(right[i]) + carry;
        assert_eq!(sum as u64, expected);
        carry = sum >> 64;
    }
    assert_eq!(carry, u128::from(flag));
    flag
}

#[kani::proof]
#[kani::unwind(10)]
fn combine_eight_words_all_inputs() {
    let subtract: bool = kani::any();
    let flag = check_combine_identity::<8>(kani::any(), kani::any(), subtract);
    kani::cover!(subtract && flag);
    kani::cover!(subtract && !flag);
    kani::cover!(!subtract && flag);
    kani::cover!(!subtract && !flag);
}

#[kani::proof]
#[kani::unwind(7)]
fn combine_u64_width4() {
    let subtract: bool = kani::any();
    let flag = check_combine_identity::<4>(kani::any(), kani::any(), subtract);
    kani::cover!(subtract && flag);
    kani::cover!(subtract && !flag);
    kani::cover!(!subtract && flag);
    kani::cover!(!subtract && !flag);
}

#[kani::proof]
#[kani::unwind(8)]
fn combine_u64_width5() {
    let subtract: bool = kani::any();
    let flag = check_combine_identity::<5>(kani::any(), kani::any(), subtract);
    kani::cover!(subtract && flag);
    kani::cover!(subtract && !flag);
    kani::cover!(!subtract && flag);
    kani::cover!(!subtract && !flag);
}

#[kani::proof]
#[kani::unwind(10)]
fn combine_u64_width7() {
    let subtract: bool = kani::any();
    let flag = check_combine_identity::<7>(kani::any(), kani::any(), subtract);
    kani::cover!(subtract && flag);
    kani::cover!(subtract && !flag);
    kani::cover!(!subtract && flag);
    kani::cover!(!subtract && !flag);
}

fn check_compare_u64<const N: usize>() {
    use core::cmp::Ordering;

    let left: [u64; N] = kani::any();
    let right: [u64; N] = kani::any();
    let mut want = Ordering::Equal;
    // A later, more-significant mismatch overwrites any lower-limb mismatch.
    for i in 0..N {
        if left[i] != right[i] {
            want = if left[i] < right[i] {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
    }
    let got = crate::payload::compare_equal_width::<u64>(&left, &right);
    assert_eq!(got, want);
    kani::cover!(got == Ordering::Less);
    kani::cover!(got == Ordering::Equal);
    kani::cover!(got == Ordering::Greater);
    kani::cover!(left[0] != right[0] && (1..N).all(|i| left[i] == right[i]));
}

fn check_integer_words<const N: usize>() {
    let words: [u64; N] = kani::any();
    let mut want = 0;
    for i in 0..N {
        if words[i] != 0 {
            want = i + 1;
        }
    }
    let got = crate::payload::integer_words(&words);
    assert_eq!(got, want);
    kani::cover!(got == 0);
    kani::cover!(got == 1);
    kani::cover!(got == N);
}

#[kani::proof]
#[kani::unwind(8)]
fn compare_u64_width5() {
    check_compare_u64::<5>();
}

#[kani::proof]
#[kani::unwind(10)]
fn compare_u64_width7() {
    check_compare_u64::<7>();
}

#[kani::proof]
#[kani::unwind(11)]
fn compare_u64_width8() {
    check_compare_u64::<8>();
}

#[kani::proof]
#[kani::unwind(17)]
fn integer_words_width14() {
    check_integer_words::<14>();
}

#[kani::proof]
#[kani::unwind(10)]
fn zip_mut_shared_u64_widths_through_eight() {
    let left_old: [u64; 8] = kani::any();
    let right: [u64; 8] = kani::any();
    let right_old = right;
    let replacements: [u64; 8] = kani::any();
    let left_len: usize = kani::any_where(|n| *n <= 8);
    let right_len: usize = kani::any_where(|n| *n <= 8);
    let expected_count = left_len.min(right_len);
    let mut left = left_old;
    let left_start = left.as_ptr();
    let right_start = right.as_ptr();
    {
        let mut zip = left[..left_len].iter_mut().zip(right[..right_len].iter());
        let mut count = 0;
        while let Some((word, rhs)) = zip.next() {
            assert!(count < expected_count);
            assert_eq!(std::ptr::from_ref(word), left_start.wrapping_add(count));
            assert_eq!(std::ptr::from_ref(rhs), right_start.wrapping_add(count));
            assert_eq!(*word, left_old[count]);
            assert_eq!(*rhs, right_old[count]);
            *word = replacements[count];
            count += 1;
        }
        assert_eq!(count, expected_count);
        assert!(zip.next().is_none());
        assert!(zip.next().is_none());
        assert!(zip.next().is_none());
    }
    for i in 0..8 {
        assert_eq!(
            left[i],
            if i < expected_count {
                replacements[i]
            } else {
                left_old[i]
            }
        );
        assert_eq!(right[i], right_old[i]);
    }
    kani::cover!(left_len == 0 && right_len == 0);
    kani::cover!(left_len == 8 && right_len == 8);
    kani::cover!(left_len < right_len && expected_count > 0);
    kani::cover!(left_len > right_len && expected_count > 0);
}

#[kani::proof]
fn exact_i128_unsigned_abs() {
    let x: i128 = kani::any();
    let magnitude = x.unsigned_abs();
    // |x| = -(x+1) + 1 for x < 0; the signed intermediate fits even at MIN.
    let expected = if x < 0 {
        (-(x + 1)) as u128 + 1
    } else {
        x as u128
    };
    assert_eq!(magnitude, expected);
    kani::cover!(x == i128::MIN);
    kani::cover!(x == 0);
    kani::cover!(x > 0);
}

#[kani::proof]
fn exact_i128_try_from_exponent() {
    let x: i128 = kani::any();
    let signed = i64::try_from(x);
    let unsigned = u64::try_from(x);
    if x >= i64::MIN as i128 && x <= i64::MAX as i128 {
        assert_eq!(i128::from(signed.unwrap()), x);
    } else {
        assert!(signed.is_err());
    }
    if x >= 0 && x <= u64::MAX as i128 {
        assert_eq!(i128::from(unsigned.unwrap()), x);
    } else {
        assert!(unsigned.is_err());
    }
    kani::cover!(x == i64::MIN as i128);
    kani::cover!(x == i64::MIN as i128 - 1);
    kani::cover!(x == i64::MAX as i128);
    kani::cover!(x == i64::MAX as i128 + 1);
    kani::cover!(x == -1);
    kani::cover!(x == 0);
    kani::cover!(x == u64::MAX as i128);
    kani::cover!(x == u64::MAX as i128 + 1);
}

#[kani::proof]
fn exact_u64_carrying_add_borrowing_sub() {
    let a: u64 = kani::any();
    let b: u64 = kani::any();
    let incoming: bool = kani::any();
    let (sum, carry) = a.carrying_add(b, incoming);
    let (difference, borrow) = a.borrowing_sub(b, incoming);
    let radix = 1u128 << 64;
    assert_eq!(
        u128::from(sum) + radix * u128::from(carry),
        u128::from(a) + u128::from(b) + u128::from(incoming)
    );
    assert_eq!(
        u128::from(difference) + u128::from(b) + u128::from(incoming),
        u128::from(a) + radix * u128::from(borrow)
    );
    kani::cover!(incoming && carry);
    kani::cover!(incoming && !carry);
    kani::cover!(!incoming && carry);
    kani::cover!(!incoming && !carry);
    kani::cover!(incoming && borrow);
    kani::cover!(incoming && !borrow);
    kani::cover!(!incoming && borrow);
    kani::cover!(!incoming && !borrow);
}

#[kani::proof]
fn exact_u64_trailing_zeros_divisibility() {
    let a: u64 = kani::any();
    let k: u32 = kani::any_where(|k| *k <= 64);
    let bits = a.trailing_zeros();
    let mask = (1u128 << k) - 1;
    assert!(bits <= 64);
    // A power of two divides the value exactly when none of its low k bits is set.
    assert_eq!(u128::from(a) & mask == 0, k <= bits);
    kani::cover!(a == 0 && k == 64);
    kani::cover!(a == 1 && k == 1);
    kani::cover!(a == 1 << 63 && k == 63);
    kani::cover!(a == 1 << 63 && k == 64);
}

#[kani::proof]
#[kani::unwind(10)]
fn rposition_fresh_middle_widths() {
    let words: [u64; 7] = kani::any();
    let len: usize = kani::any_where(|n| (5..=7).contains(n));
    check_rposition(&words[..len], 0);
}

#[kani::proof]
#[kani::unwind(12)]
fn slice_next_and_next_back_up_to_eight() {
    let words: [u64; 8] = kani::any();
    let mut first: usize = kani::any_where(|n| *n <= 8);
    let mut end: usize = kani::any_where(|n| first <= *n && *n <= 8);
    let initial_len = end - first;
    let from_back: [bool; 10] = kani::any();
    let mut it = words[first..end].iter();
    for back in from_back {
        let got = if back { it.next_back() } else { it.next() };
        let expected = if first == end {
            None
        } else if back {
            end -= 1;
            Some(end)
        } else {
            let i = first;
            first += 1;
            Some(i)
        };
        match (got, expected) {
            (Some(word), Some(i)) => {
                assert_eq!(std::ptr::from_ref(word), words.as_ptr().wrapping_add(i));
                assert_eq!(*word, words[i]);
            }
            (None, None) => (),
            _ => panic!("incorrect slice iterator endpoint"),
        }
        assert_eq!(it.as_slice().len(), end - first);
        if first != end {
            assert_eq!(it.as_slice().as_ptr(), words.as_ptr().wrapping_add(first));
        }
    }
    kani::cover!(initial_len == 0);
    kani::cover!(initial_len == 8 && from_back[0] && !from_back[1]);
    kani::cover!(initial_len == 8 && !from_back[0] && from_back[1]);
}
