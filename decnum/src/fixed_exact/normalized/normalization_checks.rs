// SPDX-License-Identifier: Apache-2.0

use super::{FixedExactError, normalize_words};

const MIN: i128 = i64::MIN as i128;
const MAX: i128 = i64::MAX as i128;
const EXTERNAL_BOUND: i128 = (1i128 << 64) + 512;
#[cfg(extended_decimal_checks)]
const MASK: u128 = u64::MAX as u128;
type Packet = ([u64; 4], i64, bool);

#[cfg(extended_decimal_checks)]
const fn powers10() -> [[u64; 4]; 78] {
    let mut out = [[0; 4]; 78];
    out[0][0] = 1;
    let mut i = 1;
    while i < 78 {
        let mut carry = 0;
        let mut j = 0;
        while j < 4 {
            let term = out[i - 1][j] as u128 * 10 + carry;
            out[i][j] = (term & MASK) as u64;
            carry = term >> 64;
            j += 1;
        }
        i += 1;
    }
    out
}

#[cfg(extended_decimal_checks)]
const POWERS10: [[u64; 4]; 78] = powers10();

#[cfg(extended_decimal_checks)]
fn expected(c: u64, e: i128, negative: bool) -> Option<Packet> {
    if c == 0 {
        return Some(([0; 4], 0, false));
    }
    let mut reduced = c;
    let mut p = e;
    // At most nineteen factors of ten fit in a nonzero u64.
    while p < MAX && reduced % 10 == 0 {
        reduced /= 10;
        p += 1;
    }
    if p < MIN {
        return None;
    }
    if p <= MAX {
        return Some(([reduced, 0, 0, 0], p as i64, negative));
    }
    // MAX gives the least possible coefficient among storable exponents.
    // If even that exceeds four words, no representation exists.
    let places = p - MAX;
    if places >= POWERS10.len() as i128 {
        return None;
    }
    let factor = POWERS10[places as usize];
    let mut result = [0; 4];
    let mut carry = 0;
    for i in 0..4 {
        let term = u128::from(factor[i]) * u128::from(reduced) + carry;
        result[i] = (term & MASK) as u64;
        carry = term >> 64;
    }
    if carry == 0 {
        Some((result, i64::MAX, negative))
    } else {
        None
    }
}

fn actual(words: &mut [u64], exponent: i128, negative: bool) -> Result<Packet, FixedExactError> {
    normalize_words(words, &mut [0; 8], exponent, negative)
        .map(|v| (v.coefficient.0, v.exponent, v.negative))
}

fn same(a: Result<Packet, FixedExactError>, b: Result<Packet, FixedExactError>) {
    match (a, b) {
        (Ok((a, ae, an)), Ok((b, be, bn))) => {
            assert_eq!(a[0], b[0]);
            assert_eq!(a[1], b[1]);
            assert_eq!(a[2], b[2]);
            assert_eq!(a[3], b[3]);
            assert_eq!(ae, be);
            assert_eq!(an, bn);
        }
        (Err(FixedExactError::Unrepresentable), Err(FixedExactError::Unrepresentable)) => {}
        _ => panic!("normalization success/refusal differs"),
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn normalize_empty() {
    let e: i128 = kani::any();
    let negative = kani::any();
    kani::assume((-EXTERNAL_BOUND..=EXTERNAL_BOUND).contains(&e));
    same(actual(&mut [], e, negative), Ok(([0; 4], 0, false)));
    kani::cover!(e < MIN && negative);
    kani::cover!(e > MAX && !negative);
    kani::cover!((MIN..=MAX).contains(&e));
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(24)]
#[kani::solver(kissat)]
fn normalize_one_word_coefficient() {
    let e: i128 = kani::any();
    let c: u64 = kani::any();
    let negative = kani::any();
    kani::assume(c > 0 && (-EXTERNAL_BOUND..=EXTERNAL_BOUND).contains(&e));
    let check = expected(c, e, negative);
    same(
        actual(&mut [c], e, negative),
        check.ok_or(FixedExactError::Unrepresentable),
    );
    kani::cover!(e < MIN && check.is_none());
    kani::cover!(e < MIN && check.is_some());
    kani::cover!(e > MAX && check.is_none());
    kani::cover!(e > MAX && check.is_some());
    kani::cover!(e == MAX && negative);
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(kissat)]
fn normalize_odd_inside() {
    let c = kani::any::<u64>() | 1;
    let e: i64 = kani::any();
    let negative = kani::any();
    same(
        actual(&mut [c], e.into(), negative),
        Ok(([c, 0, 0, 0], e, negative)),
    );
    kani::cover!(e == i64::MIN && negative);
    kani::cover!(e == i64::MAX && !negative);
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(kissat)]
fn normalize_odd_below() {
    let e: i128 = kani::any();
    let c = kani::any::<u64>() | 1;
    let negative = kani::any();
    kani::assume((-EXTERNAL_BOUND..MIN).contains(&e));
    same(
        actual(&mut [c], e, negative),
        Err(FixedExactError::Unrepresentable),
    );
    kani::cover!(e == MIN - 1 && negative);
    kani::cover!(e == -EXTERNAL_BOUND);
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(11)]
#[kani::solver(kissat)]
fn normalize_value_pair() {
    let n: u32 = kani::any();
    let e: i64 = kani::any();
    let negative = kani::any();
    kani::assume(n > 0 && n % 10 != 0);
    let n = u64::from(n);
    let a = actual(&mut [n], e.into(), negative);
    let b = actual(&mut [n * 10], i128::from(e) - 1, negative);
    same(a, b);
    kani::cover!(e == i64::MIN && negative);
    kani::cover!(e == i64::MAX && !negative);
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::solver(kissat)]
fn normalize_odd_upper_pad() {
    let n = kani::any::<u64>() | 1;
    let negative = kani::any();
    // All odd words at this just-outside exponent. 1e5*n fits in u128.
    let v = u128::from(n) * 100_000;
    let want = ([v as u64, (v >> 64) as u64, 0, 0], i64::MAX, negative);
    same(actual(&mut [n], MAX + 5, negative), Ok(want));
    kani::cover!(v >> 64 == 0);
    kani::cover!(v >> 64 != 0 && negative);
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(kissat)]
fn normalize_odd_two_words() {
    let lo = kani::any::<u64>() | 1;
    let hi: u64 = kani::any();
    let e: i64 = kani::any();
    let negative = kani::any();
    kani::assume(hi != 0);
    same(
        actual(&mut [lo, hi], e.into(), negative),
        Ok(([lo, hi, 0, 0], e, negative)),
    );
    kani::cover!(hi == u64::MAX && e == i64::MIN && negative);
    kani::cover!(e == i64::MAX && !negative);
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(3)]
#[kani::solver(kissat)]
fn normalize_value_pair_small() {
    let n = u64::from(kani::any::<u8>() & 7);
    let negative: bool = kani::any();
    let e: i64 = kani::any();
    kani::assume(n != 0);
    let a = actual(&mut [n], e.into(), negative);
    let b = actual(&mut [n * 10], i128::from(e) - 1, negative);
    same(a, b);
    kani::cover!(e == i64::MIN && negative);
    kani::cover!(e == i64::MAX && !negative);
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(3)]
#[kani::solver(kissat)]
fn normalize_lower_exponent_by_stripping_zero() {
    let n = u64::from(kani::any::<u8>() & 7);
    let negative: bool = kani::any();
    kani::assume(n != 0);
    same(
        actual(&mut [10 * n], MIN - 1, negative),
        Ok(([n, 0, 0, 0], i64::MIN, negative)),
    );
    kani::cover!(n == 7 && negative);
    kani::cover!(n == 1 && !negative);
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(3)]
#[kani::solver(kissat)]
fn normalize_value_pair_unit() {
    let negative: bool = kani::any();
    let e: i64 = kani::any();
    same(
        actual(&mut [1], e.into(), negative),
        actual(&mut [10], i128::from(e) - 1, negative),
    );
    kani::cover!(e == i64::MIN && negative);
    kani::cover!(e == i64::MAX && !negative);
}

#[kani::proof]
#[kani::unwind(3)]
#[kani::solver(kissat)]
fn normalize_pair_at_lower_limit() {
    let negative: bool = kani::any();
    let want = Ok(([1, 0, 0, 0], i64::MIN, negative));
    same(actual(&mut [1], MIN, negative), want);
    same(actual(&mut [10], MIN - 1, negative), want);
    same(
        actual(&mut [1], MIN - 1, negative),
        Err(FixedExactError::Unrepresentable),
    );
    same(
        actual(&mut [10], MIN - 2, negative),
        Err(FixedExactError::Unrepresentable),
    );
    kani::cover!(negative);
    kani::cover!(!negative);
}

#[kani::proof]
#[kani::unwind(3)]
#[kani::solver(kissat)]
fn normalize_any_word_at_upper_limits() {
    let c: u64 = kani::any();
    let negative: bool = kani::any();
    let outside: bool = kani::any();
    kani::assume(c > 0);
    let e = if outside { MAX + 78 } else { MAX };
    // At MAX no padding is necessary; at MAX+78 even 1*10^78 exceeds 256 bits.
    let want = if outside {
        Err(FixedExactError::Unrepresentable)
    } else {
        Ok(([c, 0, 0, 0], i64::MAX, negative))
    };
    same(actual(&mut [c], e, negative), want);
    kani::cover!(outside && c == 1);
    kani::cover!(!outside && c == u64::MAX && negative);
}

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(4)]
#[kani::solver(kissat)]
fn normalize_one_exact_factor() {
    let k = kani::any::<u64>() | 1;
    let negative: bool = kani::any();
    let e: i64 = kani::any();
    kani::assume(k <= u64::MAX / 10);
    let a = actual(&mut [k], i128::from(e), negative);
    let b = actual(&mut [10 * k], i128::from(e) - 1, negative);
    same(a, Ok(([k, 0, 0, 0], e, negative)));
    same(b, a);
    kani::cover!(e == i64::MIN && negative);
    kani::cover!(e == i64::MAX && !negative);
}

// For nonzero one-word coefficients, at most 19 decimal zeroes
// can be removed. Adding >77 zeroes cannot fit any 256-bit coefficient.
#[cfg(extended_decimal_checks)]
macro_rules! normalize_outcome_cover {
    ($result:ident, ok) => {
        kani::cover!($result.is_ok());
    };
    ($result:ident, unrepresentable) => {
        kani::cover!(matches!(&$result, Err(FixedExactError::Unrepresentable)));
    };
}

#[cfg(extended_decimal_checks)]
macro_rules! normalize_exponent_harness {
    ($name:ident, $lower:expr, $upper:expr; $($outcome:ident),+ $(,)?) => {
        #[kani::proof]
        #[kani::unwind(24)]
        #[kani::solver(kissat)]
        fn $name() {
            let (c, e, negative): (u64, i128, bool) = kani::any();
            kani::assume(c != 0 && ($lower..=$upper).contains(&e));
            let reference = expected(c, e, negative);
            let actual_result = actual(&mut [c], e, negative);
            $(normalize_outcome_cover!(actual_result, $outcome);)+
            same(actual_result, reference.ok_or(FixedExactError::Unrepresentable));
            kani::cover!(e == $lower && negative);
            kani::cover!(e == $upper && !negative);
            kani::cover!(c == u64::MAX);
            kani::cover!(c == 10);
        }
    };
}

#[cfg(extended_decimal_checks)]
normalize_exponent_harness!(normalize_far_below, -EXTERNAL_BOUND, MIN - 20; unrepresentable);
#[cfg(extended_decimal_checks)]
normalize_exponent_harness!(normalize_near_below, MIN - 19, MIN - 1; ok, unrepresentable);
#[cfg(extended_decimal_checks)]
normalize_exponent_harness!(normalize_stored_exp, MIN, MAX; ok);
#[cfg(extended_decimal_checks)]
normalize_exponent_harness!(normalize_near_above, MAX + 1, MAX + 77; ok, unrepresentable);
#[cfg(extended_decimal_checks)]
normalize_exponent_harness!(normalize_far_above, MAX + 78, EXTERNAL_BOUND; unrepresentable);

#[cfg(extended_decimal_checks)]
#[kani::proof]
#[kani::unwind(24)]
#[kani::solver(kissat)]
fn normalize_pair_full_domain() {
    let (n, e, k, negative): (u64, i128, u8, bool) = kani::any();
    kani::assume(n != 0 && (-EXTERNAL_BOUND..=EXTERNAL_BOUND).contains(&e) && k <= 19);
    // 10^k fits one word; the product is formed in u128 before a
    // narrowing check, and must satisfy the one-word domain on both sides.
    let scale = u128::from(POWERS10[k as usize][0]);
    let padded = u128::from(n) * scale;
    let other = e - i128::from(k);
    kani::assume(padded <= MASK && other >= -EXTERNAL_BOUND);
    let a = actual(&mut [n], e, negative);
    let b = actual(&mut [padded as u64], other, negative);
    kani::cover!(k != 0 && a.is_ok() && b.is_ok());
    kani::cover!(k != 0 && a.is_err() && b.is_err());
    same(a, b);
    kani::cover!(k == 19 && e == MIN && negative);
    kani::cover!(k > 0 && e > MAX && !negative);
    kani::cover!(k > 0 && e < MIN);
}

// For e <= MIN-20, even 19 factors of ten cannot give a stored exponent.
// Partition by two-adic valuation to reduce loop unrolling without omitting
// any u64: the odd lane is already a gate harness; the others are opt-in.
#[cfg(extended_decimal_checks)]
macro_rules! normalize_far_below_valuation {
    ($name:ident, $min:expr, $max:expr, $unwind:literal) => {
        #[kani::proof]
        #[kani::unwind($unwind)]
        #[kani::solver(kissat)]
        fn $name() {
            let (c, e, negative): (u64, i128, bool) = kani::any();
            kani::assume(c != 0 && (-EXTERNAL_BOUND..=MIN - 20).contains(&e));
            let v2 = c.trailing_zeros();
            kani::assume(($min..=$max).contains(&v2));
            let out = actual(&mut [c], e, negative);
            kani::cover!(e == -EXTERNAL_BOUND && out.is_err());
            kani::cover!(e == MIN - 20 && negative && out.is_err());
            same(out, Err(FixedExactError::Unrepresentable));
        }
    };
}

#[cfg(extended_decimal_checks)]
normalize_far_below_valuation!(normalize_far_below_v2_01_03, 1, 3, 6);
#[cfg(extended_decimal_checks)]
normalize_far_below_valuation!(normalize_far_below_v2_04_07, 4, 7, 9);
#[cfg(extended_decimal_checks)]
normalize_far_below_valuation!(normalize_far_below_v2_08_11, 8, 11, 13);
#[cfg(extended_decimal_checks)]
normalize_far_below_valuation!(normalize_far_below_v2_12_15, 12, 15, 17);
#[cfg(extended_decimal_checks)]
normalize_far_below_valuation!(normalize_far_below_v2_16_19, 16, 19, 21);
#[cfg(extended_decimal_checks)]
normalize_far_below_valuation!(normalize_far_below_v2_20_63, 20, 63, 21);

fn unexpected_division(_: &[u64], _: u64, _: &mut [u64]) -> u64 {
    panic!("no decimal factor can be removed")
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(crate::div_word::div_word, unexpected_division)]
fn irreducible_wide_coefficient_is_rejected() {
    let mut words: [u64; 8] = kani::any();
    let n = usize::from(kani::any::<u8>());
    kani::assume((5..=8).contains(&n));
    kani::assume(words[n - 1] != 0);
    let e: i128 = kani::any();
    kani::assume((-(1i128 << 64)..=1i128 << 64).contains(&e));
    kani::assume(words[0] & 1 == 1 || e >= MAX);
    let negative: bool = kani::any();
    same(
        actual(&mut words[..n], e, negative),
        Err(FixedExactError::Unrepresentable),
    );
    kani::cover!(n == 5 && e == 0 && negative);
    kani::cover!(n == 8 && e < MIN && !negative);
    kani::cover!(e == MAX && words[0] == 0);
    kani::cover!(e > MAX && words[0] & 1 == 0);
}

const fn append_digits(mut words: [u64; 8], digit: u64, count: usize) -> [u64; 8] {
    let mut position = 0;
    while position < count {
        let mut carry = digit as u128;
        let mut index = 0;
        while index < words.len() {
            let next = words[index] as u128 * 10 + carry;
            words[index] = next as u64;
            carry = next >> 64;
            index += 1;
        }
        assert!(carry == 0);
        position += 1;
    }
    words
}

fn check_padded_product(coefficient: [u64; 4], exponent: i64, negative: bool) {
    use super::{FixedExactDecimal, FixedExactOperation, fixed_decimal_arithmetic};
    use crate::Uint256;

    const TEN77: [u64; 8] = append_digits([1, 0, 0, 0, 0, 0, 0, 0], 0, 77);
    let [a, b, c, d, 0, 0, 0, 0] = TEN77 else {
        unreachable!()
    };
    let right_negative: bool = kani::any();
    let left =
        FixedExactDecimal::from_parts(Uint256(coefficient), exponent, negative != right_negative);
    let padded = FixedExactDecimal::from_parts(Uint256([a, b, c, d]), -77, right_negative);
    let unit = FixedExactDecimal::from_parts(Uint256([1, 0, 0, 0]), 0, right_negative);
    for right in [padded, unit] {
        same(
            fixed_decimal_arithmetic(FixedExactOperation::Multiply, left, right)
                .map(|v| (v.coefficient.0, v.exponent, v.negative)),
            Ok((coefficient, exponent, negative)),
        );
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn normalize_padded_product_in_range() {
    const VALUE: [u64; 8] = append_digits([0; 8], 9, 74);
    const FULL: [u64; 8] = append_digits(VALUE, 0, 77);
    let negative: bool = kani::any();
    let mut words = FULL;
    let [a, b, c, d, 0, 0, 0, 0] = VALUE else {
        unreachable!()
    };
    same(
        actual(&mut words, -77, negative),
        Ok(([a, b, c, d], 0, negative)),
    );
    check_padded_product([a, b, c, d], 0, negative);
    kani::cover!(negative);
    kani::cover!(!negative);
}

#[kani::proof]
#[kani::unwind(9)]
fn normalize_padded_maximum_at_min_exponent() {
    const M: u64 = u64::MAX;
    const FULL: [u64; 8] = append_digits([M, M, M, M, 0, 0, 0, 0], 0, 77);
    let negative: bool = kani::any();
    let mut words = FULL;
    same(
        actual(&mut words, MIN - 77, negative),
        Ok(([M; 4], i64::MIN, negative)),
    );
    check_padded_product([M; 4], i64::MIN, negative);
    kani::cover!(negative);
    kani::cover!(!negative);
}
