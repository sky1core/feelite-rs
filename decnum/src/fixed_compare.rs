// SPDX-License-Identifier: Apache-2.0
use std::cmp::Ordering;

use crate::{
    Uint256,
    decimal_limb::{POWER10_CHUNK_DIGITS, coefficient_u128, power10_u128, small_power10},
    fixed_exact::ExactDecimalRef,
    payload::{read_u128, read_uint256},
};

#[doc(hidden)]
#[inline]
pub fn fixed_parts_order(a: (Uint256, i64, bool), b: (Uint256, i64, bool)) -> i8 {
    let (a, ae, an) = a;
    let (b, be, bn) = b;
    exact_decimal_order(
        ExactDecimalRef::from_wide(&a.0, ae, an),
        ExactDecimalRef::from_wide(&b.0, be, bn),
    )
}

#[inline(always)]
pub fn narrow_decimal_order(a: ([u64; 2], i32, bool), b: ([u64; 2], i32, bool)) -> i8 {
    let ([a_lo, a_hi], ae, an) = a;
    let ([b_lo, b_hi], be, bn) = b;
    let a = coefficient_u128(a_lo, a_hi);
    let b = coefficient_u128(b_lo, b_hi);
    match comparison_plan(a == 0, i64::from(ae), an, b == 0, i64::from(be), bn) {
        ComparisonPlan::Decided(order) => order,
        ComparisonPlan::SameExponent => signed_order(scaled_narrow_order(a, 0, b), an),
        ComparisonPlan::Magnitude {
            gap,
            swapped,
            reverse,
        } => {
            let (high, low) = if swapped { (b, a) } else { (a, b) };
            signed_order(scaled_narrow_order(high, gap, low), reverse)
        }
    }
}

#[inline(always)]
pub fn exact_decimal_order(a: ExactDecimalRef<'_>, b: ExactDecimalRef<'_>) -> i8 {
    let (a, ae, an) = a.parts();
    let (b, be, bn) = b.parts();
    match comparison_plan(a.is_empty(), ae, an, b.is_empty(), be, bn) {
        ComparisonPlan::Decided(order) => order,
        ComparisonPlan::SameExponent => signed_order(magnitude_order(a, 0, b), an),
        ComparisonPlan::Magnitude {
            gap,
            swapped,
            reverse,
        } => {
            let (high, low) = if swapped { (b, a) } else { (a, b) };
            signed_order(magnitude_order(high, gap, low), reverse)
        }
    }
}

#[inline(always)]
fn magnitude_order(high: &[u64], gap: u64, low: &[u64]) -> i8 {
    if high.len() <= 2 && low.len() <= 2 {
        scaled_narrow_order(read_u128(high), gap, read_u128(low))
    } else {
        scaled_wide_order(high, gap, low)
    }
}

enum ComparisonPlan {
    Decided(i8),
    SameExponent,
    Magnitude {
        gap: u64,
        swapped: bool,
        reverse: bool,
    },
}

#[inline]
fn comparison_plan(
    a_zero: bool,
    ae: i64,
    an: bool,
    b_zero: bool,
    be: i64,
    bn: bool,
) -> ComparisonPlan {
    if an != bn || a_zero || b_zero {
        return ComparisonPlan::Decided(ordering_sign(sign(a_zero, an).cmp(&sign(b_zero, bn))));
    }
    if ae == be {
        return ComparisonPlan::SameExponent;
    }
    let swapped = ae < be;
    ComparisonPlan::Magnitude {
        gap: ae.abs_diff(be),
        swapped,
        reverse: an ^ swapped,
    }
}

#[inline]
fn sign(zero: bool, negative: bool) -> i8 {
    if zero {
        0
    } else if negative {
        -1
    } else {
        1
    }
}

#[inline]
fn ordering_sign(order: Ordering) -> i8 {
    match order {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

#[inline]
fn signed_order(order: i8, reverse: bool) -> i8 {
    if reverse { -order } else { order }
}

#[inline(always)]
fn scaled_narrow_order(high: u128, gap: u64, low: u128) -> i8 {
    if gap == 0 {
        return ordering_sign(high.cmp(&low));
    }
    if gap > 2 * u64::from(POWER10_CHUNK_DIGITS) {
        return if high == 0 {
            ordering_sign(high.cmp(&low))
        } else {
            1
        };
    }
    let gap = gap as u32;
    if gap <= POWER10_CHUNK_DIGITS && high <= u128::from(u64::MAX) {
        let (lo, hi) = (high as u64).carrying_mul_add(small_power10(gap), 0, 0);
        return ordering_sign(coefficient_u128(lo, hi).cmp(&low));
    }
    match high.checked_mul(power10_u128(gap)) {
        Some(aligned) => ordering_sign(aligned.cmp(&low)),
        None => 1,
    }
}

fn scaled_wide_order(high: &[u64], gap: u64, low: &[u64]) -> i8 {
    let (aligned, fits) = read_uint256(high).scale(gap);
    if fits {
        aligned.cmp_mag(read_uint256(low))
    } else {
        1
    }
}

#[cfg(test)]
#[test]
fn fixed_payload_order_is_total_at_signed_extremes() {
    let zero = (Uint256([0; 4]), i64::MIN, true);
    let tiny = (Uint256([u64::MAX; 4]), i64::MIN, false);
    let huge = (Uint256([1, 0, 0, 0]), i64::MAX, false);
    assert_eq!(fixed_parts_order(zero, tiny), -1);
    assert_eq!(fixed_parts_order(tiny, huge), -1);
    assert_eq!(fixed_parts_order(huge, tiny), 1);
    let a = (Uint256([0, 0, 1, 0]), 0, false);
    let equal = (Uint256([0, 0, 10, 0]), -1, false);
    let more = (Uint256([1, 0, 10, 0]), -1, false);
    assert_eq!(fixed_parts_order(a, equal), 0);
    assert_eq!(fixed_parts_order(a, more), -1);
    assert_eq!(
        fixed_parts_order((a.0, a.1, true), (more.0, more.1, true)),
        1
    );
}

#[cfg(test)]
#[test]
fn fixed_order_handles_alignment_overflow_and_large_exponent_gaps() {
    for (coefficient, exp, expected) in [(1, 77, -1), (2, 77, 1), (1, 78, 1)] {
        for (negative, sign) in [(false, 1), (true, -1)] {
            let approach = (Uint256([coefficient, 0, 0, 0]), exp, negative);
            let maximum = (Uint256([u64::MAX; 4]), 0, negative);
            assert_eq!(fixed_parts_order(approach, maximum), expected * sign);
            assert_eq!(fixed_parts_order(maximum, approach), -expected * sign);
        }
    }
    let tiny = (Uint256([u64::MAX; 4]), i64::MIN, false);
    let huge = (Uint256([1, 0, 0, 0]), i64::MAX, false);
    assert_eq!(fixed_parts_order(tiny, huge), -1);
}

#[cfg(kani)]
mod comparison_kani {
    use super::fixed_parts_order;
    use crate::Uint256;
    use core::cmp::Ordering;

    #[kani::proof]
    #[kani::unwind(5)]
    fn compact_decimal_order_matches_common_quantum() {
        let a: u8 = kani::any();
        let b = if kani::any() { 1u8 } else { 10u8 };
        let (a_tenths, b_tenths, a_neg, b_neg): (bool, bool, bool, bool) = kani::any();
        let ax = (
            Uint256([u64::from(a), 0, 0, 0]),
            if a_tenths { -1 } else { 0 },
            a_neg,
        );
        let bx = (
            Uint256([u64::from(b), 0, 0, 0]),
            if b_tenths { -1 } else { 0 },
            b_neg,
        );
        let signed_tenths = |c: u8, tenths: bool, negative: bool| {
            let magnitude = i16::from(c) * if tenths { 1 } else { 10 };
            if negative { -magnitude } else { magnitude }
        };
        let expected =
            match signed_tenths(a, a_tenths, a_neg).cmp(&signed_tenths(b, b_tenths, b_neg)) {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            };
        let order = fixed_parts_order(ax, bx);
        assert_eq!(order, expected);
        kani::cover!(a > 0 && a_tenths != b_tenths && order == 0);
        kani::cover!(a > 0 && a_tenths != b_tenths && a_neg && b_neg && order == -1);
    }
}

#[cfg(kani)]
mod narrow_equivalence {
    use super::{narrow_decimal_order, scaled_narrow_order};
    use crate::Uint256;
    use crate::proven_reference::{reference_cmp, reference_order, reference_scale};
    use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

    fn words(coefficient: u128) -> [u64; 4] {
        [coefficient as u64, (coefficient >> 64) as u64, 0, 0]
    }

    fn coefficient(words: [u64; 4]) -> u128 {
        (u128::from(words[1]) << 64) | u128::from(words[0])
    }

    fn scaled_order_via_reference(high: u128, gap: u64, low: u128) -> i8 {
        if gap == 0 {
            return reference_cmp(words(high), words(low));
        }
        let (aligned, fits) = reference_scale(words(high), gap);
        if fits {
            reference_cmp(aligned, words(low))
        } else {
            1
        }
    }

    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(super::scaled_narrow_order, scaled_order_via_reference)]
    #[kani::stub(
        crate::proven_reference::reference_scale,
        crate::proven_reference::product_equivalence::reference_scale_stub
    )]
    fn narrow_entry_matches_reference() {
        let (a, b): (([u64; 2], i32, bool), ([u64; 2], i32, bool)) = kani::any();
        let to_reference = |([lo, hi], exponent, negative): ([u64; 2], i32, bool)| {
            (Uint256([lo, hi, 0, 0]), i64::from(exponent), negative)
        };
        let expected = reference_order(to_reference(a), to_reference(b));
        assert_eq!(narrow_decimal_order(a, b), expected);
        kani::cover!(a.1 > b.1 && a.2 && b.2 && expected == -1);
        kani::cover!(a.1 < b.1 && !a.2 && !b.2 && expected == 1);
        kani::cover!(a.0[0] == 0 && a.0[1] == 0 && a.2 && expected == 0);
    }

    fn narrow_dispatch(high: u128, _: u64, low: u128) -> i8 {
        assert!(high != 0 && low != 0);
        -1
    }

    fn wide_dispatch(high: &[u64], _: u64, low: &[u64]) -> i8 {
        assert!(high.len() > 2 || low.len() > 2);
        1
    }

    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(super::scaled_narrow_order, narrow_dispatch)]
    #[kani::stub(super::scaled_wide_order, wide_dispatch)]
    fn exact_order_dispatches_by_coefficient_width() {
        let a: [u64; 4] = kani::any();
        let b: [u64; 4] = kani::any();
        kani::assume(a[0] | a[1] | a[2] | a[3] != 0);
        kani::assume(b[0] | b[1] | b[2] | b[3] != 0);
        let order = super::fixed_parts_order((Uint256(a), 1, false), (Uint256(b), 0, false));
        let a_wide = a[2] != 0 || a[3] != 0;
        let b_wide = b[2] != 0 || b[3] != 0;
        assert_eq!(order, if a_wide || b_wide { 1 } else { -1 });
        kani::cover!(a[1] != 0 && b[1] != 0 && !a_wide && !b_wide);
        kani::cover!(a[2] != 0 && a[3] == 0 && !b_wide);
        kani::cover!(b[2] != 0 && b[3] == 0 && !a_wide);
    }

    const POWERS_OF_TEN: [u128; 39] = {
        let mut powers = [1; 39];
        let mut gap = 1;
        while gap < powers.len() {
            powers[gap] = 10u128.pow(gap as u32);
            gap += 1;
        }
        powers
    };

    static MULTIPLICAND: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];
    static FACTOR: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];
    static PRODUCT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
    static PRODUCT_FITS_WIDE: AtomicBool = AtomicBool::new(false);
    static WORD_PRODUCT: AtomicBool = AtomicBool::new(false);

    fn load_words(words: &[AtomicU64; 2]) -> u128 {
        coefficient([words[0].load(Relaxed), words[1].load(Relaxed), 0, 0])
    }

    fn save_words(words: &[AtomicU64; 2], value: u128) {
        words[0].store(value as u64, Relaxed);
        words[1].store((value >> 64) as u64, Relaxed);
    }

    fn multiply_words_stub(high: u64, factor: u64, carry: u64, add: u64) -> (u64, u64) {
        assert!(WORD_PRODUCT.load(Relaxed));
        assert_eq!(u128::from(high), load_words(&MULTIPLICAND));
        assert_eq!(u128::from(factor), load_words(&FACTOR));
        assert_eq!((carry, add), (0, 0));
        (PRODUCT[0].load(Relaxed), PRODUCT[1].load(Relaxed))
    }

    fn checked_mul_double_word_stub(high: u128, factor: u128) -> Option<u128> {
        assert!(!WORD_PRODUCT.load(Relaxed));
        assert!(high == load_words(&MULTIPLICAND));
        assert!(factor == load_words(&FACTOR));
        let aligned = PRODUCT.each_ref().map(|word| word.load(Relaxed));
        (PRODUCT_FITS_WIDE.load(Relaxed) && aligned[2] == 0 && aligned[3] == 0)
            .then(|| coefficient(aligned))
    }

    fn reference_scale_for_projection(high: [u64; 4], gap: u64) -> ([u64; 4], bool) {
        if gap >= 39 {
            assert!(POWERS_OF_TEN[38] > u128::MAX / 10);
            if Uint256(high).is_zero() {
                return (high, true);
            }
            let aligned: [u64; 4] = kani::any();
            let fits: bool = kani::any();
            kani::assume(!fits || aligned[2] != 0 || aligned[3] != 0);
            return (aligned, fits);
        }
        (
            PRODUCT.each_ref().map(|word| word.load(Relaxed)),
            PRODUCT_FITS_WIDE.load(Relaxed),
        )
    }

    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(u64::carrying_mul_add, multiply_words_stub)]
    #[kani::stub(u128::checked_mul, checked_mul_double_word_stub)]
    #[kani::stub(
        crate::proven_reference::reference_scale,
        reference_scale_for_projection
    )]
    fn narrow_scaled_order_matches_reference_projection() {
        let (high, low, gap): (u128, u128, u64) = kani::any();
        if gap == 0 {
            let expected = scaled_order_via_reference(high, gap, low);
            assert_eq!(scaled_narrow_order(high, gap, low), expected);
            kani::cover!(expected == 0);
        } else if gap >= 39 {
            let expected = scaled_order_via_reference(high, gap, low);
            assert_eq!(scaled_narrow_order(high, gap, low), expected);
            kani::cover!(gap == u64::MAX && high != 0);
            kani::cover!(gap == u64::MAX && high == 0 && low != 0);
        } else {
            let word_product = gap <= 19 && high <= u128::from(u64::MAX);
            let aligned: [u64; 4] = if word_product {
                [kani::any(), kani::any(), 0, 0]
            } else {
                kani::any()
            };
            let fits = word_product || kani::any::<bool>();
            save_words(&MULTIPLICAND, high);
            save_words(&FACTOR, POWERS_OF_TEN[gap as usize]);
            for (word, value) in PRODUCT.iter().zip(aligned) {
                word.store(value, Relaxed);
            }
            PRODUCT_FITS_WIDE.store(fits, Relaxed);
            WORD_PRODUCT.store(word_product, Relaxed);
            let expected = scaled_order_via_reference(high, gap, low);
            assert_eq!(scaled_narrow_order(high, gap, low), expected);
            kani::cover!(word_product && gap == 19 && expected == 0);
            kani::cover!(!word_product && gap == 38 && fits && expected == 0);
            kani::cover!(!word_product && gap == 38 && !fits);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::decimal_limbs;

    type Operand = (Uint256, i64, bool);

    fn compare(a: Operand, b: Operand) -> i8 {
        fn view<'a>(input: &'a Operand, narrow_words: &'a [u64; 2]) -> ExactDecimalRef<'a> {
            let (coefficient, exponent, negative) = input;
            if coefficient.0[2..] == [0, 0] {
                ExactDecimalRef::from_narrow(narrow_words, *exponent, *negative)
            } else {
                ExactDecimalRef::from_wide(&coefficient.0, *exponent, *negative)
            }
        }
        let (Uint256([a_lo, a_hi, ..]), _, _) = a;
        let (Uint256([b_lo, b_hi, ..]), _, _) = b;
        let a_narrow = [a_lo, a_hi];
        let b_narrow = [b_lo, b_hi];
        let order = exact_decimal_order(view(&a, &a_narrow), view(&b, &b_narrow));
        if a.0.0[2..] == [0, 0]
            && b.0.0[2..] == [0, 0]
            && let (Ok(ae), Ok(be)) = (i32::try_from(a.1), i32::try_from(b.1))
        {
            assert_eq!(
                narrow_decimal_order((a_narrow, ae, a.2), (b_narrow, be, b.2)),
                order
            );
        }
        order
    }

    #[test]
    fn exact_decimal_order_matches_signed_boundary_values() {
        let [zero, one, two, three, four, thirty] =
            [0, 1, 2, 3, 4, 30].map(|value| Uint256([value, 0, 0, 0]));
        let max_word = Uint256([u64::MAX, 0, 0, 0]);
        let max_double = Uint256([u64::MAX, u64::MAX, 0, 0]);
        let max_triple = Uint256([u64::MAX, u64::MAX, u64::MAX, 0]);
        let max_quad = Uint256([u64::MAX; 4]);
        let ten_to = |places| read_uint256(&decimal_limbs(&format!("1{}", "0".repeat(places))));

        for (a, ae, b, be, magnitude_order) in [
            (max_word, 0, Uint256([0, 1, 0, 0]), 0, -1),
            (max_double, 0, Uint256([0, 0, 1, 0]), 0, -1),
            (max_triple, 0, Uint256([0, 0, 0, 1]), 0, -1),
            (three, 1, thirty, 0, 0),
            (one, 19, ten_to(19), 0, 0),
            (two, 19, max_word, 0, 1),
            (one, 38, ten_to(38), 0, 0),
            (four, 38, max_double, 0, 1),
            (one, 39, max_double, 0, 1),
            (one, 39, ten_to(39), 0, 0),
            (one, 77, ten_to(77), 0, 0),
            (one, 77, max_quad, 0, -1),
            (two, 77, max_quad, 0, 1),
        ] {
            for (an, bn, expected) in [
                (false, false, magnitude_order),
                (true, true, -magnitude_order),
                (true, false, -1),
                (false, true, 1),
            ] {
                let (a, b) = ((a, ae, an), (b, be, bn));
                assert_eq!(
                    compare(a, b),
                    expected,
                    "{:?} vs {:?}",
                    (a.0.0, ae, an),
                    (b.0.0, be, bn)
                );
                assert_eq!(compare(b, a), -expected);
            }
        }
        for sign in [false, true] {
            let a = (zero, i64::MIN, sign);
            assert_eq!(compare(a, (zero, i64::MAX, !sign)), 0);
            assert_eq!(compare(a, (one, i64::MIN, false)), -1);
            assert_eq!(compare(a, (one, i64::MIN, true)), 1);
        }
    }

    #[test]
    fn exact_decimal_order_matches_independent_decimal_order() {
        let mut state = 0x8f2b_4167_d934_a5c1_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let coefficient = |next: &mut dyn FnMut() -> u64| {
            let mut text = [b'0'; 77];
            let len = (next() % 78) as usize;
            if len != 0 {
                text[0] = b'1' + (next() % 9) as u8;
                for digit in &mut text[1..len] {
                    *digit = b'0' + (next() % 10) as u8;
                }
            }
            (text, len)
        };
        let operand = |digits: &[u8], exponent, negative| {
            let text = core::str::from_utf8(digits).unwrap();
            (read_uint256(&decimal_limbs(text)), exponent, negative)
        };
        let sign = |len, negative| -> i8 {
            if len == 0 {
                0
            } else if negative {
                -1
            } else {
                1
            }
        };
        for case in 0..1_000_000 {
            let ae = next() as i64;
            let be = match next() % 4 {
                0 => ae,
                1 => next() as i64,
                _ => ae.saturating_add((next() % 161) as i64 - 80),
            };
            let (a_digits, a_len) = coefficient(&mut next);
            let (b_digits, b_len) = coefficient(&mut next);
            let (an, bn) = (next() & 1 != 0, next() & 1 != 0);
            let a = operand(&a_digits[..a_len], ae, an);
            let b = operand(&b_digits[..b_len], be, bn);
            let (a_sign, b_sign) = (sign(a_len, an), sign(b_len, bn));
            let expected = if a_sign != b_sign || a_sign == 0 {
                a_sign.cmp(&b_sign) as i8
            } else {
                let a_point = a_len as i128 + i128::from(ae);
                let b_point = b_len as i128 + i128::from(be);
                let order = a_point.cmp(&b_point).then_with(|| a_digits.cmp(&b_digits));
                a_sign * order as i8
            };
            assert_eq!(
                compare(a, b),
                expected,
                "case {case}: {:?} vs {:?}",
                (a.0.0, a.1, a.2),
                (b.0.0, b.1, b.2),
            );
        }
    }
}
