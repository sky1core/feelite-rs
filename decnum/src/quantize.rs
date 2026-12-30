// SPDX-License-Identifier: Apache-2.0

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoundingMode {
    HalfEven,
    HalfUp,
    HalfDown,
    AwayFromZero,
    TowardZero,
    Floor,
    Ceil,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn packed_increment(mode: RoundingMode, negative: bool, odd: bool, top: u64, sticky: bool) -> bool {
        if top == 0 && !sticky { false }
        else if matches!(mode, RoundingMode::AwayFromZero) { true }
        else if matches!(mode, RoundingMode::Floor) { negative }
        else if matches!(mode, RoundingMode::Ceil) { !negative }
        else if matches!(mode, RoundingMode::TowardZero) { false }
        else { top > 5 || (top == 5 && (sticky || matches!(mode, RoundingMode::HalfUp) || (matches!(mode, RoundingMode::HalfEven) && odd))) }
    }
    // The supplied leading discarded digit describes the first tenth of
    // the magnitude's fractional displacement from its truncated neighbor.
    pub(crate) closed spec fn decimal_remainder(top: u64, sticky: bool, fraction: int, denominator: int) -> bool {
        0 <= fraction < denominator
            && top as int * denominator <= 10 * fraction < (top as int + 1) * denominator
            && sticky == (10 * fraction != top as int * denominator)
    }

    pub(crate) open spec fn selects_quantum_neighbor(
        mode: RoundingMode, negative: bool, p: int, fraction: int, denominator: int, increment: bool,
    ) -> bool {
        let displacement = if increment { denominator } else { 0int };
        let distance = if increment { denominator - fraction } else { fraction };
        if fraction == 0 { displacement == 0 }
        else {
            match mode {
                RoundingMode::TowardZero => displacement <= fraction,
                RoundingMode::AwayFromZero => fraction <= displacement,
                RoundingMode::Floor => if negative { fraction <= displacement } else { displacement <= fraction },
                RoundingMode::Ceil => if negative { displacement <= fraction } else { fraction <= displacement },
                RoundingMode::HalfEven => crate::round::selects_nearest_even(p, fraction, denominator, increment),
                RoundingMode::HalfUp => distance <= fraction && distance <= denominator - fraction
                    && (fraction == denominator - fraction ==> fraction <= displacement),
                RoundingMode::HalfDown => distance <= fraction && distance <= denominator - fraction
                    && (fraction == denominator - fraction ==> displacement <= fraction),
            }
        }
    }

    proof fn decimal_remainder_order(top: u64, sticky: bool, fraction: int, denominator: int)
        requires decimal_remainder(top, sticky, fraction, denominator),
        ensures
            (fraction == 0) == (top == 0 && !sticky),
            (fraction < denominator - fraction) == (top < 5),
            (fraction == denominator - fraction) == (top == 5 && !sticky),
            (fraction > denominator - fraction) == (top > 5 || top == 5 && sticky),
    {
        reveal(decimal_remainder);
        let t = top as int;
        let d = denominator;
        let r = fraction;
        if t == 0 {
            assert(t * d == 0);
        } else {
            assert(t * d >= d) by (nonlinear_arith) requires t >= 1, d > 0;
        }
        if t < 5 {
            assert((t + 1) * d <= 5 * d) by (nonlinear_arith) requires t < 5, d > 0;
        } else if t > 5 {
            assert(t * d > 5 * d) by (nonlinear_arith) requires t > 5, d > 0;
        } else {
            assert(t * d == 5 * d);
        }
    }

}
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures forall|p: int, fraction: int, denominator: int|
        #[trigger] decimal_remainder(top, sticky, fraction, denominator) && odd == (p % 2 != 0)
            ==> #[trigger] selects_quantum_neighbor(mode, negative, p, fraction, denominator, out),
        forall|p: int, fraction: int, denominator: int, other: bool|
            #[trigger] decimal_remainder(top, sticky, fraction, denominator) && odd == (p % 2 != 0)
                && #[trigger] selects_quantum_neighbor(mode, negative, p, fraction, denominator, other)
                ==> other == out,
))]
pub(crate) fn quantize_increment(
    mode: RoundingMode,
    negative: bool,
    odd: bool,
    top: u64,
    sticky: bool,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|p: int, fraction: int, denominator: int|
            #[trigger] decimal_remainder(top, sticky, fraction, denominator) && odd == (p % 2 != 0)
                implies #[trigger] selects_quantum_neighbor(
                    mode, negative, p, fraction, denominator, packed_increment(mode, negative, odd, top, sticky),
                ) by {
            reveal(decimal_remainder);
            decimal_remainder_order(top, sticky, fraction, denominator);
        }
        assert forall|p: int, fraction: int, denominator: int, other: bool|
            #[trigger] decimal_remainder(top, sticky, fraction, denominator) && odd == (p % 2 != 0)
                && #[trigger] selects_quantum_neighbor(mode, negative, p, fraction, denominator, other)
                implies other == packed_increment(mode, negative, odd, top, sticky) by {
            reveal(decimal_remainder);
            decimal_remainder_order(top, sticky, fraction, denominator);
        }
    }
    if top == 0 && !sticky {
        return false;
    }
    if matches!(mode, RoundingMode::AwayFromZero) {
        return true;
    }
    if matches!(mode, RoundingMode::Floor) {
        return negative;
    }
    if matches!(mode, RoundingMode::Ceil) {
        return !negative;
    }
    if matches!(mode, RoundingMode::TowardZero) {
        return false;
    }
    let at_half = top == 5;
    let above = top > 5 || at_half && sticky;
    if matches!(mode, RoundingMode::HalfEven) {
        crate::round::half_even_increment(above, at_half, odd)
    } else {
        above || at_half && matches!(mode, RoundingMode::HalfUp)
    }
}
#[cfg(verus_keep_ghost)]
verus! {
    proof fn magnitude_keeps_low_parity(words: Seq<u64>)
        requires words.len() > 0,
        ensures crate::payload::magnitude(words) % 2 == (words[0] as int) % 2,
        decreases words.len(),
    {
        use crate::payload::{magnitude, magnitude_recurrence, pow_add, power2, power2_width, power2_zero};
        magnitude_recurrence(words);
        let prefix = words.drop_last();
        if words.len() == 1 {
            magnitude_recurrence(prefix);
            power2_zero();
            assert(words.last() == words[0]);
        } else {
            magnitude_keeps_low_parity(prefix);
            assert(prefix[0] == words[0]);
            let bits = (64 * (words.len() - 1)) as nat;
            let smaller = (bits - 64) as nat;
            pow_add(64, smaller);
            power2_width();
            assert(bits == 64 + smaller);
            let half = 9_223_372_036_854_775_808int * power2(smaller);
            assert(power2(bits) == 2 * half);
            assert((words.last() as int) * power2(bits) == 2 * ((words.last() as int) * half))
                by(nonlinear_arith) requires power2(bits) == 2 * half;
            assert(magnitude(words) % 2 == magnitude(prefix) % 2);
        }
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(odd =>
    requires LIMBS > 0,
    ensures odd == (crate::payload::magnitude(words@) % 2 != 0),
))]
pub(crate) fn retained_coefficient_is_odd<const LIMBS: usize>(words: &[u64; LIMBS]) -> bool {
    let low = words[0];
    #[cfg(verus_keep_ghost)]
    proof! {
        magnitude_keeps_low_parity(words@);
        assert((low & 1u64) != 0 <==> low % 2u64 != 0) by(bit_vector);
    }
    low & 1 != 0
}

use crate::{
    Uint256,
    decimal_discard::DiscardCoefficient,
    fixed_exact::{ExactDecimal, ExactDecimalRef},
};

pub fn quantize_fixed(value: ExactDecimalRef<'_>, target: i64, mode: RoundingMode) -> ExactDecimal {
    let (words, source, negative) = value.parts();
    match words.len() {
        0 => ExactDecimal::ZERO,
        1 => quantize::<u64>(words, source, target, mode, negative),
        2 => quantize::<u128>(words, source, target, mode, negative),
        _ => quantize::<Uint256>(words, source, target, mode, negative),
    }
}

#[inline]
fn quantize<W: DiscardCoefficient>(
    words: &[u64],
    source: i64,
    target: i64,
    mode: RoundingMode,
    negative: bool,
) -> ExactDecimal {
    let mut coefficient = W::read(words);
    let mut exponent = source;
    if target > source {
        let places = (i128::from(target) - i128::from(source)) as u128;
        let (retained, discarded) = coefficient.discard(places);
        coefficient = retained;
        if quantize_increment(
            mode,
            negative,
            coefficient.is_odd(),
            discarded.top(),
            discarded.below_top(),
        ) {
            coefficient = coefficient.add_one().0;
        }
        exponent = target;
    }
    let (coefficient, removed) =
        coefficient.strip_padding((i128::from(i64::MAX) - i128::from(exponent)) as u64);
    coefficient.into_decimal(exponent.saturating_add(i64::from(removed)), negative)
}

#[cfg(test)]
fn parts_at_quantum(value: ExactDecimal, source: i64, target: i64) -> (Uint256, i64) {
    let value = value.into_fixed();
    if value.coefficient.is_zero() {
        return (value.coefficient, value.exponent);
    }
    let exponent = source.max(target);
    assert!(value.exponent >= exponent);
    let (coefficient, fits) = value
        .coefficient
        .scale((i128::from(value.exponent) - i128::from(exponent)) as u64);
    assert!(fits);
    (coefficient, exponent)
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod quantize_kani {
    use super::{ExactDecimal, ExactDecimalRef, RoundingMode, quantize_fixed};

    fn checked_parts_at_quantum(value: ExactDecimal, negative: bool, quantum: i64) -> (u64, i64) {
        let actual = value.into_fixed();
        let [lo, high, w2, w3] = actual.coefficient.0;
        assert_eq!(high | w2 | w3, 0);
        assert_eq!(actual.negative, lo != 0 && negative);
        if lo == 0 {
            assert_eq!(actual.exponent, 0);
        } else {
            assert!(lo % 10 != 0 || actual.exponent == i64::MAX);
        }
        assert!(matches!(value, ExactDecimal::Narrow(_)));
        if lo == 0 {
            return (0, actual.exponent);
        }
        let coefficient = match i128::from(actual.exponent) - i128::from(quantum) {
            0 => lo,
            1 => 10 * lo,
            2 => 100 * lo,
            _ => panic!("the check grid coefficient has at most three digits"),
        };
        (coefficient, quantum)
    }

    fn check_target<const TARGET: i64>(
        coefficient: u8,
        mode: RoundingMode,
        negative: bool,
    ) -> (bool, bool, bool) {
        let c = u32::from(coefficient);
        let words = [u64::from(c), 0];
        let operand = ExactDecimalRef::from_narrow(&words, -2, negative);
        let (coefficient_words, source, sign) = operand.parts();
        assert_eq!(coefficient_words.len(), usize::from(c != 0));
        assert_eq!((source, sign), (-2, negative));
        if c != 0 {
            assert_eq!(coefficient_words[0], u64::from(c));
        }
        let value = quantize_fixed(operand, TARGET, mode);
        let (lo_word, exponent) = checked_parts_at_quantum(value, negative, (-2).max(TARGET));
        if c == 0 || TARGET <= -2 {
            assert_eq!(lo_word, u64::from(c));
            assert_eq!(exponent, if c == 0 { 0 } else { -2 });
            return (false, false, false);
        }
        let (lo, hi, quantum) = match TARGET {
            -1 => (c / 10, c.div_ceil(10), 10),
            0 => (c / 100, c.div_ceil(100), 100),
            _ => (c / 1000, c.div_ceil(1000), 1000),
        };
        let from_lo = c - lo * quantum;
        let from_hi = hi * quantum - c;
        let expected = match mode {
            RoundingMode::HalfEven => {
                if from_hi < from_lo || from_hi == from_lo && lo & 1 != 0 {
                    hi
                } else {
                    lo
                }
            }
            RoundingMode::HalfUp => {
                if from_hi <= from_lo {
                    hi
                } else {
                    lo
                }
            }
            RoundingMode::HalfDown => {
                if from_hi < from_lo {
                    hi
                } else {
                    lo
                }
            }
            RoundingMode::AwayFromZero => hi,
            RoundingMode::TowardZero => lo,
            RoundingMode::Floor => {
                if negative {
                    hi
                } else {
                    lo
                }
            }
            RoundingMode::Ceil => {
                if negative {
                    lo
                } else {
                    hi
                }
            }
        };
        assert_eq!(lo_word, u64::from(expected));
        assert_eq!(exponent, if expected == 0 { 0 } else { TARGET });
        let half_even_tie = matches!(mode, RoundingMode::HalfEven) && lo < hi && from_lo == from_hi;
        (
            half_even_tie && lo & 1 == 0,
            half_even_tie && lo & 1 == 1,
            TARGET == 1 && matches!(mode, RoundingMode::Floor) && negative && expected == 1,
        )
    }

    fn unexpected_double_word(_: &[u64]) -> u128 {
        panic!("the input reaches the two-word quantizer");
    }

    fn unexpected_wide(_: &[u64]) -> super::Uint256 {
        panic!("the input reaches the wide quantizer");
    }

    #[kani::proof]
    #[kani::unwind(5)]
    #[kani::solver(kissat)]
    #[kani::stub(crate::payload::read_u128, unexpected_double_word)]
    #[kani::stub(crate::payload::read_uint256, unexpected_wide)]
    fn fixed_quantum_agrees_with_integer_neighbors() {
        let (coefficient, mode, negative): (u8, RoundingMode, bool) = kani::any();
        check_target::<-3>(coefficient, mode, negative);
        check_target::<-2>(coefficient, mode, negative);
        let (tenths_even, tenths_odd, _) = check_target::<-1>(coefficient, mode, negative);
        let (units_even, units_odd, _) = check_target::<0>(coefficient, mode, negative);
        let (tens_even, tens_odd, negative_floor) = check_target::<1>(coefficient, mode, negative);
        kani::cover!(tenths_even || units_even || tens_even);
        kani::cover!(tenths_odd || units_odd || tens_odd);
        kani::cover!(negative_floor);
    }
}
