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

pub fn quantize_fixed(
    coefficient: crate::Uint256,
    source: i64,
    target: i64,
    mode: RoundingMode,
    negative: bool,
) -> (crate::Uint256, i64) {
    use crate::Uint256;
    if coefficient.is_zero() {
        return (coefficient, 0);
    }
    if target <= source {
        return (coefficient, source);
    }
    let drop = (i128::from(target) - i128::from(source)) as u128;
    let mut words = coefficient.0;
    let discarded = crate::decimal_discard::discard(&mut words, drop);
    let increment = quantize_increment(
        mode,
        negative,
        retained_coefficient_is_odd(&words),
        discarded.top(),
        discarded.below_top(),
    );
    let mut result = Uint256(words);
    if increment {
        result = result.add_with_status(Uint256([1, 0, 0, 0])).0;
    }
    let exponent = if result.is_zero() { 0 } else { target };
    (result, exponent)
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod quantize_kani {
    use super::{RoundingMode, quantize_fixed};
    use crate::Uint256;

    #[kani::proof]
    #[kani::unwind(5)]
    fn fixed_quantum_agrees_with_integer_neighbors() {
        let (coefficient, target, mode, negative): (u8, i8, RoundingMode, bool) = kani::any();
        if !(-3..=1).contains(&target) {
            return;
        }
        let c = u32::from(coefficient);
        let e = i64::from(target);
        let (words, exponent) =
            quantize_fixed(Uint256([u64::from(c), 0, 0, 0]), -2, e, mode, negative);
        let [lo_word, w1, w2, w3] = words.0;
        assert_eq!(w1 | w2 | w3, 0);
        if c == 0 || target <= -2 {
            assert_eq!(lo_word, u64::from(c));
            assert_eq!(exponent, if c == 0 { 0 } else { -2 });
            return;
        }
        let quantum = match target {
            -1 => 10,
            0 => 100,
            _ => 1000,
        };
        let lo = c / quantum;
        let hi = c.div_ceil(quantum);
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
        assert_eq!(exponent, if expected == 0 { 0 } else { e });
        kani::cover!(
            matches!(mode, RoundingMode::HalfEven) && lo < hi && from_lo == from_hi && lo & 1 == 0
        );
        kani::cover!(
            matches!(mode, RoundingMode::HalfEven) && lo < hi && from_lo == from_hi && lo & 1 == 1
        );
        kani::cover!(
            target == 1 && matches!(mode, RoundingMode::Floor) && negative && expected == 1
        );
    }
}
