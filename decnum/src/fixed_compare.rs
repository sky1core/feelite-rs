// SPDX-License-Identifier: Apache-2.0
use crate::Uint256;

/// Compare exact four-limb decimal operands. This is a total order over
/// fixed magnitudes and every pair of signed decimal exponents.
#[doc(hidden)]
#[inline]
pub fn fixed_parts_order(a: (Uint256, i64, bool), b: (Uint256, i64, bool)) -> i8 {
    let (a, ae, an) = a;
    let (b, be, bn) = b;
    let sign = |coefficient: Uint256, negative| {
        if coefficient.is_zero() {
            0
        } else if negative {
            -1
        } else {
            1
        }
    };
    let (asign, bsign) = (sign(a, an), sign(b, bn));

    if asign != bsign {
        return if asign < bsign { -1 } else { 1 };
    }
    if asign == 0 {
        return 0;
    }
    let c = if ae == be {
        a.cmp_mag(b)
    } else {
        let shift = if ae < be {
            (be as u64).wrapping_sub(ae as u64)
        } else {
            (ae as u64).wrapping_sub(be as u64)
        };
        if ae > be {
            let (v, ok) = a.scale(shift);
            if ok { v.cmp_mag(b) } else { 1 }
        } else {
            let (v, ok) = b.scale(shift);
            if ok { a.cmp_mag(v) } else { -1 }
        }
    };
    asign * c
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
