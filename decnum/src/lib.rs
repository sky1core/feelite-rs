// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
extern crate self as feelite_decnum;

pub(crate) mod big_decimal;

mod decimal_discard;
mod decimal_factors;
mod div_word;
#[cfg(verus_keep_ghost)]
mod div_word_value;
pub mod fixed_compare;
pub mod fixed_decimal_coefficient;
pub mod fixed_division;
pub mod fixed_exact;

pub mod fixed_exp_log;
pub mod fixed_index;

pub mod fixed_modulo;

pub mod fixed_sqrt;
#[cfg(kani)]
mod kani_checks;

#[cfg(verus_keep_ghost)]
mod mul_words;
pub mod payload;

pub mod positive_decimal;
pub mod quantize;
mod radix_carry;

mod round;
pub mod rounded_power;

pub mod wide;

#[cfg(test)]
mod test_support;

/// Validated precision for automatic decimal rounding.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecimalScale(u8);

#[cfg(verus_keep_ghost)]
verus! {
    impl DecimalScale {
        pub closed spec fn value(self) -> int { self.0 as int }

        #[verifier::type_invariant]
        spec fn valid(self) -> bool { self.0 <= 38 }
    }
}
impl DecimalScale {
    pub const DEFAULT: Self = Self(19);

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.is_some() <==> 0 <= value <= 38,
            out matches Some(scale) ==> scale.value() == value as int,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(verus_impl_method_marker))]
    pub fn new(value: i32) -> Option<Self> {
        match value {
            0..=38 => Some(Self(value as u8)),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures 0 <= out <= 38, out as int == self.value(),
    ))]
    pub fn get(self) -> i32 {
        #[cfg(verus_keep_ghost)]
        proof! { use_type_invariant(&self); }
        i32::from(self.0)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn radix() -> int { 18_446_744_073_709_551_616int }
    pub open spec fn weight(i: int) -> int {
        if i == 0 { 1 }
        else if i == 1 { radix() }
        else if i == 2 { 340282366920938463463374607431768211456int }
        else if i == 3 { 6277101735386680763835789423207666416102355444464034512896int }
        else { 115792089237316195423570985008687907853269984665640564039457584007913129639936int }
    }
    pub open spec fn prefix(a: [u64; 4], i: int) -> int {
        (if i >= 1 { a[0] as int } else { 0 })
        + (if i >= 2 { a[1] as int * weight(1) } else { 0 })
        + (if i >= 3 { a[2] as int * weight(2) } else { 0 })
        + (if i >= 4 { a[3] as int * weight(3) } else { 0 })
    }
    pub open spec fn magnitude(a: Uint256) -> int { prefix(a.0, 4) }

    proof fn prefix_write(old: [u64; 4], new: [u64; 4], i: int)
        requires 0 <= i < 4, forall|j: int| 0 <= j < i ==> new[j] == old[j],
        ensures prefix(new, i + 1) == prefix(old, i) + new[i] as int * weight(i),
    {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }

    proof fn prefix_range(a: [u64; 4], i: int)
        requires 0 <= i <= 4,
        ensures 0 <= prefix(a, i) < weight(i),
        decreases i,
    {
        if i > 0 {
            let j = i - 1;
            prefix_range(a, j);
            prefix_write(a, a, j);
            let d = a[j] as int;
            let w = weight(j);
            let r = radix();
            assert(0 <= d < r);
            assert(weight(i) == w * r) by {
                if j == 0 {} else if j == 1 {} else if j == 2 {} else {}
            }
            assert(0 <= prefix(a, j) + d * w < w * r) by (nonlinear_arith)
                requires 0 <= prefix(a, j) < w, 0 <= d < r, w > 0;
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Uint256(pub [u64; 4]);

impl Uint256 {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out <==> magnitude(self) == 0))]
    pub fn is_zero(self) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = self.0[0];
            let b = self.0[1];
            let c = self.0[2];
            let d = self.0[3];
            assert(0 <= a as int && 0 <= b as int && 0 <= c as int && 0 <= d as int);
            assert((a | b | c | d == 0) <==> (a == 0 && b == 0 && c == 0 && d == 0)) by (bit_vector);
            assert(magnitude(self) == a as int + b as int * weight(1) + c as int * weight(2) + d as int * weight(3));
            assert((magnitude(self) == 0) <==> (a == 0 && b == 0 && c == 0 && d == 0));
        }
        self.0[0] | self.0[1] | self.0[2] | self.0[3] == 0
    }

    #[inline]
    pub fn cmp_mag(self, rhs: Self) -> i8 {
        match payload::compare_equal_width(&self.0, &rhs.0) {
            core::cmp::Ordering::Less => -1,
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => 1,
        }
    }

    pub fn add_with_status(self, rhs: Self) -> (Self, bool) {
        let (low, carry) = radix_carry::combine(self.0, rhs.0, radix_carry::LimbOp::Add);
        (Self(low), !carry)
    }

    pub fn wrapping_sub(self, rhs: Self) -> Self {
        Self(radix_carry::combine(self.0, rhs.0, radix_carry::LimbOp::Subtract).0)
    }
}

mod decimal_limb;
#[cfg(any(kani, verus_keep_ghost))]
mod proven_reference;

#[cfg(verus_keep_ghost)]
#[path = "../../core/src/number/render_segments.rs"]
mod actual_render_segments;
