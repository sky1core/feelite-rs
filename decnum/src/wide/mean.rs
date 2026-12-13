// SPDX-License-Identifier: Apache-2.0

use super::{Wide, WideRead, from_owned_wide_words};
use crate::{
    fixed_division::mean_quotient::finish,
    fixed_exact::{FixedExactDecimal, FixedExactError},
};
use limb_workspace::{SignedWords, add_to};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct RightAlignment {
    pub exponent: i64,
    pub right_shift: u64,
}

/// Exact signed distance of two stored decimal exponents.
#[doc(hidden)]
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out as int == exponent as int - base as int,
))]
pub fn exponent_gap(exponent: i64, base: i64) -> i128 {
    exponent as i128 - base as i128
}

/// At most nineteen decimal places can be processed in one limb pass.
#[doc(hidden)]
#[inline]
pub fn decimal_alignment_steps(shift: u128) -> u128 {
    shift.div_ceil(19)
}

#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires left.limb_view().len() == 0 || left.exp() <= right.exp(),
    ensures out.right_shift as int == right.exp() as int - out.exponent as int,
))]
pub fn right_alignment(left: WideRead<'_>, right: WideRead<'_>) -> RightAlignment {
    let exponent = if left.words.is_empty() {
        right.exponent
    } else {
        left.exponent
    };
    RightAlignment {
        exponent,
        right_shift: exponent_gap(right.exponent, exponent) as u64,
    }
}

/// Store the accumulated magnitude with a canonical zero sign and exponent.
#[inline]
pub(super) fn finish_mean_coefficient(words: Vec<u64>, exponent: i64, negative: bool) -> Wide {
    debug_assert!(words.is_empty() || words[words.len() - 1] != 0);
    let exponent = if words.is_empty() { 0 } else { exponent };
    from_owned_wide_words(words, exponent, negative)
}

pub mod limb_workspace;

#[doc(hidden)]
#[inline]
pub fn add_aligned_to(lhs: &mut Wide, exponent: i64, rhs: SignedWords<'_>) {
    debug_assert!(lhs.words.is_empty() || lhs.exponent == exponent);
    let negative = add_to(&mut lhs.words, lhs.negative, rhs);
    *lhs = finish_mean_coefficient(core::mem::take(&mut lhs.words), exponent, negative);
}

/// Pack an exact expanded sum without a rounding quantum.
#[doc(hidden)]
pub fn store_sum(sum: Wide) -> Result<FixedExactDecimal, FixedExactError> {
    finish(sum.words, sum.exponent, sum.negative)
}
