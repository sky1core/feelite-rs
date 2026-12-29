// SPDX-License-Identifier: Apache-2.0

use crate::{Uint256, decimal_limb::coefficient_u128};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn power2(n: nat) -> int
        decreases n
    {
        if n == 0 { 1 } else { 2 * power2((n - 1) as nat) }
    }

    pub closed spec fn magnitude(words: Seq<u64>) -> int
        decreases words.len()
    {
        if words.len() == 0 { 0 } else {
            magnitude(words.drop_last())
                + words.last() as int * power2((64 * (words.len() - 1)) as nat)
        }
    }

    pub(crate) proof fn pow_add(n: nat, m: nat)
        ensures power2(n + m) == power2(n) * power2(m)
        decreases n
    {
        reveal_with_fuel(power2, 2);
        if n != 0 {
            let prev = (n - 1) as nat;
            pow_add(prev, m);
            assert((n + m - 1) as nat == prev + m);
            assert(power2(n + m) == 2 * power2(prev + m));
            assert(power2(n) == 2 * power2(prev));
            assert(2 * (power2(prev) * power2(m)) == (2 * power2(prev)) * power2(m)) by (nonlinear_arith);
        }
    }

    pub(crate) proof fn power2_width()
        ensures power2(64) == 18_446_744_073_709_551_616int
    {
        reveal_with_fuel(power2, 65);
        assert(power2(64) == 18_446_744_073_709_551_616int) by (compute_only);
    }

}

/// Compare unsigned, little-endian limb arrays of equal width.
#[inline]
pub(crate) fn compare_equal_width<T: Ord>(left: &[T], right: &[T]) -> core::cmp::Ordering {
    left.iter().rev().cmp(right.iter().rev())
}

pub(crate) fn read_u64(words: &[u64]) -> u64 {
    words[0]
}

pub(crate) fn read_u128(words: &[u64]) -> u128 {
    if words.len() == 1 {
        u128::from(words[0])
    } else {
        coefficient_u128(words[0], words[1])
    }
}

pub(crate) fn read_uint256(words: &[u64]) -> Uint256 {
    let mut coefficient = Uint256([0; 4]);
    coefficient.0[..words.len()].copy_from_slice(words);
    coefficient
}

#[inline]
pub fn integer_words(words: &[u64]) -> usize {
    words
        .iter()
        .rposition(|&word| word != 0)
        .map_or(0, |last| last + 1)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;

pub(crate) fn coefficient_width(words: &[u64]) -> u128 {
    let count = integer_words(words);
    if count == 0 {
        return 0;
    }
    let bits = words[count - 1].bit_width();
    (count as u128 - 1) * 64 + bits as u128
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) proof fn fixed_magnitude_bridge(words: [u64; 4])
        ensures magnitude(words@) == crate::magnitude(crate::Uint256(words)),
    {
        reveal_with_fuel(magnitude, 6);
        reveal_with_fuel(power2, 2);
        pow_add(64, 64);
        pow_add(64, 128);
        power2_width();
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) proof fn power2_zero() ensures power2(0) == 1 { reveal_with_fuel(power2, 2); }

    pub(crate) proof fn magnitude_recurrence(words: Seq<u64>)
        ensures magnitude(words) == if words.len() == 0 { 0 } else {
            magnitude(words.drop_last()) + words.last() as int * power2((64 * (words.len() - 1)) as nat)
        },
    {
        reveal_with_fuel(magnitude, 2);
    }

}
