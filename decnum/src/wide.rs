// SPDX-License-Identifier: Apache-2.0
use crate::payload::integer_words;
use mean::limb_workspace::SignedWords;

/// Immutable decimal operand: unsigned coefficient, exponent and value sign.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct WideRead<'a> {
    pub(crate) words: &'a [u64],

    pub(crate) exponent: i64,
    pub(crate) negative: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl WideRead<'_> {
        pub closed spec fn limb_view(self) -> Seq<u64> { self.words@ }
        pub closed spec fn exp(self) -> i64 { self.exponent }
    }
}
impl<'a> WideRead<'a> {
    pub fn coefficient_words(&self) -> &[u64] {
        self.words
    }

    #[doc(hidden)]
    pub fn signed_words(self) -> SignedWords<'a> {
        SignedWords {
            words: self.words,
            negative: self.negative,
        }
    }
}

/// Borrow the normalized limb prefix of an already typed fixed operand.
pub fn borrow_fixed_wide(value: &crate::fixed_exact::FixedExactDecimal) -> WideRead<'_> {
    let words = &value.coefficient.0;
    let used = integer_words(words);
    WideRead {
        words: &words[..used],
        exponent: value.exponent,
        negative: value.negative,
    }
}

#[derive(Default)]
pub struct Wide {
    pub(crate) words: Vec<u64>,

    pub(crate) exponent: i64,
    pub(crate) negative: bool,
}

impl Wide {
    pub fn read(&self) -> WideRead<'_> {
        WideRead {
            words: &self.words,

            exponent: self.exponent,
            negative: self.negative,
        }
    }

    pub fn coefficient_words(&self) -> &[u64] {
        &self.words
    }

    pub fn exponent(&self) -> i64 {
        self.exponent
    }
}

#[cfg(test)]
mod tests;

#[doc(hidden)]
pub mod mean;

#[inline]
pub(crate) fn from_owned_wide_words(words: Vec<u64>, exponent: i64, negative: bool) -> Wide {
    let nonzero = !words.is_empty();
    Wide {
        words,

        exponent,
        negative: negative && nonzero,
    }
}
