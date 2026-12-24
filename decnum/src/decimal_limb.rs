// SPDX-License-Identifier: Apache-2.0
use crate::Uint256;

pub(crate) const MAX_POWER10_SHIFT: u64 = 77;
pub(crate) const POWER10_CHUNK_DIGITS: u32 = 19;

const POWERS10: [[u64; 4]; 78] = powers10();

const fn powers10() -> [[u64; 4]; 78] {
    let mut powers = [[0; 4]; 78];
    powers[0][0] = 1;
    let mut exponent = 1;
    while exponent < powers.len() {
        let mut carry = 0;
        let mut word = 0;
        while word < 4 {
            let product = powers[exponent - 1][word] as u128 * 10 + carry;
            powers[exponent][word] = product as u64;
            carry = product >> 64;
            word += 1;
        }
        exponent += 1;
    }
    powers
}

#[cfg(verus_keep_ghost)]
use vstd::{arithmetic::power::pow, prelude::*};

impl Uint256 {
    fn mul_word_with_carry(self, factor: u64) -> (Self, u64) {
        let mut low = self.0;
        let carry = crate::radix_carry::multiply_add(&mut low, factor, 0);
        (Self(low), carry)
    }

    #[inline]
    pub(crate) fn mul_word(self, factor: u64) -> (Self, bool) {
        let (low, carry) = self.mul_word_with_carry(factor);
        (low, carry == 0)
    }

    #[inline]
    pub(crate) fn scale(self, n: u64) -> (Self, bool) {
        if self.is_zero() || n == 0 {
            return (self, true);
        }
        if n > MAX_POWER10_SHIFT {
            return (Self([0; 4]), false);
        }
        let mut out = self.0;
        let (_, carry) = scale_words(&mut out, 4, n);
        if carry == 0 {
            (Self(out), true)
        } else {
            (Self([0; 4]), false)
        }
    }

    pub fn digits(self) -> i64 {
        let width = crate::payload::coefficient_width(&self.0) as u32;
        let estimate = (width * 1233) >> 12;
        if width == 0 || self.cmp_mag(Self(POWERS10[estimate as usize])) >= 0 {
            i64::from(estimate) + 1
        } else {
            i64::from(estimate)
        }
    }

    pub(crate) fn split_decimal_blocks(self, mut block: impl FnMut(u64)) -> u64 {
        let mut words = self.0;
        let mut used = crate::payload::integer_words(&words);
        const BASE: u64 = 10_000_000_000_000_000_000;
        while used > 1 || words[0] >= BASE {
            block(crate::div_word::div_word_in_place(&mut words[..used], BASE));
            used = crate::payload::integer_words(&words[..used]);
        }
        words[0]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires divisor > 0,
        ensures out.1 < divisor,
            crate::magnitude(self) == crate::magnitude(out.0) * divisor as int + out.1 as int,
    ))]
    pub fn div_word(self, divisor: u64) -> (Self, u64) {
        #[cfg(verus_keep_ghost)]
        proof! { crate::payload::fixed_magnitude_bridge(self.0); }
        let mut low = self.0;
        let remainder = crate::div_word::div_word_in_place(&mut low, divisor);
        #[cfg(verus_keep_ghost)]
        proof! { crate::payload::fixed_magnitude_bridge(low); }
        (Self(low), remainder)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.1 < 10,
            crate::magnitude(self) == crate::magnitude(out.0) * 10 + out.1 as int,
    ))]
    pub fn div10(self) -> (Self, u64) {
        self.div_word(10)
    }
}

/// Grow a little-endian prefix by powers of ten. A nonzero carry means
/// that the current multiplication has exhausted the destination.
#[inline]
pub(crate) fn scale_words(words: &mut [u64], mut used: usize, mut places: u64) -> (usize, u64) {
    while places != 0 {
        let chunk = places.min(u64::from(POWER10_CHUNK_DIGITS)) as u32;
        let (prefix, tail) = words.split_at_mut(used);
        let carry = crate::radix_carry::multiply_add(prefix, small_power10(chunk), 0);
        if carry != 0 {
            let Some(first) = tail.first_mut() else {
                return (used, carry);
            };
            *first = carry;
            used += 1;
        }
        places -= u64::from(chunk);
    }
    (used, 0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires n <= 19,
    ensures out > 0, out as int == pow(10, n as nat),
))]
pub fn small_power10(n: u32) -> u64 {
    let table = [
        1u64,
        10u64,
        100u64,
        1000u64,
        10000u64,
        100000u64,
        1000000u64,
        10000000u64,
        100000000u64,
        1000000000u64,
        10000000000u64,
        100000000000u64,
        1000000000000u64,
        10000000000000u64,
        100000000000000u64,
        1000000000000000u64,
        10000000000000000u64,
        100000000000000000u64,
        1000000000000000000u64,
        10000000000000000000u64,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(pow, 21);
            if n == 0 {
                assert(pow(10, 0) == 1int);
            } else if n == 1 {
                assert(pow(10, 1) == 10int);
            } else if n == 2 {
                assert(pow(10, 2) == 100int);
            } else if n == 3 {
                assert(pow(10, 3) == 1000int);
            } else if n == 4 {
                assert(pow(10, 4) == 10000int);
            } else if n == 5 {
                assert(pow(10, 5) == 100000int);
            } else if n == 6 {
                assert(pow(10, 6) == 1000000int);
            } else if n == 7 {
                assert(pow(10, 7) == 10000000int);
            } else if n == 8 {
                assert(pow(10, 8) == 100000000int);
            } else if n == 9 {
                assert(pow(10, 9) == 1000000000int);
            } else if n == 10 {
                assert(pow(10, 10) == 10000000000int);
            } else if n == 11 {
                assert(pow(10, 11) == 100000000000int);
            } else if n == 12 {
                assert(pow(10, 12) == 1000000000000int);
            } else if n == 13 {
                assert(pow(10, 13) == 10000000000000int);
            } else if n == 14 {
                assert(pow(10, 14) == 100000000000000int);
            } else if n == 15 {
                assert(pow(10, 15) == 1000000000000000int);
            } else if n == 16 {
                assert(pow(10, 16) == 10000000000000000int);
            } else if n == 17 {
                assert(pow(10, 17) == 100000000000000000int);
            } else if n == 18 {
                assert(pow(10, 18) == 1000000000000000000int);
            } else {
                assert(pow(10, 19) == 10000000000000000000int);
            }
    }
    table[n as usize]
}
