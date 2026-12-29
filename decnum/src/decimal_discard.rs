// SPDX-License-Identifier: Apache-2.0

use core::cmp::Ordering;

use crate::{
    Uint256,
    decimal_limb::{power10_u128, small_power10},
    div_word::div_word_in_place,
    fixed_exact::normalized::Coefficient,
    payload::integer_words,
};

pub(crate) struct Discard {
    pub used: usize,
    pub leading_two: u64,
    pub sticky: bool,
}

impl Discard {
    pub(crate) fn nonzero(&self) -> bool {
        self.leading_two != 0 || self.sticky
    }

    pub(crate) fn top(&self) -> u64 {
        self.leading_two / 10
    }

    pub(crate) fn below_top(&self) -> bool {
        self.sticky || !self.leading_two.is_multiple_of(10)
    }

    pub(crate) fn midpoint(&self, sticky: bool) -> Ordering {
        match self.top().cmp(&5) {
            Ordering::Equal if sticky || self.below_top() => Ordering::Greater,
            order => order,
        }
    }
}

pub(crate) trait DiscardCoefficient: Coefficient {
    fn discard(self, places: u128) -> (Self, Discard);
    fn is_odd(self) -> bool;
    fn add_one(self) -> (Self, bool);
}

macro_rules! scalar_discard {
    ($scalar:ty, $power:ident, $max_places:literal) => {
        impl DiscardCoefficient for $scalar {
            #[inline]
            fn discard(self, places: u128) -> (Self, Discard) {
                if places == 0 || self == 0 || places > $max_places + 2 {
                    return (
                        if places == 0 { self } else { 0 },
                        Discard {
                            used: if places == 0 {
                                ((Self::BITS + 63 - self.leading_zeros()) >> 6) as usize
                            } else {
                                0
                            },
                            leading_two: 0,
                            sticky: places != 0 && self != 0,
                        },
                    );
                }
                let (quotient, remainder) = if places <= $max_places {
                    let divisor = $power(places as u32);
                    let quotient = self / divisor;
                    (quotient, self - quotient * divisor)
                } else {
                    (0, self)
                };
                let split = $power((places as u32).saturating_sub(2));
                let leading = remainder / split;
                (
                    quotient,
                    Discard {
                        used: ((Self::BITS + 63 - quotient.leading_zeros()) >> 6) as usize,
                        leading_two: leading as u64 * if places == 1 { 10 } else { 1 },
                        sticky: remainder != leading * split,
                    },
                )
            }

            fn is_odd(self) -> bool {
                self & 1 != 0
            }

            fn add_one(self) -> (Self, bool) {
                (self.wrapping_add(1), false)
            }
        }
    };
}

scalar_discard!(u64, small_power10, 19);
scalar_discard!(u128, power10_u128, 38);

impl DiscardCoefficient for Uint256 {
    fn discard(mut self, places: u128) -> (Self, Discard) {
        let discarded = discard(&mut self.0, places);
        (self, discarded)
    }

    fn is_odd(self) -> bool {
        crate::quantize::retained_coefficient_is_odd(&self.0)
    }

    fn add_one(mut self) -> (Self, bool) {
        let carry = crate::radix_carry::add_one(&mut self.0);
        (self, carry)
    }
}

// Keep the two digits next to the quotient (one digit is right-padded with
// zero), and whether anything nonzero lies below them.
#[inline(always)]
pub(crate) fn discard(words: &mut [u64], mut places: u128) -> Discard {
    let mut out = Discard {
        used: integer_words(words),
        leading_two: 0,
        sticky: false,
    };
    while places > 20 && out.used != 0 {
        out.sticky |= div_word_in_place(&mut words[..out.used], small_power10(19)) != 0;
        out.used = integer_words(&words[..out.used]);
        places -= 19;
    }
    if places == 20 && out.used != 0 {
        out.sticky |= div_word_in_place(&mut words[..out.used], small_power10(18)) != 0;
        out.used = integer_words(&words[..out.used]);
        places = 2;
    }
    if out.used != 0 && places != 0 {
        let places = places as u32;
        let remainder = div_word_in_place(&mut words[..out.used], small_power10(places));
        let split = small_power10(places.saturating_sub(2));
        out.used = integer_words(&words[..out.used]);
        out.leading_two = (remainder / split) * if places == 1 { 10 } else { 1 };
        out.sticky |= !remainder.is_multiple_of(split);
    }
    out
}

#[cfg(test)]
#[test]
fn decimal_discard_matches_the_removed_text_across_limb_chunks() {
    for value in [
        0u128,
        1,
        5,
        501,
        25 * 10u128.pow(18) + 9,
        95 * 10u128.pow(19),
        90 * 10u128.pow(36),
        u128::MAX,
    ] {
        let text = value.to_string();
        let digits = text.as_bytes();
        for places in (0..=42).chain([i64::MAX as u128]) {
            let mut words = [value as u64, (value >> 64) as u64, 0, 0];
            let result = discard(&mut words, places);
            let keep = text
                .len()
                .saturating_sub(places.min(text.len() as u128) as usize);
            let want = text[..keep].parse::<u128>().unwrap_or(0);
            let digit = |from_right: u128| {
                if from_right == 0 || from_right > digits.len() as u128 {
                    0
                } else {
                    u64::from(digits[digits.len() - from_right as usize] - b'0')
                }
            };
            let sticky = digits
                .iter()
                .rev()
                .take(places.saturating_sub(2).min(digits.len() as u128) as usize)
                .any(|&byte| byte != b'0');
            assert_eq!(
                result.leading_two,
                10 * digit(places) + digit(places.saturating_sub(1))
            );
            assert_eq!(result.sticky, sticky);
            assert_eq!(words, [want as u64, (want >> 64) as u64, 0, 0]);
            assert_eq!(
                result.used,
                usize::from(want != 0) + usize::from(want > u128::from(u64::MAX))
            );
        }
    }
}

#[cfg(kani)]
mod discard_trace_checks;
