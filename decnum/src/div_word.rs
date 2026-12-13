// SPDX-License-Identifier: Apache-2.0

#[cfg(verus_keep_ghost)]
use crate::big_decimal::radix;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub proof fn quotient_digit(a: int, rem: int, d: int, n: int)
        requires 0 <= a < radix(), 0 <= rem < d, 0 < d, n == rem * radix() + a,
        ensures 0 <= n / d < radix(), 0 <= n % d < d, n == (n / d) * d + n % d,
    {
        let r = radix();
        assert(0 <= n < d * r) by (nonlinear_arith)
            requires 0 <= a < r, 0 <= rem < d, 0 < d, n == rem * r + a;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(0, n, d);
        assert(d * (n / d) == (n / d) * d) by (nonlinear_arith);
        if n / d >= r {
            assert(n >= d * r) by (nonlinear_arith)
                requires n / d >= r, d > 0, n == (n / d) * d + n % d, n % d >= 0;
        }
    }

    pub open spec fn word_value(words: Seq<u64>) -> int
        decreases words.len(),
    {
        if words.len() == 0 {
            0
        } else {
            words[0] as int + radix() * word_value(words.drop_first())
        }
    }

    pub proof fn compose_word_division(
        words: Seq<u64>,
        quotients: Seq<u64>,
        remainders: Seq<u64>,
        divisor: u64,
    )
        requires
            words.len() == quotients.len(),
            remainders.len() == words.len() + 1,
            remainders[words.len() as int] == 0,
            forall |i: int| 0 <= i < remainders.len() ==> #[trigger] remainders[i] < divisor,
            forall |i: int| 0 <= i < words.len() ==>
                remainders[i + 1] as int * radix() + #[trigger] words[i] as int
                    == quotients[i] as int * divisor as int + remainders[i] as int,
        ensures
            word_value(words) == word_value(quotients) * divisor as int + remainders[0] as int,
            remainders[0] < divisor,
        decreases words.len(),
    {
        assert(remainders[0] < divisor);
        if words.len() > 0 {
            let w = words.drop_first();
            let q = quotients.drop_first();
            let r = remainders.drop_first();
            let b = radix();
            let d = divisor as int;
            assert forall |i: int| 0 <= i < r.len() implies #[trigger] r[i] < divisor by {
                assert(remainders[i + 1] < divisor);
            }
            assert forall |i: int| 0 <= i < w.len() implies
                r[i + 1] as int * radix() + #[trigger] w[i] as int
                    == q[i] as int * divisor as int + r[i] as int by {
                assert(remainders[i + 2] as int * radix() + words[i + 1] as int
                    == quotients[i + 1] as int * divisor as int + remainders[i + 1] as int);
            }
            compose_word_division(w, q, r, divisor);
            lemma_extend_word_division(
                words[0] as int, quotients[0] as int, word_value(w), word_value(q),
                remainders[0] as int, remainders[1] as int, b, d,
            );
        }
    }

    pub proof fn lemma_extend_word_division(
        w: int, q: int, wt: int, qt: int, r: int, incoming: int, b: int, d: int,
    )
        requires wt == qt * d + incoming, incoming * b + w == q * d + r,
        ensures w + b * wt == (q + b * qt) * d + r,
    {
        assert(w + b * (qt * d + incoming) == (q + b * qt) * d + r)
            by (nonlinear_arith)
            requires incoming * b + w == q * d + r;
    }
}

/// Divide one radix digit with the preceding remainder.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires rem < divisor,
    ensures out.1 < divisor,
        rem as int * radix() + word as int == out.0 as int * divisor as int + out.1 as int,
))]
pub(crate) fn divide_limb(word: u64, rem: u64, divisor: u64) -> (u64, u64) {
    let wide = (rem as u128) * 18_446_744_073_709_551_616u128 + word as u128;
    #[cfg(verus_keep_ghost)]
    proof! { quotient_digit(word as int, rem as int, divisor as int, wide as int); }
    (
        (wide / divisor as u128) as u64,
        (wide % divisor as u128) as u64,
    )
}

pub fn div_word(a: &[u64], d: u64, q: &mut [u64]) -> u64 {
    divide_words(a.iter().copied().zip(&mut q[..a.len()]), d)
}

pub(crate) fn div_word_in_place(words: &mut [u64], divisor: u64) -> u64 {
    divide_words(words.iter_mut().map(|word| (*word, word)), divisor)
}

fn divide_words<'a>(
    words: impl DoubleEndedIterator<Item = (u64, &'a mut u64)>,
    divisor: u64,
) -> u64 {
    let mut remainder = 0;
    for (word, quotient) in words.rev() {
        (*quotient, remainder) = divide_limb(word, remainder, divisor);
    }
    remainder
}
