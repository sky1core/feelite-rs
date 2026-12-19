// SPDX-License-Identifier: Apache-2.0

#[cfg(verus_keep_ghost)]
use crate::big_decimal::radix;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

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

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires d > 0, a@.len() <= old(q)@.len(),
    ensures out < d,
        final(q)@.len() == old(q)@.len(),
        word_value(a@) == word_value(final(q)@.take(a@.len() as int)) * d as int + out as int,
        crate::payload::magnitude(a@)
            == crate::payload::magnitude(final(q)@.take(a@.len() as int)) * d as int + out as int,
        forall |index: int| #![auto] a@.len() <= index < old(q)@.len()
            ==> final(q)@[index] == old(q)@[index],
))]
pub fn div_word(a: &[u64], d: u64, q: &mut [u64]) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::std_specs::iter::group_iter_axioms,
            map_complete_from_input, word_value_extensional;
        crate::div_word_value::word_value_is_magnitude(a@);
        crate::div_word_value::word_value_is_magnitude(final(q)@.take(a@.len() as int));
    }
    divide_words(
        a.iter().zip(q[..a.len()].iter_mut()).map(
            #[cfg_attr(verus_keep_ghost, verus_spec(pair: (u64, &mut u64) =>
                ensures pair.0 == *p.0, *final(pair.1) == *final(p.1),
            ))]
            |p| (*p.0, p.1),
        ),
        d,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires divisor > 0,
    ensures out < divisor,
        final(words)@.len() == old(words)@.len(),
        word_value(old(words)@) == word_value(final(words)@) * divisor as int + out as int,
        crate::payload::magnitude(old(words)@)
            == crate::payload::magnitude(final(words)@) * divisor as int + out as int,
))]
pub(crate) fn div_word_in_place(words: &mut [u64], divisor: u64) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::std_specs::iter::group_iter_axioms,
            map_complete_from_input, word_value_extensional;
        crate::div_word_value::word_value_is_magnitude(words@);
        crate::div_word_value::word_value_is_magnitude(final(words)@);
    }
    divide_words(
        words.iter_mut().map(
            #[cfg_attr(verus_keep_ghost, verus_spec(pair: (u64, &mut u64) =>
            ensures pair.0 == *old(word), *final(pair.1) == *final(word),
        ))]
            |word| (*word, word),
        ),
        divisor,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires divisor > 0, iterator_type_laws(words), words.decrease().is_some(),
    ensures out < divisor,
        words.will_return_none(),
        word_value(division_inputs(words.remaining()))
            == word_value(division_outputs(words.remaining())) * divisor as int + out as int,
))]
fn divide_words<'a>(
    words: impl DoubleEndedIterator<Item = (u64, &'a mut u64)>,
    divisor: u64,
) -> u64 {
    let mut remainder = 0;
    #[cfg(verus_keep_ghost)]
    proof! { broadcast use vstd::std_specs::iter::group_iter_axioms; }
    #[cfg_attr(verus_keep_ghost, verus_spec(ix => invariant
        remainder < divisor,
        iterator_type_laws(words),
        ix.seq() == words.remaining().reverse(),
        ix.snapshot@.will_return_none() == words.will_return_none(),
        word_value(division_inputs(ix.seq().take(ix.index()).reverse()))
            == word_value(division_outputs(ix.seq().take(ix.index()).reverse()))
                * divisor as int + remainder as int,
    ))]
    for (word, quotient) in words.rev() {
        {
            let (next_quotient, next_remainder) = divide_limb(word, remainder, divisor);
            #[cfg(verus_keep_ghost)]
            proof! {
                let pairs = ix.seq();
                let index = ix.index();
                division_prefix_extend(pairs, index);
                lemma_extend_word_division(
                    word as int, next_quotient as int,
                    word_value(division_inputs(pairs.take(index).reverse())),
                    word_value(division_outputs(pairs.take(index).reverse())),
                    next_remainder as int, remainder as int, radix(), divisor as int,
                );
            }
            *quotient = next_quotient;
            remainder = next_remainder;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let pairs = words.remaining();
        assert(pairs.reverse().take(pairs.len() as int).reverse() =~= pairs);
    }
    remainder
}

#[cfg(verus_keep_ghost)]
verus! {
    broadcast use vstd::std_specs::iter::group_iter_axioms;
    pub open spec fn iterator_type_laws<I: Iterator>(iterator: I) -> bool {
        forall |other: I| #[trigger] other.obeys_prophetic_iter_laws()
    }

    pub open spec fn division_inputs(pairs: Seq<(u64, &mut u64)>) -> Seq<u64> {
        pairs.map_values(|pair: (u64, &mut u64)| pair.0)
    }

    #[verifier::prophetic]
    pub open spec fn division_outputs(pairs: Seq<(u64, &mut u64)>) -> Seq<u64> {
        pairs.map_values(|pair: (u64, &mut u64)| *final(pair.1))
    }

    pub broadcast proof fn map_complete_from_input<I: Iterator, F>(i: I, f: F, r: core::iter::Map<I, F>)
        where F: FnMut<(I::Item,)>,
        requires
            i.obeys_prophetic_iter_laws(),
            #[trigger] vstd::std_specs::iter::map_post(i, f, r),
        ensures r.will_return_none() ==> forall |k: int| #![trigger i.remaining()[k]]
            0 <= k < i.remaining().len() ==>
                call_ensures(f, (i.remaining()[k],), r.remaining()[k]),
    {
        broadcast use vstd::std_specs::iter::group_iter_axioms;
    }

    pub proof fn division_prefix_extend(pairs: Seq<(u64, &mut u64)>, index: int)
        requires 0 <= index < pairs.len(),
        ensures
            word_value(division_inputs(pairs.take(index + 1).reverse()))
                == pairs[index].0 as int
                    + radix() * word_value(division_inputs(pairs.take(index).reverse())),
            word_value(division_outputs(pairs.take(index + 1).reverse()))
                == *final(pairs[index].1) as int
                    + radix() * word_value(division_outputs(pairs.take(index).reverse())),
    {
        let before = pairs.take(index).reverse();
        let after = pairs.take(index + 1).reverse();
        assert(after.drop_first() =~= before);
        assert(division_inputs(after).drop_first() =~= division_inputs(before));
        assert(division_outputs(after).drop_first() =~= division_outputs(before));
    }
    pub broadcast proof fn word_value_extensional(left: Seq<u64>, right: Seq<u64>)
        requires
            left.len() == right.len(),
            forall |index: int| #![auto] 0 <= index < left.len() ==> left[index] == right[index],
        ensures #[trigger] word_value(left) == #[trigger] word_value(right),
    {
        assert(left =~= right);
    }

}
