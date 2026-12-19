// SPDX-License-Identifier: Apache-2.0

use vstd::prelude::*;

verus! {

use crate::div_word::word_value;
use crate::payload::{magnitude, power2, pow_add, power2_zero, power2_width, magnitude_recurrence};

pub proof fn word_value_push(words: Seq<u64>, high: u64)
    ensures
        word_value(words.push(high)) == word_value(words)
            + high as int * power2((64 * words.len()) as nat),
    decreases words.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    power2_width();
    if words.len() == 0 {
        power2_zero();
        assert(words == Seq::<u64>::empty());
        assert(words.push(high).drop_first() == Seq::<u64>::empty());
    } else {
        let tail = words.drop_first();
        word_value_push(tail, high);
        assert(words.push(high).drop_first() =~= tail.push(high));
        pow_add(64, (64 * tail.len()) as nat);
        assert(64 + 64 * tail.len() == 64 * words.len()) by (nonlinear_arith)
            requires tail.len() == words.len() - 1;
        let b = crate::big_decimal::radix();
        let w = power2((64 * tail.len()) as nat);
        let t = word_value(tail);
        let h = high as int;
        assert(b * (t + h * w) == b * t + h * (b * w)) by (nonlinear_arith);
    }
}

pub proof fn word_value_is_magnitude(words: Seq<u64>)
    ensures word_value(words) == magnitude(words),
    decreases words.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    magnitude_recurrence(words);
    if words.len() > 0 {
        let lower = words.drop_last();
        word_value_is_magnitude(lower);
        word_value_push(lower, words.last());
        assert(lower.push(words.last()) =~= words);
    }
}

}
