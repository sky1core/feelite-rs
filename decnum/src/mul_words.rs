// SPDX-License-Identifier: Apache-2.0
#[cfg(verus_keep_ghost)]
use crate::payload::{magnitude, magnitude_recurrence, power2};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn place(i: nat) -> int { power2((64 * i) as nat) }

    pub(crate) proof fn change_word(s: Seq<u64>, i: int, value: u64)
        requires 0 <= i < s.len(),
        ensures magnitude(s.update(i, value)) ==
            magnitude(s) + (value as int - s[i] as int) * place(i as nat),
        decreases s.len(),
    {
        let t = s.update(i, value);
        magnitude_recurrence(s);
        magnitude_recurrence(t);
        if i == s.len() - 1 {
            assert(t.drop_last() =~= s.drop_last());
            assert(t.last() == value);
            let w = place(i as nat);
            assert(value as int * w - s[i] as int * w == (value as int - s[i] as int) * w)
                by(nonlinear_arith);
            assert(s.last() == s[i]);
        } else {
            change_word(s.drop_last(), i, value);
            assert(t.drop_last() =~= s.drop_last().update(i, value));
            assert(t.last() == s.last());
            assert(s.drop_last()[i] == s[i]);
        }
    }

    pub(crate) proof fn zero_value(s: Seq<u64>)
        requires forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] == 0,
        ensures magnitude(s) == 0,
        decreases s.len(),
    {
        magnitude_recurrence(s);
        if s.len() > 0 {
            assert forall|j: int| 0 <= j < s.drop_last().len() implies #[trigger] s.drop_last()[j] == 0 by {
                assert(s.drop_last()[j] == s[j]);
            }
            zero_value(s.drop_last());
            assert(s.last() == 0);
        }
    }
}
