// SPDX-License-Identifier: Apache-2.0

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn radix() -> int { 18446744073709551616 }
    pub closed spec fn power10(n: nat) -> int
        decreases n
    { if n == 0 { 1 } else { 10 * power10((n-1) as nat) } }

    pub proof fn power_monotone(lo: nat, hi: nat)
        requires lo <= hi,
        ensures 0 < power10(lo) <= power10(hi),
        decreases hi,
    {
        reveal_with_fuel(power10, 2);
        if hi > 0 {
            if lo == hi {
                power_monotone((hi - 1) as nat, (hi - 1) as nat);
            } else {
                power_monotone(lo, (hi - 1) as nat);
            }
        }
    }

    pub proof fn power_zero() ensures power10(0) == 1 { reveal(power10); }
    pub proof fn power_step(n: nat)
        ensures power10(n+1) == 10 * power10(n),
    { reveal_with_fuel(power10, 2); }
}

#[cfg(test)]
mod tests;
