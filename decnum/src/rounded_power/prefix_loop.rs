// SPDX-License-Identifier: Apache-2.0
use super::power10;
use vstd::prelude::*;

verus! {
    pub(super) proof fn carry_decomposition(n: nat, low: int, sum: int)
        requires 0 <= sum,
        ensures
            0 <= sum % 10 < 10,
            0 <= sum / 10,
            low + sum * power10(n)
                == low + (sum % 10) * power10(n) + (sum / 10) * power10(n + 1),
    {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(sum, 10);
        vstd::arithmetic::div_mod::lemma_mod_bound(sum, 10);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(sum, 10);
        crate::big_decimal::power_step(n);
        assert(low + sum * power10(n)
            == low + (sum % 10) * power10(n) + (sum / 10) * power10(n + 1))
            by (nonlinear_arith)
            requires sum == 10 * (sum / 10) + sum % 10,
                power10(n + 1) == 10 * power10(n);
    }

    pub(super) proof fn carry_bound(sum: int, pairs: int)
        requires 0 <= sum <= 90 * pairs,
        ensures 0 <= sum / 10 <= 9 * pairs,
    {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(sum, 10);
        vstd::arithmetic::div_mod::lemma_mod_bound(sum, 10);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(sum, 10);
    }

    pub(super) proof fn nonzero_carry_lower(low: int, carry: int, n: nat)
        requires 0 <= low, 0 < carry,
        ensures power10(n) <= low + carry * power10(n),
    {
        crate::big_decimal::power_monotone(0, n);
        assert(power10(n) <= low + carry * power10(n)) by (nonlinear_arith)
            requires 0 <= low, 0 < carry, 0 < power10(n);
    }
}
