// SPDX-License-Identifier: Apache-2.0

use vstd::arithmetic::power::pow;
use vstd::prelude::*;

verus! {

proof fn factor_power_lower_bound(factor: int, exponent: nat)
    requires 2 <= factor,
    ensures 0 < pow(2, exponent) <= pow(factor, exponent),
    decreases exponent,
{
    reveal(pow);
    if exponent > 0 {
        let previous = (exponent - 1) as nat;
        factor_power_lower_bound(factor, previous);
        assert(2 * pow(2, previous) <= factor * pow(factor, previous)) by (nonlinear_arith)
            requires 2 <= factor, 0 < pow(2, previous) <= pow(factor, previous);
    }
}

pub(crate) proof fn factor_cap_complete(total: int, reduced: int, factor: int)
    requires
        0 < total < 115792089237316195423570985008687907853269984665640564039457584007913129639936int,
        0 < reduced,
        2 <= factor,
        total == reduced * pow(factor, 255),
    ensures 0 < reduced < factor, reduced % factor != 0,
{
    factor_power_lower_bound(factor, 255);
    assert(pow(2, 255)
        == 57896044618658097711785492504343953926634992332820282019728792003956564819968int)
        by (compute);
    if reduced >= factor {
        assert(total >= 2 * pow(2, 255)) by (nonlinear_arith)
            requires
                total == reduced * pow(factor, 255),
                reduced >= factor,
                2 <= factor,
                0 < pow(2, 255) <= pow(factor, 255);
        assert(false);
    }
    assert(reduced % factor == reduced) by (nonlinear_arith)
        requires 0 < reduced < factor;
}

}
