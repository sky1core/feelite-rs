// SPDX-License-Identifier: Apache-2.0

use vstd::arithmetic::power::pow;
use vstd::prelude::*;

verus! {

pub(super) proof fn compose_factors(
    total: int,
    odd: int,
    residual: int,
    twos: nat,
    fives: nat,
)
    requires
        total == odd * pow(2, twos),
        odd == residual * pow(5, fives),
        total > 0 ==> odd % 2 != 0,
    ensures
        total == residual * pow(2, twos) * pow(5, fives),
        total > 0 ==> residual % 2 != 0,
{
    assert(total == residual * pow(2, twos) * pow(5, fives)) by (nonlinear_arith)
        requires total == odd * pow(2, twos), odd == residual * pow(5, fives);
    if total > 0 && residual % 2 == 0 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(residual, 2);
        assert(odd == 2 * ((residual / 2) * pow(5, fives))) by (nonlinear_arith)
            requires odd == residual * pow(5, fives), residual == 2 * (residual / 2);
        assert(odd % 2 == 0) by (nonlinear_arith)
            requires odd == 2 * ((residual / 2) * pow(5, fives));
    }
}

}
