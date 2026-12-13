// SPDX-License-Identifier: Apache-2.0

use crate::Number;
use feelite_decnum::fixed_exact::FixedExactDecimal;

pub(super) fn sort(values: &mut [&Number]) {
    values.sort_by(|a, b| a.compare(b).cmp(&0));
}

pub(super) fn sort_exponents(values: &mut [FixedExactDecimal]) {
    values.sort_by_key(|value| value.exponent);
}
