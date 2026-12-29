// SPDX-License-Identifier: Apache-2.0
use super::*;

#[test]
fn number_formatting_uses_canonical_decimal_text() {
    for (coefficient, exponent, negative, expected) in [
        (1, 10, false, "10000000000"),
        (1200, -11, false, "0.000000012"),
        (1200, -6, true, "-0.0012"),
    ] {
        let number = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256([coefficient, 0, 0, 0]),
            exponent,
            negative,
        );
        assert_eq!(number.to_decimal_text().unwrap(), expected);
    }
}
