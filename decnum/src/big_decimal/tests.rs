// SPDX-License-Identifier: Apache-2.0

use crate::test_support::decimal_limbs;

#[test]
fn fixed_scale_thresholds_match_independent_decimal_input() {
    for exponent in 0..=78 {
        let expected = decimal_limbs(&format!("1{}", "0".repeat(exponent)));
        let (actual, fits) = crate::Uint256([1, 0, 0, 0]).scale(exponent as u64);
        assert_eq!(fits, expected.len() <= 4, "10^{exponent}");
        if fits {
            assert_eq!(&actual.0[..expected.len()], expected, "10^{exponent}");
            assert!(actual.0[expected.len()..].iter().all(|&word| word == 0));
        }
    }
}
