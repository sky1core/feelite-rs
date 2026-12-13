// SPDX-License-Identifier: Apache-2.0
use feelite::compile;

#[test]
fn xpath_second_edition_anchor_backreference_and_spacing_controls() {
    // XQuery/XPath 2.0 F&O Second Edition, §7.6.1.1.
    for (source, expected) in [
        (r#"matches("a\n", "\n$", "m")"#, false),
        (r#"matches("a\n", "\n$")"#, true),
        (r#"matches("ab", "^a b$", "x")"#, true),
        (r#"matches("ab", "^a[ ]b$", "x")"#, false),
        (r#"matches("d", "^(a)?d\1$")"#, true),
        (r#"matches("add", "^(a)?d\1$")"#, false),
        (r#"matches("mm", "^([a-z])\1$")"#, true),
    ] {
        assert_eq!(
            compile(source).unwrap().evaluate_value().unwrap().as_bool(),
            Some(expected),
            "{source}"
        );
    }
}
