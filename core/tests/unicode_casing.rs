// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;

use feelite::{Value, compile};

#[test]
fn unicode_casing_preserves_full_mapping() {
    assert_eq!(char::UNICODE_VERSION, (17, 0, 0));
    for (expr, expected) in [
        (r#"upper case("a")"#, "A"),
        (r#"upper case("ﬃ")"#, "FFI"),
        (r#"lower case("ΟΣ")"#, "ος"),
        (r#"lower case("AΣA")"#, "aσa"),
    ] {
        let program = compile(expr).unwrap();
        evaluation_outcomes::assert_value(&program, None, |actual| {
            assert_eq!(actual.as_str(), Some(expected), "{expr}");
        });
    }
}

// Case conversion uses Unicode full case mapping.
#[test]
fn casing_preserves_full_expanded_result() {
    let env = feelite::Environment::new(["x"]).unwrap();
    let program = env.compile("upper case(x)").unwrap();
    for repeats in [32, 64] {
        // U+0390 expands to capital iota and two combining marks.
        let input = env
            .prepare_input([("x", Value::String("ΐ".repeat(repeats).into()))])
            .unwrap();
        let expected = "Ι\u{0308}\u{0301}".repeat(repeats);
        evaluation_outcomes::assert_value(&program, Some(&input), |actual| {
            assert_eq!(actual.as_str(), Some(expected.as_str()));
        });
    }
}
