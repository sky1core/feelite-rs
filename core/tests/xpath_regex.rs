// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, compile};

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

// F&O §7.6.1: a quantifier admits every number of matches in its bounds, and
// a match of a group is the last substring it matched. An iteration that
// matches the empty string can thus change a group a backreference reads.
#[test]
fn an_empty_iteration_can_change_what_a_backreference_reads() {
    for (quantifier, expected) in [
        ("*", true),
        ("+", true),
        ("*?", true),
        ("+?", true),
        ("{4}", true),
        ("{5}", true),
        ("{0,4}", true),
        ("{0,4}?", true),
        ("{2,}", true),
        ("{4,}", true),
        ("{4,}?", true),
        ("{3,9}", true),
        ("?", false),
        ("{2}", false),
        ("{3}", false),
        ("{0,3}", false),
        ("{2,3}?", false),
    ] {
        // Two iterations consume the letters and two more empty the groups.
        let pattern = format!(r"^Z((a?)|(b?)){quantifier}\\2\\3Z$");
        for (source, matched) in [
            (
                format!(r#"matches("ZabZ", "{pattern}")"#),
                expected.to_string(),
            ),
            (
                format!(r##"replace("ZabZ", "{pattern}", "#")"##),
                if expected { "\"#\"" } else { "\"ZabZ\"" }.to_owned(),
            ),
            (
                format!(r#"split("ZabZ", "{pattern}")"#),
                if expected {
                    r#"["",""]"#
                } else {
                    r#"["ZabZ"]"#
                }
                .to_owned(),
            ),
        ] {
            let value = compile(&source).unwrap().evaluate_value().unwrap();
            assert_eq!(
                value.to_json(usize::MAX).unwrap(),
                matched.as_bytes(),
                "{source}"
            );
        }
    }
    for (pattern, input, expected) in [
        (r"^(a?)*\\1$", "a", true),
        (r"^(a?)*\\1$", "aa", true),
        (r"^(a?){1}\\1$", "a", false),
        (r"^(a|b?)+\\1c$", "abc", true),
        (r"^((a?)*)*b$", "ab", true),
        (r"^(a*)*b$", "b", true),
        (r"^(a*)+b$", "aab", true),
        (r"^(a?){2,}$", "", true),
        (r"^((a?)(b?))*\\2\\3$", "ab", true),
        (r"^((a?)(b?)){1}\\2\\3$", "ab", false),
    ] {
        let source = format!(r#"matches("{input}", "{pattern}")"#);
        let value = compile(&source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.as_bool(), Some(expected), "{source}");
    }
}

// Replacing and splitting refuse a pattern that matches the empty string.
#[test]
fn replacement_and_split_refuse_a_pattern_that_can_match_nothing() {
    for pattern in ["", "a?", "a*", "(a|b?)+", "^(a?)*$", "x{0}", "^", "$"] {
        for source in [
            format!(r#"replace("ab", "{pattern}", "-")"#),
            format!(r#"split("ab", "{pattern}")"#),
        ] {
            let outcome = compile(&source).unwrap().evaluate().unwrap();
            assert!(
                matches!(&outcome, EvaluationOutcome::NullWithError(error)
                    if error.code == "INVALID_ARGUMENT"),
                "{source}: {outcome:?}"
            );
        }
    }
}
