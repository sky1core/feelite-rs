// SPDX-License-Identifier: Apache-2.0

use feelite::{EvaluationOutcome, compile};

#[test]
fn first_match_controls_both_substrings_at_utf8_boundaries() {
    // Substring searches use the first match and distinguish an empty match from absence.
    for (source, expected) in [
        (r#"substring before("가나가나가다", "가나가다")"#, "가나"),
        (r#"substring after("😀한😀한끝", "😀한")"#, "😀한끝"),
        (r#"substring before("한글", "")"#, ""),
        (r#"substring after("한글", "")"#, "한글"),
        (r#"substring before("한글", "말")"#, ""),
        (r#"substring after("한글", "말")"#, ""),
    ] {
        let result = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(result.as_str(), Some(expected), "{source}");
    }
    for (source, expected) in [
        (r#"contains("ababa", "aba")"#, true),
        (r#"contains("한글", "한글책")"#, false),
        (r#"contains("", "")"#, true),
    ] {
        let result = compile(source).unwrap().evaluate_value().unwrap();
        assert!(
            matches!(result, feelite::Value::Boolean(actual) if actual == expected),
            "{source}"
        );
    }
}

#[test]
fn string_search_publishes_complete_text() {
    let source = format!(r#"substring before("{}끝", "끝")"#, "한".repeat(257));
    let program = compile(&source).unwrap();
    let full = program.evaluate().unwrap();
    assert!(
        matches!(full, EvaluationOutcome::Value(v) if v.as_str() == Some("한".repeat(257).as_str()))
    );
}
