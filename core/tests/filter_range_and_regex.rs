// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, compile};

#[test]
fn filter_ranges_and_quantifiers_publish_values() {
    for (source, expected) in [
        ("[1,2][-1]", b"2".as_slice()),
        ("[1,2][0]", b"null"),
        ("[1,2][true]", b"[1,2]"),
        ("for i in 1..2 return i", b"[1,2]"),
        ("for i in -2..-2 return i", b"[-2]"),
        ("some i in [null,true] satisfies i", b"true"),
        ("every i in [null,false] satisfies i", b"false"),
        ("some i in [null,2,0] satisfies 1/i > 0", b"true"),
        ("every i in [null,-2,0] satisfies 1/i > 0", b"false"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json().unwrap(), expected, "{source}");
    }
}

#[test]
fn public_filter_and_range_diagnose_unsupported_inputs() {
    // Numeric index and iteration domain.
    for source in ["[1,2][1.5]", "for i in 1..0 return i"] {
        let error = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(error, EvaluationOutcome::Invalid { error: d, .. } if d.code == "SUBSET_UNSUPPORTED"),
            "{source}"
        );
    }
}

#[test]
fn public_matches_reports_fixed_regex_subset_limit() {
    // Fixed repetition bound is a regex subset restriction.
    let error = compile(r#"matches("a", "a{1048577}")"#)
        .unwrap()
        .evaluate()
        .unwrap();
    assert!(
        matches!(error, EvaluationOutcome::Invalid { error: d, .. } if d.code == "SUBSET_UNSUPPORTED" && d.operation.as_ref() == "matches")
    );
}
