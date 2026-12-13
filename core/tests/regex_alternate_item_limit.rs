// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationContext, EvaluationOptions, EvaluationOutcome, RuntimeFailure, compile};

#[test]
fn split_item_limit_applies_to_the_alternate_cr_evaluation() {
    let input = r"\r".repeat(64);
    let evaluate = |pattern, max_items| {
        compile(&format!(r#"split("{input}", "{pattern}")"#))
            .unwrap()
            .evaluate_with_options(
                None,
                &EvaluationContext::new(),
                EvaluationOptions {
                    max_items,
                    ..Default::default()
                },
            )
    };
    // Including CR in the dot class consumes eight CRs at a time;
    // excluding CR leaves 64 individual CR delimiters. Each delimiter
    // contributes one empty piece, followed by one final empty piece.
    for (pattern, items) in [(r"[^\n]{8}|\r", 9), (r"[^\n\r]{8}|\r", 65)] {
        let EvaluationOutcome::Value(list) = evaluate(pattern, 100).unwrap() else {
            panic!("explicit CR control was refused: {pattern}");
        };
        let expected = format!("[{}]", vec!["\"\""; items].join(","));
        assert_eq!(list.to_json().unwrap(), expected.as_bytes(), "{pattern}");
    }
    assert!(matches!(
        evaluate(r"[^\n]{8}|\r", 20),
        Ok(EvaluationOutcome::Value(_))
    ));
    assert!(matches!(
        evaluate(r".{8}|\r", 100),
        Ok(EvaluationOutcome::Invalid { error, .. }) if error.code == "SUBSET_UNSUPPORTED"
    ));
    // Exceeding the output size in either interpretation produces RESOURCE_LIMIT.
    for pattern in [r"[^\n\r]{8}|\r", r".{8}|\r"] {
        let actual = evaluate(pattern, 20);
        assert!(
            matches!(&actual, Err(RuntimeFailure::Diagnostic(d))
            if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "split"),
            "{pattern}: {actual:?}"
        );
    }
}
