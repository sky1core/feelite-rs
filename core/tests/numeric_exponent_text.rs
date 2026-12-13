// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, JsonError, Value, ValueBuildError, compile};

#[test]
fn a_recognized_exponent_spelling_still_obeys_the_shared_raw_byte_cap() {
    // The raw numeric text cap is checked before its grammar.
    // RFC 8259 §6 permits an exponent lexeme in JSON, but this subset does not.
    // These spellings keep the same mathematical value regardless of byte count.
    let boundary = format!("1e+{}", "0".repeat(38));
    assert_eq!(boundary.len(), 41);
    for text in [
        boundary.clone(),
        format!("-{boundary}"),
        format!("{boundary}0"),
    ] {
        let tagged = format!(r#"["feelite/v1",["number","{text}"]]"#);
        assert_eq!(
            Value::new_number(&text).unwrap_err(),
            ValueBuildError::InvalidValue
        );
        assert_eq!(
            Value::from_json(text.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
        assert_eq!(
            Value::from_tagged_json(tagged.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );

        let literal = compile(&text).err().unwrap();
        let outcome = compile(&format!(r#"number("{text}")"#))
            .unwrap()
            .evaluate()
            .unwrap();
        let EvaluationOutcome::NullWithError(conversion) = outcome else {
            panic!("expected numeric conversion failure, got {outcome:?}");
        };
        if text.len() == 41 {
            assert_eq!(literal.code.as_ref(), "SYNTAX_ERROR");
            assert_eq!(conversion.code.as_ref(), "INVALID_ARGUMENT");
        } else {
            assert_eq!(literal.code.as_ref(), "INVALID_VALUE");
            assert_eq!(literal.code, conversion.code);
            assert_eq!(literal.message, conversion.message);
            assert_eq!(literal.span.start..literal.span.end, 0..text.len());
        }
    }

    // Unary '-' separated by trivia, and binary '-' even adjacent to its
    // right operand, are operators rather than bytes of the numeric token.
    for (source, start) in [(format!("- {boundary}"), 2), (format!("1-{boundary}"), 2)] {
        let error = compile(&source).err().unwrap();
        assert_eq!(error.code.as_ref(), "SYNTAX_ERROR");
        assert_eq!(error.span.start..error.span.end, start..source.len());
    }
}
