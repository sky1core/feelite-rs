// SPDX-License-Identifier: Apache-2.0
use feelite::{JsonError, Value, ValueBuildError, compile};

fn tagged(payload: &str) -> String {
    format!(r#"["feelite/v1",["number","{payload}"]]"#)
}

#[test]
fn ordinary_json_tokens_obey_rfc_but_numeric_strings_share_feel_grammar() {
    // Literals, number(), host text and tagged numeric strings share one FEEL
    // grammar. Only ordinary JSON tokens must conform to RFC 8259 §6's
    // integer-part rules.
    for (feel, escaped, canonical) in [
        ("01", r"\u00301", "1"),
        (".5", r"\u002e5", "0.5"),
        ("-01", r"\u002d\u00301", "-1"),
        ("-.5", r"-\u002e5", "-0.5"),
    ] {
        for source in [
            feel.to_owned(),
            format!(r#"number("{feel}")"#),
            format!(r#"number("{feel}",null,null)"#),
        ] {
            let value = compile(&source).unwrap().evaluate_value().unwrap();
            assert_eq!(
                value.to_json(usize::MAX).unwrap(),
                canonical.as_bytes(),
                "{source}"
            );
        }
        for value in [
            Value::new_number(feel).unwrap(),
            Value::from_tagged_json(tagged(feel).as_bytes()).unwrap(),
            Value::from_tagged_json(tagged(escaped).as_bytes()).unwrap(),
        ] {
            assert_eq!(value.to_json(usize::MAX).unwrap(), canonical.as_bytes());
        }
        let tagged_list = format!(r#"["feelite/v1",["list",[["number","{escaped}"]]]]"#);
        assert_eq!(
            Value::from_tagged_json(tagged_list.as_bytes())
                .unwrap()
                .to_json(usize::MAX)
                .unwrap(),
            format!("[{canonical}]").as_bytes(),
        );
        for source in [
            feel.to_owned(),
            format!("[{feel}]"),
            format!(r#"{{"x":{feel}}}"#),
        ] {
            // RFC 8259 §§3–6 prohibit these documents regardless of
            // their container. No numeric range rule is involved.
            assert!(
                matches!(
                    Value::from_json(source.as_bytes()),
                    Err(JsonError::Malformed | JsonError::Trailing | JsonError::InvalidValue)
                ),
                "{source}",
            );
        }
        for valid in [
            canonical.to_owned(),
            format!("[{canonical}]"),
            format!(r#"{{"x":{canonical}}}"#),
        ] {
            assert_eq!(
                Value::from_json(valid.as_bytes())
                    .unwrap()
                    .to_json(usize::MAX)
                    .unwrap(),
                valid.as_bytes(),
            );
        }
    }
}

#[test]
fn numeric_payloads_reject_exponents_without_misclassifying_value_range() {
    // An exponent is invalid numeric text. Incomplete RFC 8259 §6 exponents
    // are rejected as wire grammar errors before numeric parsing.
    for text in ["+1", "1.", "1e2", "1E-2", "1e+", " 1", "1 "] {
        assert_eq!(
            Value::new_number(text).unwrap_err(),
            ValueBuildError::InvalidValue
        );
        assert_eq!(
            Value::from_tagged_json(tagged(text).as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
    }
    for text in ["1e2", "1E-2"] {
        assert_eq!(
            Value::from_json(text.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
    }
    assert_eq!(Value::from_json(b"1e+").unwrap_err(), JsonError::Malformed);
    // RFC 8259 §2 treats whitespace outside a token as document syntax.
    assert_eq!(
        Value::from_json(b" \t1\r\n")
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"1"
    );
}

#[test]
fn raw_written_width_cannot_be_hidden_by_normalizing_padding() {
    // A written part of 39 digits is a text error even if its value is
    // exactly 1 and the raw length is at most 41 bytes.
    let integer = format!("{}1", "0".repeat(37));
    for accepted in [
        Value::new_number(&integer).unwrap(),
        Value::from_tagged_json(tagged(&integer).as_bytes()).unwrap(),
    ] {
        assert_eq!(accepted.to_json(usize::MAX).unwrap(), b"1");
    }
    let raw = format!("0{integer}");
    assert!(raw.len() <= 41);
    assert_eq!(
        Value::new_number(&raw).unwrap_err(),
        ValueBuildError::InvalidValue
    );
    assert_eq!(
        Value::from_tagged_json(tagged(&raw).as_bytes()).unwrap_err(),
        JsonError::InvalidValue
    );
}
