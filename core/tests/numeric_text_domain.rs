// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, JsonError, Value, ValueBuildError, compile};

fn tagged(text: &str) -> String {
    format!(r#"["feelite/v1",["number","{text}"]]"#)
}

#[test]
fn numeric_text_uses_one_fixed_input_domain_across_public_entries() {
    let boundary = format!("-1.{}", "0".repeat(38));
    let oversize = format!("-10.{}", "0".repeat(38));
    assert_eq!((boundary.len(), oversize.len()), (41, 42));

    for result in [
        Value::new_number(&boundary).unwrap(),
        compile(&boundary).unwrap().evaluate_value().unwrap(),
        compile(&format!(r#"number("{boundary}")"#))
            .unwrap()
            .evaluate_value()
            .unwrap(),
        Value::from_json(boundary.as_bytes()).unwrap(),
        Value::from_tagged_json(tagged(&boundary).as_bytes()).unwrap(),
    ] {
        assert_eq!(result.as_number().unwrap().to_decimal_text().unwrap(), "-1");
    }
    for text in [oversize, format!("1.{}", "0".repeat(40))] {
        if text.starts_with('-') {
            assert_eq!(
                compile(&text)
                    .unwrap()
                    .evaluate_value()
                    .unwrap()
                    .to_json(usize::MAX)
                    .unwrap(),
                b"-10"
            );
        } else {
            assert_eq!(compile(&text).err().unwrap().code, "INVALID_VALUE");
        }
        let evaluation = compile(&format!(r#"number("{text}")"#))
            .unwrap()
            .evaluate()
            .unwrap();
        assert!(matches!(
            evaluation, EvaluationOutcome::NullWithError(diagnostic)
                if diagnostic.code == "INVALID_VALUE"
        ));
        assert_eq!(
            Value::new_number(&text).err(),
            Some(ValueBuildError::InvalidValue)
        );
        assert_eq!(
            Value::from_json(text.as_bytes()).err(),
            Some(JsonError::InvalidValue)
        );
        assert_eq!(
            Value::from_tagged_json(tagged(&text).as_bytes()).err(),
            Some(JsonError::InvalidValue)
        );
    }
}

#[test]
fn numeric_text_length_does_not_replace_other_admitted_contracts() {
    // The byte limit and written-digit limits apply to the text. Even an exact
    // 1 exceeds the written-digit limit with 39 fractional digits. This is a
    // separate check from value precision.
    for text in [format!("1.{}", "0".repeat(39)), "1".repeat(39)] {
        assert!(text.len() <= 41);
        let diagnostic = compile(&text).err().unwrap();
        assert_eq!(diagnostic.code, "INVALID_VALUE");
        assert!(diagnostic.message.contains("38 written digits"));
        let expression = format!(r#"number("{text}")"#);
        let EvaluationOutcome::NullWithError(error) =
            compile(&expression).unwrap().evaluate().unwrap()
        else {
            panic!("number() must give a semantic error for {text}")
        };
        assert_eq!(error.code, diagnostic.code);
        assert_eq!(error.message, diagnostic.message);
        assert_eq!(
            Value::new_number(&text).unwrap_err(),
            ValueBuildError::InvalidValue
        );
        assert_eq!(
            Value::from_json(text.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
        assert_eq!(
            Value::from_tagged_json(tagged(&text).as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
    }

    let precise = format!("1.{}1", "0".repeat(37));
    assert_eq!(compile(&precise).err().unwrap().code, "NUMBER_OVERFLOW");
    let expression = format!(r#"number("{precise}")"#);
    assert!(matches!(
        compile(&expression).unwrap().evaluate().unwrap(),
        EvaluationOutcome::NullWithError(error) if error.code == "NUMBER_OVERFLOW"
    ));
    assert!(matches!(
        Value::new_number(&precise),
        Err(ValueBuildError::InvalidNumber(error)) if error.code == "NUMBER_OVERFLOW"
    ));
    for json in [
        Value::from_json(precise.as_bytes()),
        Value::from_tagged_json(tagged(&precise).as_bytes()),
    ] {
        assert!(
            matches!(json, Err(JsonError::InvalidNumber(error)) if error.code == "NUMBER_OVERFLOW")
        );
    }

    // The decimal text domain applies after JSON unescaping.
    let valid = format!("-1.{}{}", "0".repeat(37), r"\u0030");
    let valid_wire = tagged(&valid);
    assert!(Value::from_tagged_json(valid_wire.as_bytes()).is_ok());
    let too_long = tagged(&format!("{valid}{}", r"\u0030"));
    assert_eq!(
        Value::from_tagged_json(too_long.as_bytes()).err(),
        Some(JsonError::InvalidValue)
    );
    // RFC 8259 §7 permits only the listed escapes, §8.1 requires UTF-8.
    // Use otherwise valid input so no independent budget/domain error can compete.
    let bad_escape = valid_wire.replacen(r"\u0030", r"\q", 1);
    assert_eq!(
        Value::from_tagged_json(bad_escape.as_bytes()).err(),
        Some(JsonError::Malformed)
    );

    let mut invalid_utf8 = valid_wire.into_bytes();
    let zero = invalid_utf8.iter().position(|byte| *byte == b'0').unwrap();
    invalid_utf8[zero] = 0xff;
    assert_eq!(
        Value::from_tagged_json(&invalid_utf8).err(),
        Some(JsonError::InvalidValue)
    );
}

#[test]
fn signed_literals_and_grouped_number_inputs_count_only_the_raw_numeric_text() {
    let unsigned = format!("10.{}", "0".repeat(38));
    for source in [
        format!("-{unsigned}"),
        format!("- {unsigned}"),
        format!("-({unsigned})"),
        format!("0-{unsigned}"),
    ] {
        assert_eq!(
            compile(&source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .to_json(usize::MAX)
                .unwrap(),
            b"-10"
        );
    }

    let grouped = format!("1,0.{}", "0".repeat(37));
    let expr = format!(r#"number("{grouped}", ",", ".")"#);
    let value = compile(&expr).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_number().unwrap().to_decimal_text().unwrap(), "10");

    let oversized = format!(r#"number("{grouped}0", ",", ".")"#);
    let actual = compile(&oversized).unwrap().evaluate().unwrap();
    assert!(matches!(actual, EvaluationOutcome::NullWithError(e) if e.code == "INVALID_VALUE"));
}

// The byte limit applies to the raw numeric text.
#[test]
fn raw_number_length_is_checked_before_separators() {
    let env = feelite::Environment::new(["text"]).unwrap();
    let parse = env.compile("number(text)").unwrap();
    let grouped = env.compile(r#"number(text,"invalid",".")"#).unwrap();
    for zeros in [40, 4_096, 32_768] {
        let raw = format!("1.{}", "0".repeat(zeros));
        let input = env
            .prepare_input([("text", Value::new_string(raw.as_bytes()).unwrap())])
            .unwrap();
        for program in [&parse, &grouped] {
            let outcome = program.evaluate_prepared(&input).unwrap();
            assert!(
                matches!(outcome, EvaluationOutcome::NullWithError(d) if d.code == "INVALID_VALUE")
            );
        }
    }
    // An input within the text limit still rejects an invalid separator.
    let input = env
        .prepare_input([("text", Value::new_string(b"1").unwrap())])
        .unwrap();
    assert!(matches!(
        grouped.evaluate_prepared(&input),
        Ok(EvaluationOutcome::NullWithError(d)) if d.code == "INVALID_ARGUMENT"
    ));
}

#[test]
fn tagged_numeric_prefix_ends_on_a_complete_utf8_character() {
    // The decoded numeric payload exceeds the byte cap even when byte 42
    // lands inside a multibyte character.
    for suffix in ["😀", r"\ud83d\ude00"] {
        let text = tagged(&format!("1.{}{suffix}", "0".repeat(38)));
        assert_eq!(
            Value::from_tagged_json(text.as_bytes()).err(),
            Some(JsonError::InvalidValue)
        );
    }
}

// Unary syntax keeps its precedence while an adjacent minus counts toward
// the numeric text limit.
#[test]
fn signed_token_is_counted_without_moving_unary_precedence() {
    for (source, value) in [
        ("-(2.000**2)", "-4"),
        ("-2.000**3", "-8"),
        ("(-2.000)**2", "4"),
        ("-0.000**2", "0"),
        ("--2.000", "2"),
    ] {
        let result = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(result.to_json(usize::MAX).unwrap(), value.as_bytes());
    }
}
