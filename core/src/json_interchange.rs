// SPDX-License-Identifier: Apache-2.0

use crate::{
    Diagnostic, Span, Value,
    json_wire::{self, Format, VERSION, WireError, Writer},
    number::decimal_text::render_number,
};

use std::{error::Error, fmt};

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum JsonError {
    ResourceLimit,
    InvalidValue,
    InvalidNumber(Diagnostic),
    InvalidContextKey,
    Malformed,
    DuplicateJsonKey,
    DuplicateContextKey,
    Trailing,
    UnsupportedType,
}

impl From<WireError> for JsonError {
    fn from(error: WireError) -> Self {
        match error {
            WireError::Limit => Self::ResourceLimit,
            WireError::NumberFormat(error) => {
                let (code, message) = error.diagnostic_fields();
                Self::InvalidNumber(
                    Diagnostic::new(
                        Span {
                            start: 0,
                            end: 0,
                            line: 1,
                            column: 1,
                        },
                        code,
                        message,
                    )
                    .at_operation("number")
                    .with_cause(crate::number::literal::DECIMAL_CAUSE),
                )
            }
            WireError::InvalidUnicode => Self::InvalidValue,
            WireError::Malformed => Self::Malformed,
            WireError::Trailing => Self::Trailing,
        }
    }
}
impl Value {
    pub fn from_json(input: &[u8]) -> Result<Self, JsonError> {
        json_wire::decode(input)
    }

    pub fn from_tagged_json(input: &[u8]) -> Result<Self, JsonError> {
        json_wire::decode_tagged(input)
    }

    pub fn to_json(&self) -> Result<Vec<u8>, JsonError> {
        encode(self, Format::Standard)
    }

    pub fn to_tagged_json(&self) -> Result<Vec<u8>, JsonError> {
        encode(self, Format::Tagged)
    }
}

fn encode(value: &Value, format: Format) -> Result<Vec<u8>, JsonError> {
    let layout = value.layout();
    if layout.contains_function {
        return Err(JsonError::UnsupportedType);
    }
    layout.check_size().map_err(|_| JsonError::ResourceLimit)?;
    let mut writer = Writer::new();
    if format == Format::Tagged {
        writer.put(b"[");
        writer.quoted(VERSION);
        writer.put(b",");
    }
    write_value(&mut writer, value, format)?;
    if format == Format::Tagged {
        writer.put(b"]");
    }
    Ok(writer.finish())
}

fn write_value(writer: &mut Writer, value: &Value, format: Format) -> Result<(), JsonError> {
    let tagged = format == Format::Tagged;
    let tag = |writer: &mut Writer, name, separator: &[u8]| {
        if tagged {
            writer.put(b"[");
            writer.quoted(name);
            writer.put(separator);
        }
    };
    match value {
        Value::Null => {
            if tagged {
                tag(writer, "null", b"]");
            } else {
                writer.put(b"null");
            }
            return Ok(());
        }
        Value::Boolean(b) => {
            tag(writer, "boolean", b",");
            writer.put(if *b { b"true" } else { b"false" });
        }
        Value::Number(n) => {
            tag(writer, "number", b",");
            let rendered = render_number(n).map_err(WireError::NumberFormat)?;
            if tagged {
                writer.quoted_decimal(&rendered);
            } else {
                writer.put(rendered.as_bytes());
            }
        }
        Value::String(s) => {
            tag(writer, "string", b",");
            writer.quoted(s);
        }
        Value::List(list) => {
            tag(writer, "list", b",");
            writer.put(b"[");
            for (i, child) in list.as_slice().iter().enumerate() {
                if i != 0 {
                    writer.put(b",");
                }
                write_value(writer, child, format)?;
            }
            writer.put(b"]");
        }
        Value::Context(entries) => {
            tag(writer, "context", b",");
            writer.put(if tagged { b"[" } else { b"{" });
            for (i, entry) in entries.as_slice().iter().enumerate() {
                if i != 0 {
                    writer.put(b",");
                }
                if tagged {
                    writer.put(b"[");
                }
                writer.quoted(&entry.name);
                writer.put(if tagged { b"," } else { b":" });
                write_value(writer, &entry.value, format)?;
                if tagged {
                    writer.put(b"]");
                }
            }
            writer.put(if tagged { b"]" } else { b"}" });
        }
        Value::Function(_) => return Err(JsonError::UnsupportedType),
    }
    if tagged {
        writer.put(b"]");
    }
    Ok(())
}

#[cfg(test)]
// Validate keys as identifiers and detect duplicates after unescaping.
#[test]
fn json_validates_key_names_and_rejects_duplicates() {
    assert!(Value::from_json(br#"{"true":null,"_1":true}"#).is_ok());
    assert_eq!(
        Value::from_json(br#"{"a":null,"\u0061":true}"#).err(),
        Some(JsonError::DuplicateJsonKey)
    );
    assert_eq!(
        Value::from_json(br#"{"\uac00":null,"\uAC00":true}"#).err(),
        Some(JsonError::DuplicateJsonKey)
    );
    assert!(
        Value::from_json(br#"{"\u00e9":null}"#)
            .unwrap()
            .get("é")
            .unwrap()
            .is_null()
    );
    assert!(
        Value::from_json(br#"{"a\u0062c":null}"#)
            .unwrap()
            .get("abc")
            .unwrap()
            .is_null()
    );
    assert_eq!(
        Value::from_json(br#"{"":null}"#).err(),
        Some(JsonError::InvalidContextKey)
    );
    assert_eq!(
        Value::from_json(br#"{"e\u0301":null}"#).err(),
        Some(JsonError::InvalidContextKey)
    );
    assert_eq!(
        Value::from_json(br#"{"\u0301":null}"#).err(),
        Some(JsonError::InvalidContextKey)
    );
    assert_eq!(
        Value::from_tagged_json(br#"["feelite/v1",["context",[["9x",["null"]]]]]"#).err(),
        Some(JsonError::InvalidContextKey)
    );
}

impl fmt::Display for crate::JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidNumber(e) => e.fmt(f),
            Self::ResourceLimit => f.write_str("FEEL JSON resource limit exceeded"),
            Self::InvalidValue => f.write_str("invalid FEEL JSON value"),
            Self::InvalidContextKey => f.write_str("invalid FEEL JSON context key"),
            Self::Malformed => f.write_str("malformed FEEL JSON"),
            Self::DuplicateJsonKey => f.write_str("duplicate JSON object key"),
            Self::DuplicateContextKey => f.write_str("duplicate FEEL JSON context key"),
            Self::Trailing => f.write_str("trailing data after FEEL JSON value"),
            Self::UnsupportedType => f.write_str("unsupported FEEL JSON type"),
        }
    }
}
impl Error for crate::JsonError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidNumber(e) => Some(e),
            _ => None,
        }
    }
}

#[cfg(test)]
#[test]
fn decimal_egress_uses_canonical_numbers_and_escapes() {
    let source = format!("1.{} * {}", "0".repeat(38), 10u128.pow(37));
    let number = crate::compile(&source).unwrap().evaluate_value().unwrap();
    let decimal = 10u128.pow(37).to_string();
    assert_eq!(
        number.as_number().unwrap().to_decimal_text().unwrap(),
        decimal
    );
    let padding = Value::String("\u{0001}".repeat(128).into());
    let escaped = r"\u0001".repeat(128);
    let value = Value::new_list(vec![padding, number.clone(), number.clone()]).unwrap();
    let standalone = format!(r#"["{escaped}",{decimal},{decimal}]"#);
    let tagged = format!(
        r#"["feelite/v1",["list",[["string","{escaped}"],["number","{decimal}"],["number","{decimal}"]]]]"#
    );
    assert_eq!(value.to_json().unwrap(), standalone.as_bytes());
    assert_eq!(value.to_tagged_json().unwrap(), tagged.as_bytes());

    let padding = Value::String("\u{0001}".repeat(32).into());
    let escaped = r"\u0001".repeat(32);
    let mut values = Vec::with_capacity(20_000);
    for _ in 0..10_000 {
        values.extend([padding.clone(), number.clone()]);
    }
    let list = Value::new_list(values).unwrap();
    let row = format!(r#"["string","{escaped}"],["number","{decimal}"]"#);
    let rows = std::iter::repeat_n(row, 10_000)
        .collect::<Vec<_>>()
        .join(",");
    let expected = format!(r#"["feelite/v1",["list",[{rows}]]]"#);
    let output = list.to_tagged_json().unwrap();
    assert!(output == expected.as_bytes());
    assert!(Value::from_tagged_json(&output).is_ok());
}

#[cfg(test)]
#[test]
fn json_ingress_preserves_exact_value_and_normalizes_padding() {
    let raw = b"1111111111111111111111111111111111111.100";
    assert_eq!(raw.len(), 41);
    let wide = Value::from_json(raw).unwrap();
    assert_eq!(
        crate::plain_decimal_expectations::raw_numeric_text(wide.as_number().unwrap()).as_bytes(),
        &raw[..39]
    );
    assert_eq!(wide.to_json().unwrap(), &raw[..39]);
    for (source, expected) in [
        ("1.20", "1.2"),
        ("100.00", "100"),
        ("0.00010", "0.0001"),
        ("-0.00", "0"),
    ] {
        let compact = Value::from_json(source.as_bytes()).unwrap();
        assert_eq!(compact.to_json().unwrap(), expected.as_bytes());
    }
}

#[cfg(test)]
#[test]
fn standard_json_validates_keys_at_each_context_depth() {
    for (source, expected) in [
        (
            r#"{"!":true,"a":[true,true,true]}"#,
            Some(JsonError::InvalidContextKey),
        ),
        (
            r#"{"a":[true,true,true],"!":true}"#,
            Some(JsonError::InvalidContextKey),
        ),
        (
            r#"[{"a":[true,true,true],"!":true}]"#,
            Some(JsonError::InvalidContextKey),
        ),
        (r#"{"a":[true,true,true],"b":true}"#, None),
    ] {
        assert_eq!(
            Value::from_json(source.as_bytes()).err(),
            expected,
            "{source}"
        );
    }
}

#[cfg(test)]
#[test]
fn tagged_json_validates_keys_at_each_context_depth() {
    let values = r#"["list",[["boolean",true],["boolean",true],["boolean",true]]]"#;
    let left = format!(r#"["context",[["!",["boolean",true]],["a",{values}]]]"#);
    let right = format!(r#"["context",[["a",{values}],["!",["boolean",true]]]]"#);
    let nested = format!(r#"["list",[{right}]]"#);
    let valid = format!(r#"["context",[["a",{values}],["b",["boolean",true]]]]"#);
    for (node, expected) in [
        (left, Some(JsonError::InvalidContextKey)),
        (right, Some(JsonError::InvalidContextKey)),
        (nested, Some(JsonError::InvalidContextKey)),
        (valid, None),
    ] {
        let source = format!(r#"["feelite/v1",{node}]"#);
        assert_eq!(
            Value::from_tagged_json(source.as_bytes()).err(),
            expected,
            "{node}"
        );
    }
}

#[cfg(test)]
// A non-string key makes the tagged shape invalid at its opening token.
#[test]
fn tagged_keys_reject_the_wrong_shape_without_reading_its_contents() {
    let decode = |source: &str| Value::from_tagged_json(source.as_bytes()).err();
    for key in [
        "null",
        "true",
        "1",
        "[]",
        "{}",
        "[1]",
        "[1,]",
        r#"{"a":{"!":"!"}}"#,
    ] {
        let source = format!(r#"["feelite/v1",["context",[[{key},["function"]]]]]"#);
        assert_eq!(decode(&source), Some(JsonError::InvalidValue), "{key}");
    }
}

#[cfg(test)]
// A wire or domain error stops decoding immediately.
#[test]
fn wire_errors_are_not_deferred_for_a_later_phase() {
    for (input, expected) in [
        (
            br#"{"!":true,"a":"\uD800"}"#.as_slice(),
            JsonError::InvalidContextKey,
        ),
        (
            br#"{"a":"\uD800","!":true}"#.as_slice(),
            JsonError::InvalidValue,
        ),
        (br#"{"a":1e2,"!":true}"#.as_slice(), JsonError::InvalidValue),
        (
            br#"{"a":0,"!":true}junk"#.as_slice(),
            JsonError::InvalidContextKey,
        ),
        (br#"{"a":0}junk"#.as_slice(), JsonError::Trailing),
    ] {
        assert_eq!(Value::from_json(input).err(), Some(expected));
    }
    let tagged = br#"["feelite/v1",["context",[["a",["function"]],["!",["boolean",true]]]]]"#;
    assert_eq!(
        Value::from_tagged_json(tagged).err(),
        Some(JsonError::UnsupportedType)
    );
}

#[cfg(test)]
#[test]
fn output_preserves_escape_order() {
    let value = Value::from_json(br#"{"a":0.0000001,"b":"<"}"#).unwrap();
    assert_eq!(value.to_json().unwrap(), br#"{"a":0.0000001,"b":"\u003c"}"#);
}

#[cfg(test)]
#[test]
fn tagged_writer_preserves_envelope_and_payload() {
    let value = Value::from_json(br#"{"x":[null,true]}"#).unwrap();
    let expected = br#"["feelite/v1",["context",[["x",["list",[["null"],["boolean",true]]]]]]]"#;
    assert_eq!(value.to_tagged_json().unwrap(), expected);
}

#[cfg(test)]
// byte and written-digit violations
// are InvalidValue. A valid-width spelling with 39 significant digits
// still exceeds the numeric domain.
#[test]
fn json_ingress_rejects_excess_decimal_digits_before_materialization() {
    let too_long = format!("0.5{}", "0".repeat(100));
    let fractional_39 = format!("0.5{}", "0".repeat(38));
    let significant_39 = format!("{}.{}", "1".repeat(20), "1".repeat(19));
    let integer_39 = "1".repeat(39);
    let canonical = format!("{}.1", "1".repeat(37));
    let boundary = format!("{canonical}00");
    let over_boundary = format!("{boundary}0");
    assert_eq!(
        (too_long.len(), boundary.len(), over_boundary.len()),
        (103, 41, 42)
    );

    let mut differences = Vec::new();
    for (name, raw, expected) in [
        ("long", too_long.as_str(), Some("INVALID_VALUE")),
        ("fraction", fractional_39.as_str(), Some("INVALID_VALUE")),
        (
            "significant",
            significant_39.as_str(),
            Some("NUMBER_OVERFLOW"),
        ),
        ("integer", integer_39.as_str(), Some("INVALID_VALUE")),
        ("boundary", boundary.as_str(), None),
        (
            "over boundary",
            over_boundary.as_str(),
            Some("INVALID_VALUE"),
        ),
    ] {
        let tagged = format!(r#"["feelite/v1",["number","{raw}"]]"#);
        for (mode, result) in [
            ("ordinary", Value::from_json(raw.as_bytes())),
            ("tagged", Value::from_tagged_json(tagged.as_bytes())),
        ] {
            let actual = match result {
                Ok(value) => {
                    if expected.is_none() {
                        let rendered = value.as_number().unwrap().to_decimal_text().unwrap();
                        assert_eq!(rendered, canonical, "{name}/{mode}");
                    }
                    None
                }
                Err(JsonError::InvalidValue) => Some("INVALID_VALUE".into()),
                Err(JsonError::InvalidNumber(d)) => Some(d.code),
                Err(e) => panic!("{name}/{mode}: unexpected {e:?}"),
            };
            if actual.as_deref() != expected {
                differences.push(format!("{name}/{mode}: {actual:?}, expected {expected:?}"));
            }
        }
    }
    assert!(differences.is_empty(), "{differences:#?}");
}

#[cfg(test)]
mod ingress_validation_tests {
    use super::*;

    #[test]
    fn standard_json_checks_first_number_before_later_invalid_key() {
        // Each written part fits, but the number has 39 significant
        // digits. Report overflow at the number.
        let source = format!(r#"{{"a":1.{}1,"!":true}}"#, "0".repeat(37));
        let result = Value::from_json(source.as_bytes());
        assert!(
            matches!(result, Err(JsonError::InvalidNumber(error)) if error.code == "NUMBER_OVERFLOW")
        );
    }

    #[test]
    fn both_formats_reject_oversized_decoded_values() {
        let standard = format!("[{}0]", "0,".repeat(30_000));
        let tagged = format!(
            r#"["feelite/v1",["list",[{}["number","0"]]]]"#,
            r#"["number","0"],"#.repeat(30_000)
        );
        assert_eq!(
            Value::from_json(standard.as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
        assert_eq!(
            Value::from_tagged_json(tagged.as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
    }

    // Every key and string fits on its own; only the total across nested
    // containers and keys exceeds the value byte limit.
    #[test]
    fn both_formats_add_nested_strings_and_keys_to_the_value_bytes() {
        let text = "s".repeat(60_000);
        let key = |index: usize| format!("k{index}{}", "k".repeat(60_000));
        let standard = |keys: usize| {
            let members: Vec<_> = (0..keys).map(|i| format!(r#""{}":null"#, key(i))).collect();
            format!(r#"[["{text}","{text}"],{{{}}}]"#, members.join(","))
        };
        let tagged = |keys: usize| {
            let string = format!(r#"["string","{text}"]"#);
            let members: Vec<_> = (0..keys)
                .map(|i| format!(r#"["{}",["null"]]"#, key(i)))
                .collect();
            format!(
                r#"["feelite/v1",["list",[["list",[{string},{string}]],["context",[{}]]]]]"#,
                members.join(",")
            )
        };
        assert!(Value::from_json(standard(2).as_bytes()).is_ok());
        assert!(Value::from_tagged_json(tagged(2).as_bytes()).is_ok());
        assert_eq!(
            Value::from_json(standard(17).as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
        assert_eq!(
            Value::from_tagged_json(tagged(17).as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
    }
}
