// SPDX-License-Identifier: Apache-2.0

use feelite::{
    CompileOptions, ContextKey, Declaration, Diagnostic, DivisionMode, Entry, Environment,
    EvaluationContext, EvaluationOutcome, HostCallReport, HostFunction, HostIssue,
    HostRegistrationError, JsonError, RuntimeFailure, Shape, Value, ValueBuildError,
    ValueEvaluationError, ValueKind, compile, compile_with_options,
};
use std::sync::{Arc, Mutex};

#[derive(Default)]
struct Cases(Vec<String>);

impl Cases {
    fn check(
        &mut self,
        name: impl std::fmt::Debug,
        actual: impl std::fmt::Debug,
        expected: impl std::fmt::Debug,
    ) {
        let actual = format!("{actual:?}");
        let expected = format!("{expected:?}");
        if actual != expected {
            self.0
                .push(format!("{name:?}: actual {actual}, expected {expected}"));
        }
    }

    fn finish(self) {
        assert!(self.0.is_empty(), "{}", self.0.join("\n"));
    }
}

fn empty_env() -> Environment {
    Environment::new([] as [&str; 0]).unwrap()
}

fn host_ok(value: Value) -> HostCallReport {
    HostCallReport::Success {
        value,
        warnings: vec![],
    }
}

fn issue(code: &str) -> HostIssue {
    HostIssue {
        code: code.to_owned(),
        message: format!("message {code}"),
        cause: format!("cause {code}"),
    }
}

fn entry(name: &str, value: Value) -> Entry {
    Entry {
        name: name.into(),
        value,
    }
}

fn object(entries: &[(&str, Value)]) -> Value {
    Value::new_context(
        entries
            .iter()
            .map(|(key, value)| entry(key, value.clone()))
            .collect(),
    )
    .unwrap()
}

fn list(values: Vec<Value>) -> Value {
    Value::new_list(values).unwrap()
}

fn json(value: &Value) -> String {
    String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap()
}

fn render(value: Vec<u8>) -> String {
    String::from_utf8(value).unwrap()
}

fn json_result(result: Result<Value, JsonError>) -> String {
    match result {
        Ok(value) => json(&value),
        Err(JsonError::InvalidNumber(diagnostic)) => format!("InvalidNumber:{}", diagnostic.code),
        Err(error) => format!("{error:?}"),
    }
}

fn envelope(node: &str) -> String {
    format!(r#"["feelite/v1",{node}]"#)
}

fn data_cases() -> Vec<(&'static str, Value)> {
    vec![
        ("null", Value::Null),
        ("true", Value::Boolean(true)),
        ("false", Value::Boolean(false)),
        ("0", Value::from(0_i64)),
        ("1", Value::from(1_i64)),
        ("-1", Value::from(-1_i64)),
        ("2", Value::from(2_i64)),
        ("0.5", Value::new_number("0.5").unwrap()),
        (
            "99999999999999999999999999999999999999",
            Value::new_number("99999999999999999999999999999999999999").unwrap(),
        ),
        (
            "0.00000000000000000000000000000000000001",
            Value::new_number("0.00000000000000000000000000000000000001").unwrap(),
        ),
        (r#""""#, Value::new_string(b"").unwrap()),
        (r#""a""#, Value::new_string(b"a").unwrap()),
        (r#""é""#, Value::new_string("é".as_bytes()).unwrap()),
        (r#""𐐀""#, Value::new_string("𐐀".as_bytes()).unwrap()),
        ("[]", list(vec![])),
        ("[null]", list(vec![Value::Null])),
        ("[1]", list(vec![Value::from(1_i64)])),
        ("[[1]]", list(vec![list(vec![Value::from(1_i64)])])),
        (
            r#"[true,"a"]"#,
            list(vec![Value::Boolean(true), Value::new_string(b"a").unwrap()]),
        ),
        ("{}", object(&[])),
        (r#"{"a":1}"#, object(&[("a", Value::from(1_i64))])),
        (
            r#"{"b":null,"a":{"f":[1]}}"#,
            object(&[
                ("b", Value::Null),
                ("a", object(&[("f", list(vec![Value::from(1_i64)]))])),
            ]),
        ),
    ]
}

#[test]
fn standard_json_whitespace_grammar_and_exact_decimal() {
    let mut cases = Cases::default();
    for (input, expected) in [
        ("null", "null"),
        ("true", "true"),
        ("false", "false"),
        ("-0", "0"),
        ("-0.000", "0"),
        ("1.2300", "1.23"),
        ("-12.25", "-12.25"),
        ("[]", "[]"),
        ("{}", "{}"),
        (
            r#" [ null , true, {"b":2, "a":1} ] "#,
            r#"[null,true,{"b":2,"a":1}]"#,
        ),
        (
            r#"{"true":1,"sum":2,"item":3}"#,
            r#"{"true":1,"sum":2,"item":3}"#,
        ),
        (
            r#"{"a":1,"A":2,"é":3,"𐐀":4,"한":5}"#,
            r#"{"a":1,"A":2,"é":3,"𐐀":4,"한":5}"#,
        ),
        (r#"{"\u0061": 1}"#, r#"{"a":1}"#),
        (r#""\/""#, r#""/""#),
        (r#""\u0041""#, r#""A""#),
        (r#""\uD800\uDC00""#, r#""𐀀""#),
        (r#""\uDbFf\uDfFf""#, r#""􏿿""#),
        (r#""\u00E9\ud801\udc00""#, r#""é𐐀""#),
        ("", "Malformed"),
        (" ", "Malformed"),
        ("True", "Malformed"),
        ("NaN", "Malformed"),
        ("Infinity", "Malformed"),
        ("+0", "Malformed"),
        (".5", "Malformed"),
        ("-.5", "Malformed"),
        ("-", "Malformed"),
        ("--1", "Malformed"),
        ("1.", "Malformed"),
        ("1.e2", "Malformed"),
        ("1e", "Malformed"),
        ("1e+", "Malformed"),
        ("1e-", "Malformed"),
        ("1ex", "Malformed"),
        ("1e0", "InvalidValue"),
        ("1e+0", "InvalidValue"),
        ("1E-1", "InvalidValue"),
        ("[", "Malformed"),
        ("[1", "Malformed"),
        ("[1,]", "Malformed"),
        ("[,1]", "Malformed"),
        ("[1 2]", "Malformed"),
        ("[:]", "Malformed"),
        ("{", "Malformed"),
        ("{1:0}", "Malformed"),
        (r#"{"a"}"#, "Malformed"),
        (r#"{"a":}"#, "Malformed"),
        (r#"{"a":1,}"#, "Malformed"),
        (r#"{"a":1 "b":2}"#, "Malformed"),
        (r#"{"a":1,"a":2}"#, "DuplicateJsonKey"),
        (r#"{"a":1,"\u0061":2}"#, "DuplicateJsonKey"),
        (r#"{"𐐀":1,"\uD801\uDC00":2}"#, "DuplicateJsonKey"),
        (r#"{"":0}"#, "InvalidContextKey"),
        (r#"{"a-b":0}"#, "InvalidContextKey"),
        (r#"{"1a":0}"#, "InvalidContextKey"),
        (r#"{"a b":0}"#, "InvalidContextKey"),
        (r#"{"e\u0301":0}"#, "InvalidContextKey"),
        (r#"{"😀":0}"#, "InvalidContextKey"),
        (r#""\q""#, "Malformed"),
        (r#""\u123""#, "Malformed"),
        (r#""\u123x""#, "Malformed"),
        (r#""\U0001""#, "Malformed"),
        (r#""\uD800""#, "InvalidValue"),
        (r#""\uDC00""#, "InvalidValue"),
        (r#""\uD800\u0041""#, "InvalidValue"),
        (r#""\uD800\u"#, "Malformed"),
        ("\u{feff}null", "Malformed"),
        ("\u{a0}null", "Malformed"),
        ("\u{b}null", "Malformed"),
        ("\u{c}null", "Malformed"),
        ("\u{2028}null", "Malformed"),
        ("[\u{a0}]", "Malformed"),
        ("null\u{a0}", "Trailing"),
        ("null.", "Trailing"),
        ("true false", "Trailing"),
        ("[]{}", "Trailing"),
        ("{} //", "Trailing"),
        (r#""x"x"#, "Trailing"),
    ] {
        cases.check(
            input,
            json_result(Value::from_json(input.as_bytes())),
            expected,
        );
    }
    for whitespace in ["", " ", "\t", "\n", "\r", " \t\r\n"] {
        for (expected, _) in data_cases() {
            let input = format!("{whitespace}{expected}{whitespace}");
            cases.check(
                &input,
                json_result(Value::from_json(input.as_bytes())),
                expected,
            );
        }
    }
    for byte in 0..=31_u8 {
        cases.check(
            byte,
            json_result(Value::from_json(&[b'"', byte, b'"'])),
            "Malformed",
        );
    }
    for bytes in [
        b"\xff".as_slice(),
        b"\"\xc0\xaf\"",
        b"\"\xed\xa0\x80\"",
        b"null\xff",
    ] {
        cases.check(bytes, json_result(Value::from_json(bytes)), "InvalidValue");
        cases.check(
            bytes,
            json_result(Value::from_tagged_json(bytes)),
            "InvalidValue",
        );
    }
    for byte in [
        0, 1, b'0', b'9', b'{', b'}', b'[', b']', b'"', b'/', b'\\', 0x7f,
    ] {
        cases.check(
            byte,
            json_result(Value::from_json(&[b'n', b'u', b'l', b'l', byte])),
            "Trailing",
        );
    }
    cases.finish();
}

#[test]
fn tagged_json_node_type_arity_keys_and_round_trip() {
    let mut cases = Cases::default();
    for (node, expected) in [
        (r#"["null"]"#, "null"),
        (r#"["boolean",true]"#, "true"),
        (r#"["boolean",false]"#, "false"),
        (r#"["number","-00.50"]"#, "-0.5"),
        (r#"["number","01"]"#, "1"),
        (r#"["number",".5"]"#, "0.5"),
        (r#"["number","-.5"]"#, "-0.5"),
        (r#"["string","1e3"]"#, r#""1e3""#),
        (r#"["list",[]]"#, "[]"),
        (r#"["context",[]]"#, "{}"),
        (
            r#"["context",[["b",["null"]],["a",["list",[["number","1"],["string","é"]]]]]]"#,
            r#"{"b":null,"a":[1,"é"]}"#,
        ),
        (
            r#"["context",[["true",["null"]],["𐐀",["null"]]]]"#,
            r#"{"true":null,"𐐀":null}"#,
        ),
        (
            r#"["context",[["a",["null"]],["\u0061",["null"]]]]"#,
            "DuplicateContextKey",
        ),
        (r#"["context",[["",["null"]]]]"#, "InvalidContextKey"),
        (r#"["context",[["a-b",["null"]]]]"#, "InvalidContextKey"),
        (r#"["context",[["e\u0301",["null"]]]]"#, "InvalidContextKey"),
        (r#"["range",[]]"#, "InvalidValue"),
        (r#"["date","2020-01-01"]"#, "InvalidValue"),
        (r#"["number","1e3"]"#, "InvalidValue"),
        (r#"["number","x"]"#, "InvalidValue"),
        (r#"["number",""]"#, "InvalidValue"),
        (r#"["string","\uD800"]"#, "InvalidValue"),
        (r#"["string","\uD800\u"#, "Malformed"),
        (r#"["string","\q"]"#, "Malformed"),
        (r#"["string",]"#, "Malformed"),
        (r#"["list",[["null"],]]"#, "Malformed"),
        (r#"["context",[["a",]]]"#, "Malformed"),
        (r#"["null":0]"#, "Malformed"),
        (r#"["string""x"]"#, "Malformed"),
    ] {
        let input = envelope(node);
        cases.check(
            &input,
            json_result(Value::from_tagged_json(input.as_bytes())),
            expected,
        );
    }
    cases.check(
        "function tag rejected",
        Value::from_tagged_json(envelope(r#"["function"]"#).as_bytes()).is_err(),
        true,
    );
    let wrong_payloads = [
        "null",
        "true",
        "false",
        "0",
        "1.25",
        r#""""#,
        r#""a""#,
        "[]",
        "[null]",
        "{}",
        r#"{"a":0}"#,
    ];
    for tag in ["null", "boolean", "number", "string", "list", "context"] {
        for payload in wrong_payloads {
            let admitted = match tag {
                "boolean" => matches!(payload, "true" | "false"),
                "string" => payload.starts_with('"'),
                "list" | "context" => payload == "[]",
                _ => false,
            };
            if !admitted {
                let input = envelope(&format!("[\"{tag}\",{payload}]"));
                cases.check(
                    &input,
                    json_result(Value::from_tagged_json(input.as_bytes())),
                    "InvalidValue",
                );
            }
        }
        for (suffix, expected) in [
            (
                "",
                if tag == "null" {
                    "null"
                } else {
                    "InvalidValue"
                },
            ),
            (",false,false", "InvalidValue"),
        ] {
            let input = envelope(&format!("[\"{tag}\"{suffix}]"));
            cases.check(
                &input,
                json_result(Value::from_tagged_json(input.as_bytes())),
                expected,
            );
        }
    }
    for input in [
        "null",
        "true",
        "0",
        "[]",
        "{}",
        r#""feelite/v1""#,
        r#"["feelite/v1"]"#,
        r#"["feelite/v2",["null"]]"#,
        r#"["feelite/v1",["null"],true]"#,
        r#"[false,["null"]]"#,
        r#"["feelite/v1",[0]]"#,
        r#"["feelite/v1",[]]"#,
    ] {
        cases.check(
            input,
            json_result(Value::from_tagged_json(input.as_bytes())),
            "InvalidValue",
        );
    }
    for (expected, original) in data_cases() {
        let encoded = original.to_tagged_json(usize::MAX).unwrap();
        let decoded = Value::from_tagged_json(&encoded).unwrap();
        cases.check(expected, json(&decoded), expected);
        cases.check(
            expected,
            decoded.to_tagged_json(usize::MAX).unwrap(),
            encoded,
        );
        cases.check(expected, json(&original), expected);
    }
    cases.finish();
}

#[test]
fn canonical_json_escapes_and_order_in_both_codecs() {
    let mut cases = Cases::default();
    for code in 0..=31_u32 {
        let expected = match code {
            8 => r"\b".to_owned(),
            9 => r"\t".to_owned(),
            10 => r"\n".to_owned(),
            12 => r"\f".to_owned(),
            13 => r"\r".to_owned(),
            _ => format!(r"\u{code:04x}"),
        };
        let value =
            Value::new_string(char::from_u32(code).unwrap().to_string().as_bytes()).unwrap();
        cases.check(code, json(&value), format!("\"{expected}\""));
        cases.check(
            code,
            render(value.to_tagged_json(usize::MAX).unwrap()),
            envelope(&format!("[\"string\",\"{expected}\"]")),
        );
        let input = format!(r#""\u{code:04X}""#);
        cases.check(
            code,
            json_result(Value::from_json(input.as_bytes())),
            format!("\"{expected}\""),
        );
    }
    for (text, escaped) in [
        ("\"", r#"\""#),
        ("\\", r"\\"),
        ("/", "/"),
        ("<", r"\u003c"),
        (">", r"\u003e"),
        ("&", r"\u0026"),
        ("\u{2028}", r"\u2028"),
        ("\u{2029}", r"\u2029"),
        ("\u{007f}", "\u{007f}"),
        ("\u{0085}", "\u{0085}"),
        ("é", "é"),
        ("𐐀", "𐐀"),
        ("😀", "😀"),
        ("e\u{301}", "e\u{301}"),
    ] {
        let value = Value::new_string(text.as_bytes()).unwrap();
        cases.check(text, json(&value), format!("\"{escaped}\""));
        cases.check(
            text,
            render(value.to_tagged_json(usize::MAX).unwrap()),
            envelope(&format!("[\"string\",\"{escaped}\"]")),
        );
    }
    let value = object(&[("z", Value::Null), ("a", Value::Boolean(false))]);
    cases.check("ordered standard", json(&value), r#"{"z":null,"a":false}"#);
    cases.check(
        "ordered tagged",
        render(value.to_tagged_json(usize::MAX).unwrap()),
        envelope(r#"["context",[["z",["null"]],["a",["boolean",false]]]]"#),
    );
    cases.finish();
}

fn diagnostic(d: &Diagnostic) -> (&str, usize, usize) {
    (&d.code, d.span.start, d.span.end)
}

fn observed(outcome: Result<EvaluationOutcome, RuntimeFailure>) -> String {
    match outcome {
        Ok(EvaluationOutcome::Value(v)) => format!("value {}", json(&v)),
        Ok(EvaluationOutcome::NullWithError(d)) => format!("null error {}", d.code),
        Ok(EvaluationOutcome::Invalid { warnings, error }) => {
            format!("invalid {} {:?}", error.code, codes(&warnings))
        }
        Ok(EvaluationOutcome::WithWarnings {
            value,
            warnings,
            error,
        }) => {
            format!(
                "value {} warnings {:?} error {:?}",
                json(&value),
                codes(&warnings),
                error.as_ref().map(|d| d.code.as_ref())
            )
        }
        Err(RuntimeFailure::Diagnostic(d)) => format!("runtime {}", d.code),
        Err(RuntimeFailure::HostError(_)) => "runtime HostError".to_owned(),
        Err(RuntimeFailure::InvalidHostReport(_)) => "runtime InvalidHostReport".to_owned(),
        Err(e) => format!("runtime {e:?}"),
        Ok(other) => format!("unexpected outcome {other:?}"),
    }
}

fn codes(warnings: &[Diagnostic]) -> Vec<&str> {
    warnings.iter().map(|d| d.code.as_ref()).collect()
}

fn value_result(result: Result<Value, ValueEvaluationError>) -> String {
    match result {
        Ok(v) => format!("value {}", json(&v)),
        Err(ValueEvaluationError::Diagnostic(d)) => format!("diagnostic {}", d.code),
        Err(ValueEvaluationError::Runtime(e)) => observed(Err(e)),
    }
}

fn result_kind<T, E: std::fmt::Debug>(result: Result<T, E>) -> String {
    result
        .err()
        .map_or("ok".to_owned(), |error| format!("{error:?}"))
}

#[test]
fn public_decimal_input_domains_and_canonical_rendering() {
    let mut cases = Cases::default();
    let long_fraction = format!("0.{}", "0".repeat(39));
    let long_integer = "9".repeat(39);
    let too_precise = format!("0.{}1", "0".repeat(38));
    let too_many_significant = format!("{}.1", "9".repeat(38));
    let too_many_bytes = format!("-{}.00", "0".repeat(39));
    for (text, expected) in [
        ("0", "0"),
        ("-0", "0"),
        ("01", "1"),
        ("-000.00", "0"),
        (".5", "0.5"),
        ("-.5", "-0.5"),
        ("2.3400", "2.34"),
        ("1e3", "InvalidValue"),
        ("", "InvalidValue"),
        (".", "InvalidValue"),
        ("-", "InvalidValue"),
        (" 1", "InvalidValue"),
        ("1 ", "InvalidValue"),
        ("١", "InvalidValue"),
        (&long_fraction, "InvalidValue"),
        (&long_integer, "InvalidValue"),
        (&too_precise, "InvalidValue"),
        (&too_many_bytes, "InvalidValue"),
        (&too_many_significant, "NUMBER_OVERFLOW"),
    ] {
        let number = match Value::new_number(text) {
            Ok(v) => v.as_number().unwrap().to_decimal_text().unwrap(),
            Err(ValueBuildError::InvalidNumber(d)) => d.code.to_string(),
            Err(e) => format!("{e:?}"),
        };
        let normalize = |actual: String| {
            actual
                .strip_prefix("InvalidNumber:")
                .unwrap_or(&actual)
                .to_owned()
        };
        let number = if number == "INVALID_VALUE" {
            "InvalidValue".to_owned()
        } else {
            number
        };
        cases.check(("constructor", text), number, expected);
        let tagged = envelope(&format!(r#"["number","{text}"]"#));
        let tag_result = normalize(json_result(Value::from_tagged_json(tagged.as_bytes())));
        cases.check(
            ("tagged", text),
            if tag_result == "INVALID_VALUE" {
                "InvalidValue".to_owned()
            } else {
                tag_result
            },
            expected,
        );
        if matches!(text.as_bytes().first(), Some(b'0'..=b'9' | b'-'))
            && !matches!(text, "01" | "-000.00" | "-.5" | "-" | "1 ")
            && text != too_many_bytes
        {
            let plain_result = normalize(json_result(Value::from_json(text.as_bytes())));
            cases.check(
                ("standard", text),
                if plain_result == "INVALID_VALUE" {
                    "InvalidValue".to_owned()
                } else {
                    plain_result
                },
                expected,
            );
        }
    }
    for (text, _) in data_cases()
        .into_iter()
        .filter(|(_, v)| v.kind() == ValueKind::Number)
    {
        let value = Value::new_number(text).unwrap();
        cases.check(
            text,
            value.as_number().unwrap().to_decimal_text().unwrap(),
            text,
        );
        cases.check(
            text,
            render(value.to_tagged_json(usize::MAX).unwrap()),
            envelope(&format!(r#"["number","{text}"]"#)),
        );
    }
    cases.finish();
}

#[test]
fn immutable_value_accessors_order_and_context_keys() {
    let mut cases = Cases::default();
    let keys = [
        "a",
        "_",
        "한",
        "é",
        "𐐀",
        "true",
        "sum",
        "item",
        "",
        "1a",
        "a-b",
        "a b",
        "e\u{301}",
        "😀",
        " a",
        "a ",
        "a\u{200d}",
        "a\t",
    ];
    for (index, key) in keys.into_iter().enumerate() {
        let result = Value::new_context(vec![entry(key, Value::Null)]);
        cases.check(
            key,
            result_kind(result),
            if index < 8 { "ok" } else { "InvalidValue" },
        );
    }
    cases.check(
        "duplicate",
        result_kind(Value::new_context(vec![
            entry("a", Value::from(1_i64)),
            entry("a", Value::Null),
        ])),
        "DuplicateContextKey",
    );
    for bytes in [
        b"\xff".as_slice(),
        b"\xed\xa0\x80",
        b"\xf0\x9f",
        b"\xc0\xaf",
    ] {
        cases.check(bytes, result_kind(Value::new_string(bytes)), "InvalidValue");
    }
    for (text, value) in data_cases() {
        let expected = match text.as_bytes()[0] {
            b'n' => ValueKind::Null,
            b't' | b'f' => ValueKind::Boolean,
            b'"' => ValueKind::String,
            b'[' => ValueKind::List,
            b'{' => ValueKind::Context,
            _ => ValueKind::Number,
        };
        cases.check((text, "kind"), value.kind(), expected);
        cases.check(
            (text, "is_null"),
            value.is_null(),
            expected == ValueKind::Null,
        );
        let clone = value.clone();
        for (kind, present, shared) in [
            (
                ValueKind::String,
                value.as_str().is_some(),
                value
                    .as_str()
                    .zip(clone.as_str())
                    .map(|(a, b)| std::ptr::eq(a, b)),
            ),
            (
                ValueKind::List,
                value.as_list().is_some(),
                value
                    .as_list()
                    .zip(clone.as_list())
                    .map(|(a, b)| std::ptr::eq(a, b)),
            ),
            (
                ValueKind::Context,
                value.as_entries().is_some(),
                value
                    .as_entries()
                    .zip(clone.as_entries())
                    .map(|(a, b)| std::ptr::eq(a, b)),
            ),
            (ValueKind::Number, value.as_number().is_some(), None),
            (ValueKind::Boolean, value.as_bool().is_some(), None),
        ] {
            cases.check((text, kind), present, expected == kind);
            if let Some(shared) = shared {
                cases.check((text, "shares backing"), shared, true);
            }
        }
    }
    let value = object(&[("b", Value::Null), ("a", Value::Boolean(true))]);
    cases.check(
        "ordered",
        value
            .as_entries()
            .unwrap()
            .iter()
            .map(|v| v.name.as_ref())
            .collect::<Vec<_>>(),
        vec!["b", "a"],
    );
    cases.check("absent", value.get("z").map(Value::kind), None::<ValueKind>);
    cases.check(
        "present null",
        value.get("b").map(Value::kind),
        Some(ValueKind::Null),
    );
    cases.finish();
}

#[derive(Clone)]
enum InputType {
    Any,
    Atom(ValueKind),
    List(Box<InputType>),
    Record(Box<InputType>, Box<InputType>),
}

impl InputType {
    fn shape(&self) -> Shape {
        match self {
            Self::Any => Shape::any(),
            Self::Atom(ValueKind::Number) => Shape::number(),
            Self::Atom(ValueKind::String) => Shape::string(),
            Self::Atom(ValueKind::Boolean) => Shape::boolean(),
            Self::Atom(_) => unreachable!(),
            Self::List(element) => Shape::list(element.shape()).unwrap(),
            Self::Record(required, optional) => {
                Shape::context([("a", required.shape())], [("b", optional.shape())]).unwrap()
            }
        }
    }

    fn accepts(&self, value: &Value) -> bool {
        if value.kind() == ValueKind::Null {
            return true;
        }
        match self {
            Self::Any => true,
            Self::Atom(kind) => value.kind() == *kind,
            Self::List(element) => value
                .as_list()
                .is_some_and(|items| items.iter().all(|v| element.accepts(v))),
            Self::Record(required, optional) => value.as_entries().is_some_and(|entries| {
                value.get("a").is_some()
                    && entries.iter().all(|item| match item.name.as_ref() {
                        "a" => required.accepts(&item.value),
                        "b" => optional.accepts(&item.value),
                        _ => false,
                    })
            }),
        }
    }
}

#[test]
fn shape_kind_product_and_closed_nested_contexts() {
    use InputType::*;
    let mut cases = Cases::default();
    let atoms = [
        Any,
        Atom(ValueKind::Number),
        Atom(ValueKind::String),
        Atom(ValueKind::Boolean),
    ];
    let mut types: Vec<_> = atoms.to_vec();
    types.extend(atoms.iter().cloned().map(|atom| List(Box::new(atom))));
    types.extend(atoms.iter().flat_map(|a| {
        atoms
            .iter()
            .map(move |b| Record(Box::new(a.clone()), Box::new(b.clone())))
    }));
    types.extend([
        List(Box::new(List(Box::new(Atom(ValueKind::Number))))),
        List(Box::new(Record(
            Box::new(Atom(ValueKind::Number)),
            Box::new(Any),
        ))),
        Record(
            Box::new(List(Box::new(Atom(ValueKind::Number)))),
            Box::new(Any),
        ),
        Record(
            Box::new(Any),
            Box::new(Record(Box::new(Any), Box::new(Any))),
        ),
    ]);
    for (index, kind) in types.into_iter().enumerate() {
        let env = Environment::from_declarations([Declaration::new("x", kind.shape())]).unwrap();
        let program = env.compile("x").unwrap();
        let mut rows = data_cases();
        rows.extend([
            (r#"{"a":null}"#, object(&[("a", Value::Null)])),
            (r#"{"b":1}"#, object(&[("b", Value::from(1_i64))])),
            (
                r#"{"a":1,"b":null}"#,
                object(&[("a", Value::from(1_i64)), ("b", Value::Null)]),
            ),
            (
                r#"{"a":1,"c":null}"#,
                object(&[("a", Value::from(1_i64)), ("c", Value::Null)]),
            ),
            (
                r#"{"a":[1]}"#,
                object(&[("a", list(vec![Value::from(1_i64)]))]),
            ),
            (
                r#"[{"a":1}]"#,
                list(vec![object(&[("a", Value::from(1_i64))])]),
            ),
            (
                r#"{"b":{"a":null},"a":null}"#,
                object(&[("b", object(&[("a", Value::Null)])), ("a", Value::Null)]),
            ),
        ]);
        for (expected, value) in rows {
            let accepts = kind.accepts(&value);
            let result = env.prepare_input([("x", value)]);
            let actual = match result {
                Ok(prepared) => value_result(program.evaluate_prepared_value(&prepared)),
                Err(e) => format!("{e:?}"),
            };
            cases.check(
                (index, expected),
                actual,
                if accepts {
                    format!("value {expected}")
                } else {
                    "InvalidValue".to_owned()
                },
            );
        }
    }
    let values = [
        Value::Null,
        Value::Boolean(false),
        Value::from(1_i64),
        Value::new_string(b"x").unwrap(),
        list(vec![]),
        object(&[]),
    ];
    for (i, required) in atoms.iter().enumerate() {
        for (j, optional) in atoms.iter().enumerate() {
            let kind = Record(Box::new(required.clone()), Box::new(optional.clone()));
            let env =
                Environment::from_declarations([Declaration::new("x", kind.shape())]).unwrap();
            for a in values.iter().map(Some).chain([None]) {
                for b in values.iter().map(Some).chain([None]) {
                    let entries: Vec<_> = [("a", a), ("b", b)]
                        .into_iter()
                        .filter_map(|(key, value)| value.map(|v| (key, v.clone())))
                        .collect();
                    let value = object(&entries);
                    let expected = if kind.accepts(&value) {
                        "ok"
                    } else {
                        "InvalidValue"
                    };
                    cases.check(
                        (i, j, a.map(Value::kind), b.map(Value::kind)),
                        result_kind(env.prepare_input([("x", value)])),
                        expected,
                    );
                }
            }
        }
    }
    cases.finish();
}

#[test]
fn declaration_and_prepared_input_names_and_absence() {
    let mut cases = Cases::default();
    for (name, declaration, field, input) in [
        ("x", "ok", "ok", "ok"),
        ("é", "ok", "ok", "UndeclaredInput"),
        ("𐐀", "ok", "ok", "UndeclaredInput"),
        ("X", "ok", "ok", "UndeclaredInput"),
        (
            "",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        (
            " x",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        (
            "x ",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        (
            "x/*a*/",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        (
            "e\u{301}",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        (
            "1x",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        (
            "true",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        (
            "external",
            "InvalidDeclaration",
            "InvalidDeclaration",
            "UndeclaredInput",
        ),
        ("item", "InvalidDeclaration", "ok", "UndeclaredInput"),
        ("sum", "InvalidDeclaration", "ok", "UndeclaredInput"),
        ("divround", "InvalidDeclaration", "ok", "UndeclaredInput"),
    ] {
        cases.check(
            ("any declaration", name),
            result_kind(Environment::new([name])),
            declaration,
        );
        cases.check(
            ("typed declaration", name),
            result_kind(Environment::from_declarations([Declaration::new(
                name,
                Shape::number(),
            )])),
            declaration,
        );
        cases.check(
            ("required", name),
            result_kind(Shape::context([(name, Shape::any())], [])),
            field,
        );
        cases.check(
            ("optional", name),
            result_kind(Shape::context([], [(name, Shape::any())])),
            field,
        );
        cases.check(
            ("input", name),
            result_kind(
                Environment::new(["x"])
                    .unwrap()
                    .prepare_input([(name, Value::Null)]),
            ),
            input,
        );
    }
    cases.check(
        "duplicate declaration",
        result_kind(Environment::new(["x", "x"])),
        "DuplicateDeclaration",
    );
    for (required, optional) in [
        (vec![("a", Shape::any()), ("a", Shape::any())], vec![]),
        (vec![], vec![("a", Shape::any()), ("a", Shape::any())]),
        (vec![("a", Shape::any())], vec![("a", Shape::number())]),
    ] {
        cases.check(
            "duplicate field",
            result_kind(Shape::context(required, optional)),
            "DuplicateDeclaration",
        );
    }
    let env = Environment::new(["x"]).unwrap();
    cases.check(
        "duplicate input",
        result_kind(env.prepare_input([("x", Value::Null), ("x", Value::Null)])),
        "DuplicateInput",
    );
    let missing = env.prepare_input([]).unwrap();
    let present = env.prepare_input([("x", Value::Null)]).unwrap();
    for (source, absent, supplied) in [
        ("x", "null error UNKNOWN_NAME", "value null"),
        ("1", "value 1", "value 1"),
        ("if true then 1 else x", "value 1", "value 1"),
    ] {
        let program = env.compile(source).unwrap();
        cases.check(
            (source, "absent"),
            observed(program.evaluate_prepared(&missing)),
            absent,
        );
        cases.check(
            (source, "present"),
            observed(program.evaluate_prepared(&present)),
            supplied,
        );
    }
    cases.finish();
}

#[test]
fn shape_member_checks_include_dead_code_and_stop_at_expression_boundaries() {
    let mut cases = Cases::default();
    let child = Shape::context([("n", Shape::number())], [("maybe", Shape::string())]).unwrap();
    let root = Shape::context(
        [("a", child.clone()), ("flag", Shape::boolean())],
        [
            ("b", child.clone()),
            ("wide", Shape::any()),
            ("rows", Shape::list(child).unwrap()),
        ],
    )
    .unwrap();
    let env = Environment::from_declarations([Declaration::new("x", root)]).unwrap();
    for (source, member, code) in [
        ("x.gone", "gone", "MISSING_FIELD"),
        ("(x).gone", "gone", "MISSING_FIELD"),
        ("((x)).gone", "gone", "MISSING_FIELD"),
        ("x.a.gone", "gone", "MISSING_FIELD"),
        ("x.b.gone", "gone", "MISSING_FIELD"),
        ("x.a.n.gone", "gone", "TYPE_MISMATCH"),
        ("x.b.maybe.gone", "gone", "TYPE_MISMATCH"),
        ("x.flag.gone", "gone", "TYPE_MISMATCH"),
        ("if true then 1 else x.b.gone", "gone", "MISSING_FIELD"),
        (
            "{f: function(p) x.b.gone, output: 0}.output",
            "gone",
            "MISSING_FIELD",
        ),
        ("x.a.é", "é", "MISSING_FIELD"),
    ] {
        let actual = env.compile(source).err();
        let start = source.rfind(member).unwrap();
        cases.check(
            source,
            actual.as_ref().map(diagnostic),
            Some((code, start, start + member.len())),
        );
    }
    for source in [
        "x.b",
        "x.b.n",
        "(x.a).gone",
        "x.rows.gone",
        "x.wide.gone",
        "x.rows[1].gone",
        "get value(x, \"gone\")",
        "x + 1",
        "x > 0",
        "{x:{gone:1}, y:x.gone}.y",
        "{f: function(x) x.gone, r:f({gone:1})}.r",
        "for x in [{gone:1}] return x.gone",
        "[{gone:1}][item.gone=1]",
        "(if true then x else x).gone",
    ] {
        cases.check(source, result_kind(env.compile(source)), "ok");
    }
    let required = [
        ("a", object(&[("n", Value::from(1_i64))])),
        ("flag", Value::Boolean(true)),
    ];
    let missing = env.prepare_input([("x", object(&required))]).unwrap();
    let null = env
        .prepare_input([(
            "x",
            object(&[required[0].clone(), required[1].clone(), ("b", Value::Null)]),
        )])
        .unwrap();
    for (source, absent, present) in [
        ("x.b", "value null", "value null"),
        ("get value(x, \"b\")", "value null", "value null"),
        (
            "get entries(x).key",
            r#"value ["a","flag"]"#,
            r#"value ["a","flag","b"]"#,
        ),
        ("(x.a).gone", "value null", "value null"),
    ] {
        let p = env.compile(source).unwrap();
        cases.check(
            (source, "absent"),
            observed(p.evaluate_prepared(&missing)),
            absent,
        );
        cases.check(
            (source, "present"),
            observed(p.evaluate_prepared(&null)),
            present,
        );
    }
    cases.finish();
}

#[test]
fn declared_member_chain_propagates_absence_and_null() {
    let child = Shape::context([("n", Shape::number())], []).unwrap();
    let root = Shape::context([], [("b", child)]).unwrap();
    let env = Environment::from_declarations([Declaration::new("x", root)]).unwrap();
    let program = env.compile("x.b.n").unwrap();
    for value in [object(&[]), object(&[("b", Value::Null)])] {
        let input = env.prepare_input([("x", value)]).unwrap();
        let outcome = program.evaluate_prepared(&input).unwrap();
        assert!(
            matches!(outcome, EvaluationOutcome::Value(Value::Null)),
            "{outcome:?}"
        );
    }
}

#[test]
fn source_type_syntax_and_no_implicit_conversion_for_host_data() {
    let mut cases = Cases::default();
    let env = Environment::new(["x", "y"])
        .unwrap()
        .with_host_functions(vec![HostFunction::new("echo", &["value"], |_, args| {
            Ok(host_ok(args[0].clone()))
        })])
        .unwrap();
    for (_, value) in data_cases() {
        for (source, expected_kind) in [
            ("x instance of number", Some(ValueKind::Number)),
            ("x instance of string", Some(ValueKind::String)),
            ("x instance of boolean", Some(ValueKind::Boolean)),
            ("x instance of Null", Some(ValueKind::Null)),
            ("x instance of Any", None),
        ] {
            let expected = expected_kind.map_or(!value.is_null(), |kind| kind == value.kind());
            let program = env.compile(source).unwrap();
            let input = env.prepare_input([("x", value.clone())]).unwrap();
            cases.check(
                (source, json(&value)),
                observed(program.evaluate_prepared(&input)),
                format!("value {expected}"),
            );
        }
    }
    for source in [
        "x instance of list<number>",
        "x instance of context<a:number>",
        "x instance of UserType",
        "{f:function(x:number) x, r:f(1)}.r",
        "{f:function(x) external {java:{}}}",
        "echo",
    ] {
        cases.check(
            source,
            env.compile(source).err().as_ref().map(|d| d.code.as_ref()),
            Some("SUBSET_UNSUPPORTED"),
        );
    }
    let input = env
        .prepare_input([
            ("x", Value::from(1_i64)),
            ("y", list(vec![Value::from(1_i64)])),
        ])
        .unwrap();
    for (source, expected) in [
        ("echo(x)", "value 1"),
        ("echo(y)", "value [1]"),
        ("x in y", "value true"),
        ("1 in [1]", "value true"),
        ("x + y", "null error TYPE_MISMATCH"),
        ("-y", "null error TYPE_MISMATCH"),
        ("y < x", "null error TYPE_MISMATCH"),
        ("x = y", "null error TYPE_MISMATCH"),
        ("count(x)", "invalid SUBSET_UNSUPPORTED []"),
        ("abs(y)", "invalid SUBSET_UNSUPPORTED []"),
    ] {
        cases.check(
            source,
            observed(env.compile(source).unwrap().evaluate_prepared(&input)),
            expected,
        );
    }
    cases.finish();
}

#[test]
fn host_registration_raw_names_reserved_names_and_replacement() {
    let mut cases = Cases::default();
    let env = Environment::new(["x"]).unwrap();
    let function = |name: &str, params: &[&str]| {
        HostFunction::new(name, params, |_, _| Ok(host_ok(Value::Null)))
    };
    for name in [
        "",
        "a b",
        " a",
        "a ",
        "a/*0*/",
        "1a",
        "e\u{301}",
        "😀",
        "a-b",
        "a\u{200d}",
    ] {
        cases.check(
            ("function", name),
            result_kind(env.clone().with_host_functions(vec![function(name, &[])])),
            "InvalidFunctionName",
        );
        cases.check(
            ("parameter", name),
            result_kind(
                env.clone()
                    .with_host_functions(vec![function("f", &[name])]),
            ),
            "InvalidParameterName",
        );
    }
    for name in [
        "true", "null", "external", "item", "partial", "count", "sum", "date", "div", "divround",
    ] {
        cases.check(
            ("function", name),
            result_kind(env.clone().with_host_functions(vec![function(name, &[])])),
            "ReservedFunctionName",
        );
        cases.check(
            ("parameter", name),
            result_kind(
                env.clone()
                    .with_host_functions(vec![function("f", &[name])]),
            ),
            "ReservedParameterName",
        );
    }
    for name in ["a", "A", "한", "𐐀", "é", "_", "x2"] {
        cases.check(
            name,
            result_kind(
                env.clone()
                    .with_host_functions(vec![function(name, &[name])]),
            ),
            "ok",
        );
    }
    for (defs, error) in [
        (
            vec![function("x", &[])],
            HostRegistrationError::DuplicateFunction,
        ),
        (
            vec![function("f", &[]), function("f", &[])],
            HostRegistrationError::DuplicateFunction,
        ),
        (
            vec![function("f", &["a", "a"])],
            HostRegistrationError::DuplicateParameter,
        ),
    ] {
        cases.check(
            error.clone(),
            result_kind(env.clone().with_host_functions(defs)),
            format!("{error:?}"),
        );
    }
    let old = env.with_host_functions(vec![function("f", &[])]).unwrap();
    let new = old
        .clone()
        .with_host_functions(vec![function("g", &[])])
        .unwrap();
    cases.check(
        "f removed",
        new.compile("f()").err().as_ref().map(|d| d.code.as_ref()),
        Some("SUBSET_UNSUPPORTED"),
    );
    cases.check(
        "g added",
        observed(new.compile("g()").unwrap().evaluate()),
        "value null",
    );
    cases.check(
        "old environment",
        observed(old.compile("f()").unwrap().evaluate()),
        "value null",
    );
    cases.finish();
}

#[test]
fn host_arguments_values_order_counts_and_effect_boundaries() {
    let mut cases = Cases::default();
    let log = Arc::new(Mutex::new(Vec::<String>::new()));
    let inside = log.clone();
    let pack_log = log.clone();
    let env = Environment::new(["x", "y"])
        .unwrap()
        .with_host_functions(vec![
            HostFunction::new("mark", &["value"], move |_, args| {
                inside.lock().unwrap().push(json(&args[0]));
                Ok(host_ok(args[0].clone()))
            }),
            HostFunction::new("pack", &["first", "second"], move |_, args| {
                pack_log.lock().unwrap().push("pack".into());
                Ok(host_ok(list(args.to_vec())))
            }),
        ])
        .unwrap();

    for (source, expected, events) in [
        ("pack()", "null error INVALID_ARITY", vec![]),
        ("pack(mark(1))", "null error INVALID_ARITY", vec!["1"]),
        (
            "pack(mark(1),mark(2),mark(3))",
            "null error INVALID_ARITY",
            vec!["1", "2", "3"],
        ),
        (
            "(pack(mark(1),mark(2)))",
            "value [1,2]",
            vec!["1", "2", "pack"],
        ),
        (
            "pack(second:mark(2),first:mark(1))",
            "value [1,2]",
            vec!["2", "1", "pack"],
        ),
        ("pack(second:mark(2))", "value [null,2]", vec!["2", "pack"]),
        ("pack(first:mark(1))", "value [1,null]", vec!["1", "pack"]),
        (
            "{a:mark(1), b:pack(a,a)}.b",
            "value [1,1]",
            vec!["1", "pack"],
        ),
        (
            "{f:function(a,b) a, r:f(mark(1),mark(2))}.r",
            "value 1",
            vec!["1", "2"],
        ),
        (
            "{f:function(a) mark(a), r:f(1)+f(2)}.r",
            "value 3",
            vec!["1", "2"],
        ),
        ("{f:function(a) mark(a), r:1}.r", "value 1", vec![]),
        ("mark(1)+mark(2)", "value 3", vec!["1", "2"]),
        ("mark(1)=mark(2)", "value false", vec!["1", "2"]),
        ("mark(1) in mark([1,2])", "value true", vec!["1", "[1,2]"]),
        (
            "if mark(false) then mark(1) else mark(2)",
            "value 2",
            vec!["false", "2"],
        ),
        ("mark(false) and mark(true)", "value false", vec!["false"]),
        ("mark(true) or mark(false)", "value true", vec!["true"]),
        ("null and mark(false)", "value false", vec!["false"]),
        ("null or mark(true)", "value true", vec!["true"]),
        (
            "all(mark(false),mark(true))",
            "value false",
            vec!["false", "true"],
        ),
        (
            "any(mark(true),mark(false))",
            "value true",
            vec!["true", "false"],
        ),
        ("mark(null)[mark(1)]", "value null", vec!["null"]),
        ("[][mark(1)]", "value null", vec!["1"]),
        (
            "for a in mark([1,2]) return mark(a)",
            "value [1,2]",
            vec!["[1,2]", "1", "2"],
        ),
        ("for a in [] return mark(a)", "value []", vec![]),
        (
            "some a in [mark(1),mark(2)] satisfies mark(a)=1",
            "value true",
            vec!["1", "2", "1"],
        ),
        (
            "every a in [mark(1),mark(2)] satisfies mark(a)=2",
            "value false",
            vec!["1", "2", "1"],
        ),
        ("some a in [] satisfies mark(a)=1", "value false", vec![]),
        ("every a in [] satisfies mark(a)=1", "value true", vec![]),
        (
            "[1,2][mark(item)>0][mark(item)>1]",
            "value [2]",
            vec!["1", "2", "1", "2"],
        ),
        ("[][mark(item)>0]", "value []", vec![]),
        ("{a:mark(1),b:mark(2)}.a", "value 1", vec!["1", "2"]),
        ("count([mark(1),mark(2)])", "value 2", vec!["1", "2"]),
        ("[mark(null),mark(2)]", "value [null,2]", vec!["null", "2"]),
        (
            "[mark(1),missing_field({}),mark(2)]",
            "compile SUBSET_UNSUPPORTED",
            vec![],
        ),
        ("[mark(1),{}.a,mark(2)]", "value [1,null,2]", vec!["1", "2"]),
        (
            r#"[mark(1),1 + "",mark(2)]"#,
            "null error TYPE_MISMATCH",
            vec!["1"],
        ),
        (
            "[mark(1),count(1),mark(2)]",
            "invalid SUBSET_UNSUPPORTED []",
            vec!["1"],
        ),
        (
            "pack(first:1, first:2)",
            "compile SUBSET_UNSUPPORTED",
            vec![],
        ),
        ("pack(wrong:mark(1))", "compile SUBSET_UNSUPPORTED", vec![]),
        ("pack(first:1, 2)", "compile SYNTAX_ERROR", vec![]),
    ] {
        let actual = match env.compile(source) {
            Ok(p) => {
                cases.check(
                    (source, "compile no effects"),
                    log.lock().unwrap().is_empty(),
                    true,
                );
                observed(p.evaluate())
            }
            Err(d) => format!("compile {}", d.code),
        };
        cases.check(source, actual, expected);
        cases.check(
            (source, "effects"),
            std::mem::take(&mut *log.lock().unwrap()),
            events,
        );
    }
    for (source, label, span) in [
        ("pack(extra: 1)", "extra", (5, 10)),
        ("pack(first:1, first:2)", "first", (14, 19)),
        ("pack(a - b: 1)", "a - b", (5, 10)),
    ] {
        let d = env.compile(source).err();
        cases.check(
            label,
            d.as_ref().map(diagnostic),
            Some(("SUBSET_UNSUPPORTED", span.0, span.1)),
        );
    }
    let rows = data_cases();
    let plain = env.compile("pack(x,y)").unwrap();
    let named = env.compile("pack(second:y,first:x)").unwrap();
    for (x, a) in &rows {
        for (y, b) in &rows {
            let input = env
                .prepare_input([("x", a.clone()), ("y", b.clone())])
                .unwrap();
            let expected = format!("value [{x},{y}]");
            cases.check(
                ("positional", x, y),
                observed(plain.evaluate_prepared(&input)),
                &expected,
            );
            cases.check(
                ("named", x, y),
                observed(named.evaluate_prepared(&input)),
                expected,
            );
        }
    }
    cases.finish();
}

#[test]
fn callback_reports_preserve_warnings_errors_labels_and_call_site() {
    let mut cases = Cases::default();
    let env = empty_env()
        .with_host_functions(vec![
            HostFunction::new("notice", &["x"], |_, args| {
                Ok(HostCallReport::Success {
                    value: args[0].clone(),
                    warnings: vec![issue("FIRST"), issue("SECOND")],
                })
            }),
            HostFunction::new("fail", &[], |_, _| {
                Ok(HostCallReport::Failure {
                    warnings: vec![issue("BEFORE")],
                    error: issue("FAILED"),
                })
            }),
            HostFunction::new("empty_warn", &[], |_, _| {
                Ok(HostCallReport::Success {
                    value: Value::Null,
                    warnings: vec![issue("")],
                })
            }),
            HostFunction::new("empty_fail", &[], |_, _| {
                Ok(HostCallReport::Failure {
                    warnings: vec![],
                    error: issue(""),
                })
            }),
            HostFunction::new("rust_err", &[], |_, _| {
                Err(std::io::Error::other("callback error").into())
            }),
            HostFunction::new("panics", &[], |_, _| panic!("callback panic")),
        ])
        .unwrap();
    for (source, expected, by_value) in [
        (
            "notice(1)",
            r#"value 1 warnings ["FIRST", "SECOND"] error None"#,
            "value 1",
        ),
        (
            "notice(null)",
            r#"value null warnings ["FIRST", "SECOND"] error None"#,
            "value null",
        ),
        (
            "[notice(1),notice(2)]",
            r#"value [1,2] warnings ["FIRST", "SECOND", "FIRST", "SECOND"] error None"#,
            "value [1,2]",
        ),
        (
            "fail()",
            r#"value null warnings ["BEFORE"] error Some("FAILED")"#,
            "diagnostic FAILED",
        ),
        (
            "[notice(1),fail(),notice(2)]",
            r#"value null warnings ["FIRST", "SECOND", "BEFORE"] error Some("FAILED")"#,
            "diagnostic FAILED",
        ),
        (
            "[notice(1),count(1),notice(2)]",
            r#"invalid SUBSET_UNSUPPORTED ["FIRST", "SECOND"]"#,
            "diagnostic SUBSET_UNSUPPORTED",
        ),
        (
            "[notice(1),{}.a,notice(2)]",
            r#"value [1,null,2] warnings ["FIRST", "SECOND", "FIRST", "SECOND"] error None"#,
            "value [1,null,2]",
        ),
        (
            r#"[notice(1),1 + "",notice(2)]"#,
            r#"value null warnings ["FIRST", "SECOND"] error Some("TYPE_MISMATCH")"#,
            "diagnostic TYPE_MISMATCH",
        ),
        (
            "empty_warn()",
            "runtime InvalidHostReport",
            "runtime InvalidHostReport",
        ),
        (
            "empty_fail()",
            "runtime InvalidHostReport",
            "runtime InvalidHostReport",
        ),
        ("rust_err()", "runtime HostError", "runtime HostError"),
        ("panics()", "runtime HostPanic", "runtime HostPanic"),
    ] {
        let p = env.compile(source).unwrap();
        let input = env.prepare_input([]).unwrap();
        cases.check((source, "default"), observed(p.evaluate()), expected);
        cases.check(
            (source, "prepared"),
            observed(p.evaluate_prepared(&input)),
            expected,
        );
        cases.check(
            (source, "explicit"),
            observed(p.evaluate_with_context(Some(&input), &EvaluationContext::new())),
            expected,
        );
        cases.check(
            (source, "value"),
            value_result(p.evaluate_value()),
            by_value,
        );
        cases.check(
            (source, "prepared value"),
            value_result(p.evaluate_prepared_value(&input)),
            by_value,
        );
    }
    let source = "[\"é\",\r\n notice(1), fail()]";
    let options = CompileOptions {
        source_id: "출처".as_bytes(),
    };
    let p = env
        .compile_with_options(source.as_bytes(), options)
        .unwrap();
    let outcome = p.evaluate().unwrap();
    if let EvaluationOutcome::WithWarnings {
        warnings, error, ..
    } = outcome
    {
        for (code, d, operation, call, column) in [
            ("FIRST", &warnings[0], "notice", "notice(1)", 2),
            ("SECOND", &warnings[1], "notice", "notice(1)", 2),
            ("BEFORE", &warnings[2], "fail", "fail()", 13),
            ("FAILED", &error.unwrap(), "fail", "fail()", 13),
        ] {
            let start = source.find(call).unwrap();
            cases.check(code, diagnostic(d), (code, start, start + call.len()));
            cases.check(
                (code, "site"),
                (
                    d.source_id(),
                    d.operation.as_ref(),
                    d.span.line,
                    d.span.column,
                ),
                ("출처", operation, 2, column),
            );
            cases.check(
                (code, "issue"),
                (d.message.to_string(), d.cause.to_string()),
                (format!("message {code}"), format!("cause {code}")),
            );
        }
    } else {
        cases.check("report", outcome, "WithWarnings");
    }
    cases.finish();
}

#[test]
fn cancellation_before_invocation_and_after_callback_return_keeps_effects() {
    let mut cases = Cases::default();
    let key = ContextKey::new();
    let signal_key = key.clone();
    let effects = Arc::new(Mutex::new(Vec::<String>::new()));
    let entered = effects.clone();
    let env = empty_env()
        .with_host_functions(vec![
            HostFunction::new("stop", &["kind"], move |context, args| {
                let mode = args[0].as_str().unwrap();
                entered.lock().unwrap().push(mode.to_owned());
                context
                    .value::<feelite::CancellationSignal>(&signal_key)
                    .unwrap()
                    .cancel();
                assert!(context.is_cancelled());
                match mode {
                    "error" => Err(std::io::Error::other("after cancellation").into()),
                    "panic" => panic!("after cancellation"),
                    "failure" => Ok(HostCallReport::Failure {
                        warnings: vec![],
                        error: issue("FAILED"),
                    }),
                    "invalid" => Ok(HostCallReport::Success {
                        value: Value::Null,
                        warnings: vec![issue("")],
                    }),
                    _ => Ok(host_ok(Value::Null)),
                }
            }),
            HostFunction::new("later", &[], |_, _| {
                panic!("cancelled callback must not run")
            }),
        ])
        .unwrap();
    for (source, precancel, expected, calls) in [
        (r#"stop("success")"#, true, "runtime Cancelled", vec![]),
        (
            r#"stop("success")"#,
            false,
            "runtime Cancelled",
            vec!["success"],
        ),
        (
            r#"[stop("success"),later()]"#,
            false,
            "runtime Cancelled",
            vec!["success"],
        ),
        (
            r#"stop("failure")"#,
            false,
            "runtime Cancelled",
            vec!["failure"],
        ),
        (
            r#"stop("invalid")"#,
            false,
            "runtime Cancelled",
            vec!["invalid"],
        ),
        (
            r#"stop("error")"#,
            false,
            "runtime HostError",
            vec!["error"],
        ),
        (
            r#"stop("panic")"#,
            false,
            "runtime HostPanic",
            vec!["panic"],
        ),
    ] {
        let p = env.compile(source).unwrap();
        let (context, signal) = EvaluationContext::cancellable();
        let context = context.with_value(&key, signal.clone());
        if precancel {
            signal.cancel();
        }
        cases.check(
            source,
            observed(p.evaluate_with_context(None, &context)),
            expected,
        );
        cases.check(
            (source, "effects"),
            std::mem::take(&mut *effects.lock().unwrap()),
            calls,
        );
    }
    let (context, signal) = EvaluationContext::cancellable();
    for (source, expected) in [("null", "value null"), ("1", "value 1"), ("1+2", "value 3")] {
        let p = compile(source).unwrap();
        cases.check(
            source,
            observed(p.evaluate_with_context(None, &context)),
            expected,
        );
    }
    signal.cancel();
    for source in ["null", "1", "1+2"] {
        let p = compile(source).unwrap();
        cases.check(
            (source, "pre-cancelled"),
            observed(p.evaluate_with_context(None, &context)),
            "runtime Cancelled",
        );
    }
    let returned = Arc::new(Mutex::new(Vec::new()));
    let first_events = returned.clone();
    let second_events = returned.clone();
    let key_in_callback = key.clone();
    let env = empty_env()
        .with_host_functions(vec![
            HostFunction::new("first_call", &[], move |_, _| {
                first_events.lock().unwrap().push("first");
                Ok(host_ok(Value::from(1_i64)))
            }),
            HostFunction::new("second_call", &[], move |context, _| {
                second_events.lock().unwrap().push("second");
                context.value(&key_in_callback).unwrap().cancel();
                Ok(host_ok(Value::from(2_i64)))
            }),
        ])
        .unwrap();
    let (context, signal) = EvaluationContext::cancellable();
    let context = context.with_value(&key, signal.clone());
    let first = env.compile("first_call()").unwrap();
    let completed = first.evaluate_with_context(None, &context);
    let sequence = env
        .compile("[first_call(),second_call(),first_call()]")
        .unwrap();
    cases.check(
        "cancel after first callback",
        observed(sequence.evaluate_with_context(None, &context)),
        "runtime Cancelled",
    );
    cases.check("completed evaluation", observed(completed), "value 1");
    cases.check(
        "no callback after cancellation",
        observed(first.evaluate_with_context(None, &context)),
        "runtime Cancelled",
    );
    cases.check(
        "already executed effects",
        std::mem::take(&mut *returned.lock().unwrap()),
        vec!["first", "first", "second"],
    );
    cases.finish();
}

#[test]
fn function_markers_are_rejected_at_all_host_data_boundaries() {
    let mut cases = Cases::default();
    let closure = compile("{f:function(a) a}")
        .unwrap()
        .evaluate_value()
        .unwrap();
    let marker = closure.get("f").unwrap().clone();
    cases.check("function kind", marker.kind(), ValueKind::Function);
    for (name, value) in [
        ("direct", marker.clone()),
        ("context", closure),
        ("list", list(vec![marker.clone()])),
        ("nested", object(&[("a", list(vec![marker]))])),
    ] {
        cases.check(
            (name, "standard"),
            result_kind(value.to_json(usize::MAX)),
            "UnsupportedType",
        );
        cases.check(
            (name, "tagged"),
            result_kind(value.to_tagged_json(usize::MAX)),
            "UnsupportedType",
        );
        let env = Environment::new(["x"]).unwrap();
        cases.check(
            (name, "prepared"),
            result_kind(env.prepare_input([("x", value.clone())])),
            "InvalidValue",
        );
        let env = empty_env()
            .with_host_functions(vec![HostFunction::new("f", &[], move |_, _| {
                Ok(host_ok(value.clone()))
            })])
            .unwrap();
        cases.check(
            (name, "host return"),
            observed(env.compile("f()").unwrap().evaluate()),
            "runtime HostInvalidValue(InvalidValue)",
        );
    }
    let count = Arc::new(Mutex::new(0));
    let calls = count.clone();
    let env = empty_env()
        .with_host_functions(vec![HostFunction::new("f", &["a"], move |_, _| {
            *calls.lock().unwrap() += 1;
            Ok(host_ok(Value::Null))
        })])
        .unwrap();
    let big = "9".repeat(38);
    for expr in [
        format!("({big}+1)"),
        format!("[{big}+1]"),
        format!("{{x:{big}+1}}"),
    ] {
        let source = format!("f({expr})");
        cases.check(
            &source,
            observed(env.compile(&source).unwrap().evaluate()),
            "null error NUMBER_OVERFLOW",
        );
    }
    cases.check(
        "out of range never passed to callback",
        *count.lock().unwrap(),
        0,
    );
    cases.finish();
}

#[test]
fn compile_options_source_snapshot_and_byte_spans() {
    let mut cases = Cases::default();
    let env = Environment::from_declarations([Declaration::new("x", Shape::number())]).unwrap();
    let options = || CompileOptions {
        source_id: "규칙".as_bytes(),
    };
    for (newline, extra) in [("\n", ""), ("\r", ""), ("\r\n", " "), ("\n", "   ")] {
        let source = format!("if true then 1 else{newline}{extra}x.𐐀");
        let d = env
            .compile_with_options(source.as_bytes(), options())
            .err()
            .unwrap();
        let start = source.find('𐐀').unwrap();
        cases.check(&source, diagnostic(&d), ("TYPE_MISMATCH", start, start + 4));
        cases.check(
            (&source, "location"),
            (d.source_id(), d.span.line, d.span.column),
            ("규칙", 2, extra.len() + 3),
        );
    }
    for label in [b"".as_slice(), b"label", "식별자".as_bytes()] {
        let mut source = String::from("(\"é\")");
        let program =
            compile_with_options(source.as_bytes(), CompileOptions { source_id: label }).unwrap();
        let reference = program.source_ref();
        source.clear();
        drop(program);
        cases.check(label, reference.source_id().as_bytes(), label);
        cases.check(label, reference.text(), "(\"é\")");
        cases.check(
            label,
            (reference.span().line, reference.span().column),
            (0, 0),
        );
    }
    for (bytes, label) in [(b"1".as_slice(), b"\xff".as_slice()), (b"1", b"\xc0\xaf")] {
        let d = compile_with_options(bytes, CompileOptions { source_id: label })
            .err()
            .unwrap();
        cases.check(
            label,
            (d.code.as_ref(), d.source_id()),
            ("INVALID_OPTIONS", ""),
        );
    }
    for bytes in [b"\xff".as_slice(), b"1 \xff", b"\"\xed\xa0\x80\""] {
        let d = compile_with_options(bytes, options()).err().unwrap();
        cases.check(bytes, (d.span.start, d.span.end), (0, bytes.len()));
    }
    let p = compile_with_options(b"count((1))", options()).unwrap();
    match p.evaluate().unwrap() {
        EvaluationOutcome::Invalid { error, .. } => {
            cases.check(
                "R code and label",
                (error.code.as_ref(), error.source_id()),
                ("SUBSET_UNSUPPORTED", "규칙"),
            );
        }
        other => cases.check("R", other, "Invalid"),
    }
    cases.finish();
}

#[test]
fn environment_identity_division_context_values_and_parallel_reuse() {
    let mut cases = Cases::default();
    let original = Environment::new(["x"]).unwrap();
    let clone = original.clone();
    let other = Environment::new(["x"]).unwrap();
    let registered = original.clone().with_host_functions(vec![]).unwrap();
    let p = original.compile("x").unwrap();
    for (name, env, expected) in [
        ("original", &original, "value 1"),
        ("clone", &clone, "value 1"),
        ("independent", &other, "runtime EnvironmentMismatch"),
        ("registered", &registered, "runtime EnvironmentMismatch"),
    ] {
        let input = env.prepare_input([("x", Value::from(1_i64))]).unwrap();
        cases.check(
            (name, "observed"),
            observed(p.evaluate_prepared(&input)),
            expected,
        );
        cases.check(
            (name, "value"),
            value_result(p.evaluate_prepared_value(&input)),
            expected,
        );
        cases.check(
            (name, "explicit"),
            observed(p.evaluate_with_context(Some(&input), &EvaluationContext::new())),
            expected,
        );
    }
    for scale in [i32::MIN, -1, 0, 1, 19, 38, 39, i32::MAX] {
        let result = Environment::from_declarations_with_automatic_rounding_scale([], scale);
        cases.check(
            scale,
            result_kind(result),
            if (0..=38).contains(&scale) {
                "ok"
            } else {
                "InvalidOptions"
            },
        );
    }
    for (mode, scale, source, expected) in [
        (DivisionMode::Div, 0, "1/8", "value 0.125"),
        (DivisionMode::DivRound, 0, "5/2", "value 2"),
        (DivisionMode::DivRound, 0, "7/2", "value 4"),
        (DivisionMode::DivRound, 2, "1/8", "value 0.12"),
        (DivisionMode::Floor, 2, "-5/2", "value -3"),
        (DivisionMode::Ceil, 2, "-5/2", "value -2"),
        (DivisionMode::Floor, 2, "div(5, 2)", "value 2.5"),
        (DivisionMode::Ceil, 2, "divround(1, 8)", "value 0.12"),
    ] {
        let env = Environment::from_declarations_with_division([], mode, scale).unwrap();
        cases.check(
            (mode, scale, source),
            observed(env.compile(source).unwrap().evaluate()),
            expected,
        );
    }
    cases.check(
        "default scale",
        observed(compile("divround(1,3)").unwrap().evaluate()),
        "value 0.3333333333333333333",
    );
    let key = ContextKey::<i64>::new();
    let distinct = ContextKey::<i64>::new();
    let nested_key = key.clone();
    let env = original
        .with_host_functions(vec![HostFunction::new("read", &["x"], move |ctx, args| {
            let added = ctx.value(&nested_key).copied().unwrap_or(0);
            Ok(host_ok(list(vec![args[0].clone(), Value::from(added)])))
        })])
        .unwrap();
    let p = env.compile("read(x)").unwrap();
    let input = env.prepare_input([("x", Value::from(7_i64))]).unwrap();
    let context = EvaluationContext::new().with_value(&key, 3);
    cases.check(
        "context clone key",
        context.value(&key.clone()).copied(),
        Some(3),
    );
    cases.check(
        "context distinct key",
        context.value(&distinct).copied(),
        None::<i64>,
    );
    let newer = context.with_value(&key, 4);
    cases.check(
        "context prior snapshot",
        context.value(&key).copied(),
        Some(3),
    );
    cases.check("context new snapshot", newer.value(&key).copied(), Some(4));
    for _ in 0..3 {
        cases.check(
            "default",
            observed(p.evaluate_prepared(&input)),
            "value [7,0]",
        );
        cases.check(
            "explicit",
            observed(p.evaluate_with_context(Some(&input), &context)),
            "value [7,3]",
        );
    }
    std::thread::scope(|scope| {
        let handles: Vec<_> = (1..=4_i64)
            .map(|number| {
                let (key, p, input) = (&key, &p, &input);
                scope.spawn(move || {
                    let context = EvaluationContext::new().with_value(key, number);
                    observed(p.evaluate_with_context(Some(input), &context))
                })
            })
            .collect();
        for (index, handle) in handles.into_iter().enumerate() {
            cases.check(
                index,
                handle.join().unwrap(),
                format!("value [7,{}]", index + 1),
            );
        }
    });
    cases.finish();
}

#[test]
fn resource_rejection_has_no_partial_values_and_large_host_values_are_accepted() {
    let mut cases = Cases::default();
    let huge = "x".repeat(80_000);
    let direct = Value::String(huge.clone().into());
    let env = Environment::new(["x", "y"]).unwrap();
    cases.check(
        "new_string bytes",
        result_kind(Value::new_string(huge.as_bytes())),
        "ok",
    );
    cases.check(
        "new_list contains oversize string",
        result_kind(Value::new_list(vec![direct.clone()])),
        "ok",
    );
    cases.check(
        "new_context contains oversize string",
        result_kind(Value::new_context(vec![entry("a", direct.clone())])),
        "ok",
    );
    cases.check(
        "standard oversized string",
        result_kind(Value::from_json(format!("\"{huge}\"").as_bytes())),
        "ok",
    );
    cases.check(
        "tagged oversized string",
        result_kind(Value::from_tagged_json(
            envelope(&format!(r#"["string","{huge}"]"#)).as_bytes(),
        )),
        "ok",
    );
    cases.check(
        "to_json direct oversized string",
        result_kind(direct.to_json(1024)),
        "ResourceLimit",
    );
    cases.check(
        "to_tagged_json direct oversized string",
        result_kind(direct.to_tagged_json(1024)),
        "ResourceLimit",
    );
    cases.check(
        "prepared direct oversized string",
        result_kind(env.prepare_input([("x", direct.clone())])),
        "ok",
    );
    cases.check(
        "item limit",
        result_kind(Value::new_list(vec![Value::Null; 110_000])),
        "ok",
    );
    let leaf = Value::new_string("x".repeat(60_000).as_bytes()).unwrap();
    let allowed = list(vec![leaf.clone(); 10]);
    cases.check(
        "two independent 600 KB values",
        result_kind(env.prepare_input([("x", allowed.clone()), ("y", allowed)])),
        "ok",
    );
    cases.check(
        "value bytes limit",
        result_kind(Value::new_list(vec![leaf; 20])),
        "ok",
    );
    cases.check(
        "compile byte limit",
        compile(&format!("{}1", " ".repeat(80_000)))
            .err()
            .as_ref()
            .map(|d| d.code.as_ref()),
        Some("COMPILE_LIMIT"),
    );
    let source = format!("{}0{}", "[".repeat(140), "]".repeat(140));
    cases.check(
        "compile depth limit",
        compile(&source).err().as_ref().map(|d| d.code.as_ref()),
        Some("COMPILE_LIMIT"),
    );
    let host = empty_env()
        .with_evaluation_limits(feelite::EvaluationLimits {
            memory_bytes: 32 << 10,
            ..Default::default()
        })
        .with_host_functions(vec![
            HostFunction::new("huge", &[], move |_, _| Ok(host_ok(direct.clone()))),
            HostFunction::new("noisy", &[], |_, _| {
                Ok(HostCallReport::Success {
                    value: Value::Null,
                    warnings: vec![issue("W"); 60],
                })
            }),
        ])
        .unwrap();
    cases.check(
        "large host return",
        result_kind(host.compile("huge()").unwrap().evaluate_value()),
        "ok",
    );
    let program = host.compile("for a in 1..2000 return noisy()").unwrap();
    cases.check(
        "too many warnings",
        observed(program.evaluate()),
        "runtime RESOURCE_LIMIT",
    );
    cases.check(
        "too many warnings in value-only call",
        value_result(program.evaluate_value()),
        "runtime RESOURCE_LIMIT",
    );
    cases.finish();
}

#[test]
fn a_surrogate_cut_off_by_the_end_of_input_is_malformed_only_when_it_could_continue() {
    let mut cases = Cases::default();
    for (escape, expected) in [
        (r"\uD800", "Malformed"),
        (r"\uDBFF", "Malformed"),
        (r"\uD800\u", "Malformed"),
        (r"\uDC0", "Malformed"),
        (r"\uDC00", "InvalidValue"),
        (r"\uDFFF", "InvalidValue"),
    ] {
        for prefix in ["\"", "[\"", "{\"", "{\"a\":\""] {
            let input = format!("{prefix}{escape}");
            cases.check(
                &input,
                json_result(Value::from_json(input.as_bytes())),
                expected,
            );
        }
        for prefix in [
            r#"[""#,
            r#"["feelite/v1",[""#,
            r#"["feelite/v1",["string",""#,
            r#"["feelite/v1",["number",""#,
            r#"["feelite/v1",["context",[[""#,
        ] {
            let input = format!("{prefix}{escape}");
            cases.check(
                &input,
                json_result(Value::from_tagged_json(input.as_bytes())),
                expected,
            );
        }
    }
    cases.finish();
}

#[test]
fn json_values_reject_excessive_depth_without_publishing_partial_values() {
    let mut cases = Cases::default();
    for (open, close) in [("[", "]"), (r#"{"x":"#, "}")] {
        let input = format!("{}null{}", open.repeat(600), close.repeat(600));
        cases.check(
            ("standard", open),
            result_kind(Value::from_json(input.as_bytes())),
            "ResourceLimit",
        );
    }
    for (open, close) in [(r#"["list",["#, "]]"), (r#"["context",[["x","#, "]]]")] {
        let node = format!(r#"{}["null"]{}"#, open.repeat(600), close.repeat(600));
        cases.check(
            ("tagged", open),
            result_kind(Value::from_tagged_json(envelope(&node).as_bytes())),
            "ResourceLimit",
        );
    }
    for depth in [1, 4, 32, 256] {
        let input = format!("{}null{}", "[".repeat(depth), "]".repeat(depth));
        let tag = envelope(&format!(
            r#"{}["null"]{}"#,
            r#"["list",["#.repeat(depth),
            "]]".repeat(depth)
        ));
        let ordinary = Value::from_json(input.as_bytes()).unwrap();
        let marked = Value::from_tagged_json(tag.as_bytes()).unwrap();
        cases.check(
            ("standard to tagged", depth),
            render(ordinary.to_tagged_json(usize::MAX).unwrap()),
            tag,
        );
        cases.check(("tagged to standard", depth), json(&marked), input);
    }
    cases.finish();
}

#[test]
fn program_without_environment_rejects_inputs_with_an_environment_identity() {
    let mut cases = Cases::default();
    let input = empty_env().prepare_input([]).unwrap();
    let program = compile("1").unwrap();
    cases.check("default", observed(program.evaluate()), "value 1");
    cases.check(
        "prepared",
        observed(program.evaluate_prepared(&input)),
        "runtime EnvironmentMismatch",
    );
    cases.check(
        "prepared value",
        value_result(program.evaluate_prepared_value(&input)),
        "runtime EnvironmentMismatch",
    );
    cases.check(
        "explicit context",
        observed(program.evaluate_with_context(Some(&input), &EvaluationContext::new())),
        "runtime EnvironmentMismatch",
    );
    cases.finish();
}
