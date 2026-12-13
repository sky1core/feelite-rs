// SPDX-License-Identifier: Apache-2.0
use feelite::{Entry, Environment, Value, ValueBuildError};

#[test]
fn context_keys_share_the_value_byte_limit() {
    let first = "a".repeat(40_000);
    let second = "b".repeat(40_000);
    let context = Value::new_context(vec![
        Entry {
            name: first.as_str().into(),
            value: Value::Null,
        },
        Entry {
            name: second.as_str().into(),
            value: Value::Boolean(true),
        },
    ])
    .unwrap();
    let plain = format!(r#"{{"{first}":null,"{second}":true}}"#);
    let tagged = format!(
        r#"["feelite/v1",["context",[["{first}",["null"]],["{second}",["boolean",true]]]]]"#
    );
    let environment = Environment::new(["x"]).unwrap();
    let program = environment.compile("context merge([x])").unwrap();
    for value in [
        context,
        Value::from_json(plain.as_bytes()).unwrap(),
        Value::from_tagged_json(tagged.as_bytes()).unwrap(),
    ] {
        let input = environment.prepare_input([("x", value)]).unwrap();
        let result = program.evaluate_prepared_value(&input).unwrap();
        assert_eq!(result.to_json().unwrap(), plain.as_bytes());
    }
}

#[test]
fn construction_refuses_overlong_strings_and_keys() {
    let text = "é".repeat(40_000);
    for result in [
        Value::new_string(text.as_bytes()),
        Value::new_list(vec![Value::String(text.into())]),
        Value::new_context(vec![Entry {
            name: "a".repeat(80_000).into(),
            value: Value::Null,
        }]),
    ] {
        assert!(matches!(result, Err(ValueBuildError::ResourceLimit)));
    }
}

#[test]
fn new_string_rejects_invalid_utf8() {
    assert_eq!(
        Value::new_string(&[0xff]).unwrap_err(),
        ValueBuildError::InvalidValue
    );
    assert_eq!(
        Value::new_string("가\0😀".as_bytes()).unwrap().as_str(),
        Some("가\0😀")
    );
}
