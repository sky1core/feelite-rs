// SPDX-License-Identifier: Apache-2.0
#[path = "support/plain_numeric_assert.rs"]
mod plain_numeric_assert;
use feelite::{
    Environment, EvaluationContext, EvaluationOptions, EvaluationOutcome, Value, compile,
};

// string returns a string argument unchanged.
#[test]
fn prepared_string_conversion_preserves_text() {
    let env = Environment::new(["x"]).unwrap();
    let p = env.compile("string(x)").unwrap();
    let context = EvaluationContext::new();
    for width in [128, 256] {
        let text = "é".repeat(width / 2);
        let input = env
            .prepare_input([("x", Value::String(text.clone().into()))])
            .unwrap();
        assert!(matches!(
            p.evaluate_with_options(Some(&input), &context, Default::default()),
            Ok(EvaluationOutcome::Value(Value::String(value))) if value.as_ref() == text
        ));
    }
}

#[test]
fn conversion_decimal_text_matches_public_format() {
    let context = EvaluationContext::new();
    let env = Environment::new(["x"]).unwrap();
    let format = env.compile("string(x)").unwrap();
    for (source, expected) in [
        ("0", "0".to_owned()),
        ("-0.000000001", "-0.000000001".to_owned()),
        ("123.00", "123".to_owned()),
        ("0.0000001", "0.0000001".to_owned()),
        (
            "-12345678901234567890123456789012345678",
            "-12345678901234567890123456789012345678".to_owned(),
        ),
        ("decimal(2.00**100,8)", (1u128 << 100).to_string()),
        ("2.00**100", (1u128 << 100).to_string()),
        ("(2.00**100)+1", ((1u128 << 100) + 1).to_string()),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(78).unwrap(),
            expected
        );
        let input = env.prepare_input([("x", value)]).unwrap();
        assert!(
            matches!(
                format.evaluate_with_options(Some(&input), &context, EvaluationOptions::default()),
                Ok(EvaluationOutcome::Value(Value::String(value))) if value.as_ref() == expected
            ),
            "{source}"
        );
    }
}

#[test]
fn number_normalization_preserves_signature_and_value() {
    let expr = r#"number("1.234,50", ".", ",")"#;
    let value = compile(expr).unwrap().evaluate_value().unwrap();
    let Value::Number(value) = value else {
        panic!("not numeric");
    };
    assert_eq!(value.to_decimal_text(32).unwrap(), "1234.5");
}

// Numeric output preserves the value in canonical decimal notation.
#[test]
fn conversion_renders_canonical_decimal_string() {
    let env = Environment::new(["x"]).unwrap();
    let p = env.compile("string(x)").unwrap();
    let context = EvaluationContext::new();
    for (literal, visible) in [
        ("99".to_owned(), "99".to_owned()),
        ("100".to_owned(), "100".to_owned()),
        (format!("0.5{}", "0".repeat(111)), "0.5".to_owned()),
        (format!("0.5{}", "0".repeat(74)), "0.5".to_owned()),
    ] {
        let value = plain_numeric_assert::number_from_arithmetic(&literal);
        let input = env.prepare_input([("x", value)]).unwrap();
        assert!(
            matches!(p.evaluate_with_options(Some(&input), &context, Default::default()),
            Ok(EvaluationOutcome::Value(Value::String(s))) if s.as_ref() == visible)
        );
    }
}

// Numeric text length is checked before separator syntax. The numeric
// value domain is checked before rendering.
#[test]
fn checked_conversion_domains_preserve_diagnostics() {
    let env = Environment::new(["xs"]).unwrap();
    let xs = Value::new_list(vec![Value::from(1); 16_384]).unwrap();
    let prepared = env.prepare_input([("xs", xs)]).unwrap();
    let big = "9".repeat(38);
    for (expression, expected) in [
        (format!("string([{big}+{big},xs])"), "NUMBER_OVERFLOW"),
        (
            format!(r#"number("1.{}","!","!")"#, "0".repeat(40)),
            "INVALID_VALUE",
        ),
        (r#"number("1","!","!")"#.into(), "INVALID_ARGUMENT"),
    ] {
        let program = env.compile(&expression).unwrap();
        let result = program.evaluate_prepared(&prepared).unwrap();
        assert!(matches!(result, EvaluationOutcome::NullWithError(e) if e.code == expected));
    }
}

fn evaluate(source: &str) -> EvaluationOutcome {
    compile(source)
        .unwrap_or_else(|d| panic!("{source}: {d:?}"))
        .evaluate()
        .unwrap_or_else(|e| panic!("{source}: {e:?}"))
}

fn text_output(source: &str) -> std::sync::Arc<str> {
    match evaluate(source) {
        EvaluationOutcome::Value(Value::String(text)) => text,
        unexpected => panic!("{source}: expected string, got {unexpected:?}"),
    }
}

#[test]
fn string_of_collections_keeps_exact_visible_bytes() {
    for (source, expected) in [
        (
            r#"string({n:1.00,x:[true,null,"🐎"]})"#,
            "{ n : 1, x : [ true, null, 🐎 ] }",
        ),
        (
            r#"string([1,1.00,"z",[false],{z:true,a:null}])"#,
            "[ 1, 1, z, [ false ], { z : true, a : null } ]",
        ),
        (
            r#"string({z:3,a:["\u0041","x"],b:null})"#,
            "{ z : 3, a : [ A, x ], b : null }",
        ),
    ] {
        assert_eq!(text_output(source).as_ref(), expected, "{source}");
    }
    let nested = r#"{f:function(x) string length(x),r:f("a🐎")}.r"#;
    let EvaluationOutcome::Value(Value::Number(n)) = evaluate(nested) else {
        panic!("expected code-point count inside source function");
    };
    assert_eq!(n.to_decimal_text(8).unwrap(), "2");
}
