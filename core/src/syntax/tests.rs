// SPDX-License-Identifier: Apache-2.0
use super::token::*;
use crate::{CompileOptions, Environment, Value};

fn empty() -> Environment {
    Environment::new(std::iter::empty::<&str>()).unwrap()
}

#[test]
fn lexer_reaches_eof_and_reports_lexical_errors() {
    let exact = CompileTokens::scan("1 + 2").unwrap();
    assert!(matches!(
        exact.read(3),
        Token {
            kind: TokenKind::Eof,
            ..
        }
    ));
    let malformed = CompileTokens::scan("/* incomplete");
    assert!(matches!(malformed, Err(d) if d.code == "SYNTAX_ERROR"));
}

#[test]
fn compiled_string_literals_decode_unicode_and_preserve_unknown_escapes() {
    let source = r#"["\u0041\ud83d\ude00\d", "한\t\U000042"]"#;
    let value = crate::compile(source).unwrap().evaluate_value().unwrap();
    let values = value.as_list().unwrap();
    assert_eq!(values.len(), 2);
    assert_eq!(values[0].as_str(), Some(r#"A😀\d"#));
    assert_eq!(values[1].as_str(), Some("한\tB"));
}

#[test]
fn literal_leaves_have_unit_height() {
    for source in ["true", "false", "null", "1", r#""\u0041""#] {
        let program =
            crate::compile(source).unwrap_or_else(|diagnostic| panic!("{source}: {diagnostic:?}"));
        let tokens = CompileTokens::scan(source).unwrap();
        let root = super::parse_declared(source, tokens, &[], &[], &[]).unwrap();
        assert_eq!(root.height, 1, "{source}");
        assert!(program.evaluate_value().is_ok(), "{source}");
    }
}

#[test]
fn each_builtin_family_returns_its_value_and_names_itself_in_a_diagnostic() {
    // Evaluate one independently stated result per dispatch family.
    for (source, expected) in [
        ("insert before([1,3],2,2)", b"[1,2,3]" as &[u8]),
        (r#"substring before("ab","b")"#, br#""a""#),
        (r#"matches("ab","^ab$")"#, b"true"),
        (r#"context put({x:1},"x",2).x"#, b"2"),
        ("before(1,2)", b"true"),
        ("odd(5)", b"true"),
        ("sqrt(9)", b"3"),
        ("mean([2,4])", b"3"),
    ] {
        let value = crate::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{source}");
    }

    // String length requires a nonnull string (DMN 1.6 Table 75).
    let crate::ValueEvaluationError::Diagnostic(error) = crate::compile("string  length(null)")
        .unwrap()
        .evaluate_value()
        .unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(error.code, "INVALID_ARGUMENT");
    assert_eq!(error.operation.as_ref(), "string length");
}

#[test]
fn compiled_program_owns_its_source_after_the_input_is_dropped() {
    let environment = empty();
    let source = "{base:10,f:function(x)base+x,result:f(7)}.result";
    let temporary = source.to_owned();
    let program = environment
        .compile_with_options(
            temporary.as_bytes(),
            CompileOptions {
                source_id: b"rules/main",
            },
        )
        .unwrap();
    drop(temporary);
    assert_eq!(program.source_ref().source_id(), "rules/main");
    assert_eq!(program.source(), source);
    assert_eq!(
        program
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"17"
    );
}

#[test]
fn each_compilation_has_a_distinct_source_record() {
    let environment = empty();
    let first = environment.compile("1+2").unwrap();
    let second = environment.compile("1+2").unwrap();
    assert_ne!(first.source_ref(), second.source_ref());
}

#[test]
fn compiled_local_list_can_feed_a_builtin() {
    let program = empty()
        .compile("{items:[1,2,3],result:sum(items)}.result")
        .unwrap();
    assert_eq!(
        program
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"6"
    );
}

#[test]
fn lexical_failure_retains_the_source_label() {
    let error = empty()
        .compile_with_options(
            b"1 /* incomplete",
            CompileOptions {
                source_id: b"rules/broken",
            },
        )
        .err()
        .unwrap();
    assert_eq!(error.code, "SYNTAX_ERROR");
    assert_eq!(error.source_id(), "rules/broken");
}

#[test]
fn numeric_text_validation_reports_the_exact_literal_span() {
    let environment = empty();
    for (source, code, start, end) in [
        ("1".repeat(42), "INVALID_VALUE", 0, 42),
        (format!("1{}", "0".repeat(38)), "INVALID_VALUE", 0, 39),
        (format!("1.{}", "0".repeat(39)), "INVALID_VALUE", 0, 41),
        (format!("0.{}1", "0".repeat(38)), "INVALID_VALUE", 0, 41),
        (
            format!("if false then 1.{}1 else 1", "0".repeat(37)),
            "NUMBER_OVERFLOW",
            14,
            54,
        ),
    ] {
        let d = environment.compile(&source).err().unwrap();
        assert_eq!(
            (d.code.as_ref(), d.span.start, d.span.end),
            (code, start, end)
        );
    }
}

#[test]
fn source_functions_use_lexical_context_input_and_host_calls() {
    let environment = Environment::new(["input"])
        .unwrap()
        .with_host_functions(vec![crate::HostFunction::new(
            "bump",
            &["value"],
            |_, values| {
                let n = values[0]
                    .as_number()
                    .unwrap()
                    .to_decimal_text()
                    .unwrap()
                    .parse::<i64>()
                    .unwrap();
                Ok(crate::HostCallReport::Success {
                    value: Value::from(n + 1),
                    warnings: vec![],
                })
            },
        )])
        .unwrap();
    let program = environment
        .compile("{base:input,f:function(x) bump(x)+base,g:function(x)f(x)*2,result:g(3)}.result")
        .unwrap();
    let input = environment
        .prepare_input([("input", Value::from(5))])
        .unwrap();
    assert_eq!(
        program
            .evaluate_prepared_value(&input)
            .unwrap()
            .as_number()
            .unwrap()
            .to_decimal_text()
            .unwrap(),
        "18"
    );
}

#[test]
fn incomplete_expression_reports_a_parser_error() {
    let error = empty()
        .compile_with_options(
            b"1 +",
            CompileOptions {
                source_id: b"rule1",
            },
        )
        .err()
        .unwrap();
    assert_eq!(error.code, "SYNTAX_ERROR");
    assert_eq!(error.source_id(), "rule1");
}
