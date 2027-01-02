// SPDX-License-Identifier: Apache-2.0
#[path = "internal/expression_tree.rs"]
mod expression_tree;

use expression_tree::tree;
use feelite::{
    CompileOptions, Diagnostic, Environment, ExpressionParser, HostCallReport, HostFunction,
    RuntimeFailure, Span, Value,
};

fn environment() -> Environment {
    Environment::new(["x"])
        .unwrap()
        .with_host_functions(vec![HostFunction::new(
            "pick",
            &["chosen", "other"],
            |_, args| {
                Ok(HostCallReport::Success {
                    value: args[0].clone(),
                    warnings: Vec::new(),
                })
            },
        )])
        .unwrap()
}

fn span(start: usize, end: usize, line: usize, column: usize) -> Span {
    Span {
        start,
        end,
        line,
        column,
    }
}

fn error(parser: ExpressionParser<'_>) -> Diagnostic {
    parser
        .expression()
        .err()
        .expect("expected expression error")
}

#[test]
fn reads_and_compiles_varied_expressions_in_order() {
    let env = environment();
    let input = env.prepare_input([("x", Value::from(4_i64))]).unwrap();
    let pieces = [
        ("[1, 2][item > 1]", "[2]"),
        (r#""한\n""#, r#""한\n""#),
        ("x + 2 * 3", "10"),
        (r#"upper case("abc")"#, r#""ABC""#),
        ("pick(\n  other: 2,\n  chosen: x + 3\n)", "7"),
        ("if false then 9 else 6", "6"),
        ("for i in [1, 2] return i + 1", "[2,3]"),
        ("some i in [1, 2] satisfies i > 1", "true"),
        ("true", "true"),
        ("null", "null"),
        ("{n: 8, quantity: 2}", r#"{"n":8,"quantity":2}"#),
        ("{n: {v: 8}}.n.v", "8"),
        ("if true then 5 else 6", "5"),
        ("{f: function(a) a + 1, n: f(4)}.n", "5"),
    ];
    let source = pieces.map(|(text, _)| text).join("\n");
    let mut reader = env.expression_parser(&source);
    let mut start = 0;
    let mut shared_source = None;
    for (piece, expected) in pieces {
        assert!(!reader.at_end());
        let (parsed, next) = reader.expression().unwrap();
        let standalone = env
            .parse(piece.as_bytes(), CompileOptions::default())
            .unwrap();
        assert_eq!(
            tree(parsed.expression(), start),
            tree(standalone.expression(), 0)
        );
        let program = parsed.compile();
        assert_eq!(program.source(), source);
        assert_eq!(program.source_ref().source_id(), "");
        let source_ref = shared_source.get_or_insert_with(|| program.source_ref());
        assert_eq!(*source_ref, program.source_ref());
        let actual = program
            .evaluate_prepared_value(&input)
            .unwrap()
            .to_json(100)
            .unwrap();
        let direct = standalone
            .compile()
            .evaluate_prepared_value(&input)
            .unwrap()
            .to_json(100)
            .unwrap();
        assert_eq!(actual, direct);
        assert_eq!(
            Value::from_json(&actual).unwrap().to_json(100).unwrap(),
            Value::from_json(expected.as_bytes())
                .unwrap()
                .to_json(100)
                .unwrap()
        );
        let foreign = environment()
            .prepare_input([("x", Value::from(4_i64))])
            .unwrap();
        assert!(matches!(
            program.evaluate_prepared(&foreign),
            Err(RuntimeFailure::EnvironmentMismatch)
        ));
        assert!(
            env.expression_parser(piece)
                .expression()
                .unwrap()
                .1
                .at_end()
        );
        start += piece.len() + 1;
        reader = next;
    }
    assert!(reader.at_end());
}

#[test]
fn reports_absolute_byte_line_and_column_positions() {
    let env = environment();
    let source = "\"한\"\r\n  42\n  then";
    let (_, reader) = env.expression_parser(source).expression().unwrap();
    let (parsed, reader) = reader.expression().unwrap();
    assert_eq!(parsed.expression().span(), span(9, 11, 2, 3));
    let diagnostic = error(reader);
    assert_eq!(diagnostic.code, "SYNTAX_ERROR");
    assert_eq!(diagnostic.span, span(14, 18, 3, 3));
}

#[test]
fn line_breaks_allow_expression_continuations() {
    let env = environment();
    for (source, expected) in [
        ("1\n-2", b"-1".as_slice()),
        ("[8, 9]\n[1]", b"8"),
        ("{n: 1}\n.n", b"1"),
    ] {
        let (parsed, reader) = env.expression_parser(source).expression().unwrap();
        assert!(reader.at_end());
        assert_eq!(
            parsed
                .compile()
                .evaluate_value()
                .unwrap()
                .to_json(10)
                .unwrap(),
            expected
        );
    }
    for source in [
        "1\n(2)",
        "1\n.",
        "1\n... foo",
        "1\nbetween 0 and 2",
        "[{n: 1}.n 42]",
        "[1 instance of number true]",
    ] {
        let direct = env
            .parse(source.as_bytes(), CompileOptions::default())
            .err()
            .unwrap();
        assert_eq!(error(env.expression_parser(source)), direct);
    }
}

#[test]
fn member_and_instance_expressions_stop_before_the_next_expression() {
    let env = environment();
    for (source, first, second) in [
        ("{n: 1}.n\n42", "1", "42"),
        ("{n: 1}.n\nsum([1,2])", "1", "3"),
        ("{n: 1}.n\nnull", "1", "null"),
        ("1 instance of number\ntrue", "true", "true"),
    ] {
        let mut reader = env.expression_parser(source);
        for expected in [first, second] {
            let (parsed, next) = reader.expression().unwrap();
            assert_eq!(
                parsed
                    .compile()
                    .evaluate_value()
                    .unwrap()
                    .to_json(10)
                    .unwrap(),
                expected.as_bytes(),
                "{source}"
            );
            reader = next;
        }
        assert!(reader.at_end(), "{source}");
    }
}

#[test]
fn reports_the_same_failed_filter_at_different_buffer_phases() {
    let env = environment();
    let tail = format!("null[[1][item]]\n{}", "0\n".repeat(50_000));
    let a = format!("{}{tail}", " ".repeat(40_000));
    let b = format!("1{}{tail}", " ".repeat(39_999));
    let first = error(env.expression_parser(&a));
    let (_, reader) = env.expression_parser(&b).expression().unwrap();
    assert_eq!(first.code, "SUBSET_UNSUPPORTED");
    assert_eq!(first.span, span(40_009, 40_013, 1, 40_010));
    assert_eq!(first, error(reader));
}

#[test]
fn failed_filter_keeps_its_diagnostic_before_a_long_suffix() {
    let env = environment();
    let expected = env
        .parse(b"null[[1][item]]", CompileOptions::default())
        .err()
        .unwrap();
    assert_eq!(expected.code, "SUBSET_UNSUPPORTED");
    assert_eq!(expected.span, span(9, 13, 1, 10));

    let a = format!("null[[1][item]]{}", " ".repeat(100_000));
    let b = format!("null[[1][item]]\n{}sum(1)", "0\n".repeat(100_000));
    assert_eq!(
        [
            error(env.expression_parser(&a)),
            error(env.expression_parser(&b))
        ],
        [expected.clone(), expected]
    );
}

#[test]
fn reads_across_refills_with_decoded_text_and_mixed_expression_sizes() {
    let env = environment();
    let long = format!(r#"string length("{}")"#, "k".repeat(29 * 1024));
    let group = [
        ("1", "1"),
        (r#""a\n""#, r#""a\n""#),
        (&long, "29696"),
        ("6 + 1", "7"),
    ];
    let indent = "  ";
    let mut source = String::new();
    for _ in 0..24 {
        for (piece, _) in group {
            source.push_str(indent);
            source.push_str(piece);
            source.push('\n');
        }
    }
    let mut reader = env.expression_parser(&source);
    let mut offset = 0;
    for (line, (piece, value)) in group.into_iter().cycle().take(24 * group.len()).enumerate() {
        let (parsed, next) = reader.expression().unwrap();
        let start = offset + indent.len();
        let end = start + piece.len();
        assert_eq!(
            parsed.expression().span(),
            span(start, end, line + 1, indent.chars().count() + 1)
        );
        assert_eq!(
            parsed
                .compile()
                .evaluate_value()
                .unwrap()
                .to_json(20)
                .unwrap(),
            value.as_bytes()
        );
        offset = end + '\n'.len_utf8();
        reader = next;
    }
    assert!(reader.at_end());
}

#[test]
fn limits_one_expression_without_splitting_it() {
    let env = environment();
    let large = format!("1\n\"{}\"\n2 3 4 5 6 7 8 9 10 11", "a".repeat(200 * 1024));
    let (first, reader) = env.expression_parser(&large).expression().unwrap();
    assert_eq!(first.expression().span(), span(0, 1, 1, 1));
    let diagnostic = error(reader);
    assert_eq!(diagnostic.code, "COMPILE_LIMIT");
    assert_eq!(
        diagnostic.message.as_ref(),
        "expression text exceeds the byte limit"
    );
    assert_eq!(
        (
            diagnostic.span.start,
            diagnostic.span.line,
            diagnostic.span.column
        ),
        (2, 2, 1)
    );

    let medium = format!(r#"string length("{}")"#, "a".repeat(30 * 1024));
    let (parsed, reader) = env.expression_parser(&medium).expression().unwrap();
    assert_eq!(
        parsed
            .compile()
            .evaluate_value()
            .unwrap()
            .to_json(10)
            .unwrap(),
        b"30720"
    );
    assert!(reader.at_end());
}

#[test]
fn excludes_long_comments_between_expressions() {
    let env = environment();
    let source = format!("1 /*{}*/ 2", "a".repeat(200 * 1024));
    let (first, reader) = env.expression_parser(&source).expression().unwrap();
    let (second, reader) = reader.expression().unwrap();
    assert_eq!(
        first
            .compile()
            .evaluate_value()
            .unwrap()
            .to_json(10)
            .unwrap(),
        b"1"
    );
    assert_eq!(
        second
            .compile()
            .evaluate_value()
            .unwrap()
            .to_json(10)
            .unwrap(),
        b"2"
    );
    assert!(reader.at_end());
}

#[test]
fn counts_long_comments_inside_the_expression_extent() {
    let env = environment();
    let source = format!("2 /*{}*/ - 1", "a".repeat(200 * 1024));
    let diagnostic = error(env.expression_parser(&source));
    assert_eq!(diagnostic.code, "COMPILE_LIMIT");
    assert_eq!(diagnostic.span, span(0, 1, 1, 1));
}

#[test]
fn lexer_rejection_ends_a_complete_expression_and_blocks_an_incomplete_one() {
    let env = environment();
    let (parsed, reader) = env.expression_parser("1\n  §").expression().unwrap();
    assert_eq!(parsed.expression().span(), span(0, 1, 1, 1));
    assert!(!reader.at_end());
    let outside = "this character cannot occur outside a string or comment";
    for (diagnostic, expected, message) in [
        (error(reader), span(4, 6, 2, 3), outside),
        (
            error(env.expression_parser("1 +\n  §")),
            span(6, 8, 2, 3),
            outside,
        ),
        (
            error(env.expression_parser("1 + \"x\\uD800\"")),
            span(4, 12, 1, 5),
            "invalid code point escape",
        ),
    ] {
        assert_eq!(diagnostic.code, "SUBSET_UNSUPPORTED");
        assert_eq!(diagnostic.span, expected);
        assert_eq!(diagnostic.message.as_ref(), message);
    }
    let diagnostic = error(env.expression_parser("(1 true) §"));
    assert_eq!(diagnostic.span, span(3, 7, 1, 4));
    assert_eq!(
        diagnostic.message.as_ref(),
        "the parser cannot accept token true"
    );
}

#[test]
fn detects_end_after_empty_text_or_trivia() {
    let env = environment();
    for (source, end) in [
        ("", span(0, 0, 1, 1)),
        (" \n\t ", span(4, 4, 2, 3)),
        (" /* x */\n// tail", span(16, 16, 2, 8)),
    ] {
        let reader = env.expression_parser(source);
        assert!(reader.at_end());
        let diagnostic = error(reader);
        assert_eq!(diagnostic.code, "SYNTAX_ERROR");
        assert_eq!(
            diagnostic.message.as_ref(),
            "the parser cannot accept token "
        );
        assert_eq!(diagnostic.span, end);
    }
}

#[test]
fn stops_at_outer_keywords_while_whole_source_parse_keeps_its_diagnostic() {
    let env = environment();
    let (first, reader) = env.expression_parser("1 then").expression().unwrap();
    assert_eq!(first.expression().span(), span(0, 1, 1, 1));
    assert_eq!(error(reader).code, "SYNTAX_ERROR");

    let source = "1 if x then 2 else 3";
    let diagnostic = env
        .parse(source.as_bytes(), CompileOptions::default())
        .err()
        .unwrap();
    assert_eq!(diagnostic.code, "SYNTAX_ERROR");
    assert_eq!(diagnostic.span, span(2, 4, 1, 3));
    assert_eq!(
        diagnostic.message.as_ref(),
        "the parser cannot accept token if"
    );
    assert_eq!(env.compile(source).err().unwrap(), diagnostic);
    assert_eq!(
        env.compile_with_options(source.as_bytes(), CompileOptions::default())
            .err()
            .unwrap(),
        diagnostic
    );
}
