// SPDX-License-Identifier: Apache-2.0
#[path = "../../../../tests/internal/expression_tree.rs"]
mod expression_tree;

use super::{CompileTokens, GUARD, Token, TokenKind};
use crate::{
    Environment, Expression, Span, compile_options::MAX_SOURCE_BYTES,
    syntax::parser::prefix::parse_prefix,
};
use expression_tree::tree;

fn truncate(tokens: &mut CompileTokens<'_>, index: usize) {
    let first_removed = tokens.tokens[index].span;
    tokens.tokens.truncate(index);
    tokens.tokens.push(Token {
        kind: TokenKind::Eof,
        span: crate::Span {
            end: first_removed.start,
            ..first_removed
        },
    });
}

#[test]
fn prefix_is_unchanged_by_truncation_beyond_the_guard() {
    let environment = Environment::new(["x", "day"]).unwrap();
    for (piece, following, excluded_name) in [
        ("x", "if true then 2 else 3", None),
        ("1 + 2 * 3", "false", None),
        ("-2", "\"text\"", None),
        ("upper case(\"a\")", "{n: 2}", None),
        (
            "number(decimal separator: \".\", from: \"2\", grouping separator: \",\")",
            "x",
            None,
        ),
        ("sum(x + 2)", "null", None),
        ("1 instance of number", "true", None),
        ("if true then 1 else x", "4", None),
        ("for i in 1..2 return i", "\"text\"", None),
        ("some i in [1] satisfies i > 0", "{n: 2}", None),
        ("([1, 2][item > 1])[1]", "x", None),
        ("({f: function(a) a, n: f(2)}).n", "5", None),
        ("day", "of nonsense", None),
        ("1 + day of week()", "true", Some("day of week")),
        (
            "1 + years and months duration()",
            "42",
            Some("years and months duration"),
        ),
    ] {
        let source = format!("0 {piece}\n{following} 4 5 6 7 8 9 10 11 12 13");
        let tokens = CompileTokens::scan(&source).unwrap();
        let source_end = tokens.marker_index();
        let (_, full, stop) = parse_prefix(&source, tokens, 1, &environment);
        if let Some(name) = excluded_name {
            let error = full.as_ref().err().unwrap();
            assert_eq!(error.code, "SUBSET_UNSUPPORTED");
            let start = source.find(name).unwrap();
            assert_eq!(
                (error.span.start, error.span.end),
                (start, start + name.len())
            );
        } else {
            assert_eq!(
                full.as_ref().unwrap().root.span.end,
                2 + piece.len(),
                "{piece}"
            );
        }
        let expected = full.map(|expr| tree(Expression::new(&expr, &[]), 0));
        assert!(stop + GUARD < source_end);
        for index in stop + GUARD + 1..=source_end {
            let mut tokens = CompileTokens::scan(&source).unwrap();
            truncate(&mut tokens, index);
            let (_, truncated, actual_stop) = parse_prefix(&source, tokens, 1, &environment);
            assert_eq!(actual_stop, stop, "{piece}, {index}");
            assert_eq!(
                truncated.map(|expr| tree(Expression::new(&expr, &[]), 0)),
                expected,
                "{piece}, {index}"
            );
        }
    }
}

fn failure_at_both_buffer_phases(environment: &Environment, tail: &str) -> crate::Diagnostic {
    let first_source = format!("{}{tail}", " ".repeat(40_000));
    let next_source = format!("1{}{tail}", " ".repeat(39_999));
    let first = environment
        .expression_parser(&first_source)
        .expression()
        .err()
        .unwrap();
    let (_, reader) = environment
        .expression_parser(&next_source)
        .expression()
        .unwrap();
    assert_eq!(first, reader.expression().err().unwrap());
    first
}

#[test]
fn prefix_failure_keeps_the_parser_diagnostic_when_only_name_parts_remain() {
    let environment = Environment::new([] as [&str; 0]).unwrap();
    let tail = format!("unknown {}", "p ".repeat(50_000));
    let error = failure_at_both_buffer_phases(&environment, &tail);
    assert_eq!(error.code, "SUBSET_UNSUPPORTED");
    assert_eq!(
        error.message.as_ref(),
        "bare names require a visible definition"
    );
    assert_eq!((error.span.start, error.span.end), (40_000, 40_007));
}

#[test]
fn name_look_ahead_within_the_limit_is_the_same_at_both_buffer_phases() {
    let environment = Environment::new([] as [&str; 0]).unwrap();
    let words = "p ".repeat(20_000);
    for tail in [
        format!("unknown {words}(1)"),
        format!("sum(1, unknown {words}: 2)"),
    ] {
        let source = format!("{}{tail}", " ".repeat(40_000));
        let tokens = CompileTokens::scan(&source).unwrap();
        let (_, full, _) = parse_prefix(&source, tokens, 0, &environment);
        assert_eq!(
            failure_at_both_buffer_phases(&environment, &tail),
            full.err().unwrap()
        );
    }
}

#[test]
fn oversized_invalid_prefix_has_the_same_diagnostic_at_both_buffer_phases() {
    let environment = Environment::new([] as [&str; 0]).unwrap();
    let words = "p ".repeat(50_000);
    for tail in [
        format!("unknown {words}(1)"),
        format!("sum(1, unknown {words}: 2)"),
        format!("1 + /*{words}*/ then {}", "1 ".repeat(20)),
    ] {
        failure_at_both_buffer_phases(&environment, &tail);
    }
}

#[test]
fn reads_the_same_trees_and_spans_after_skipping_a_prefix() {
    let environment = Environment::new([] as [&str; 0]).unwrap();
    let group = "  1 + 2\n  \"a\\n\"\n  upper case(\"é\")\n  false\n";
    let source = group.repeat(4 * MAX_SOURCE_BYTES / group.len());
    let dropped_groups = 211;
    let dropped_bytes = group.len() * dropped_groups;
    let dropped_lines = group.lines().count() * dropped_groups;
    let mut full = environment.expression_parser(&source);
    for _ in 0..dropped_lines {
        let (_, next) = full.expression().unwrap();
        full = next;
    }
    let mut suffix = environment.expression_parser(&source[dropped_bytes..]);
    while !suffix.at_end() {
        let (a, next_full) = full.expression().unwrap();
        let (b, next_suffix) = suffix.expression().unwrap();
        let span = b.expression().span();
        assert_eq!(
            a.expression().span(),
            Span {
                start: span.start + dropped_bytes,
                end: span.end + dropped_bytes,
                line: span.line + dropped_lines,
                column: span.column,
            }
        );
        assert_eq!(tree(a.expression(), dropped_bytes), tree(b.expression(), 0));
        full = next_full;
        suffix = next_suffix;
    }
    assert!(full.at_end());
}
