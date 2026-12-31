// SPDX-License-Identifier: Apache-2.0
use feelite::{
    CompileOptions, Diagnostic, Environment, EvaluationOutcome, HostCallReport, HostFunction,
    Program, Value, compile, compile_with_options,
};
use std::ops::Range;

const RANGE_VALUE: &str = "standalone range";
const COMPARISON_UNARY_TEST: &str = "comparison unary test";
const STRING_CONTEXT_KEY: &str = "quoted context key";
const COMMA_MEMBERSHIP: &str = "comma-separated membership";
const UNBOUND_NAME: &str = "unbound name";
const FUNCTION_NAME: &str = "function name outside a call";
const CONTEXT_ENTRY_NAME: &str = "invalid context key name";
const FORMAL_NAME: &str = "invalid formal parameter name";
const ITERATOR_NAME: &str = "invalid iterator name";
const SOURCE_TYPE: &str = "unsupported source type";

fn diagnostic(result: Result<Program, Diagnostic>) -> Diagnostic {
    result.err().expect("expected a compile diagnostic")
}

fn compile_rows(
    env: &Environment,
    source: &str,
    options: CompileOptions,
) -> Vec<Result<Program, Diagnostic>> {
    let raw = source.as_bytes();
    let mut rows = vec![
        compile_with_options(raw, options),
        env.compile_with_options(raw, options),
    ];
    if options == CompileOptions::default() {
        rows.extend([compile(source), env.compile(source)]);
    }
    rows
}

fn check(
    env: &Environment,
    src: &str,
    options: CompileOptions,
    code: &str,
    span: Range<usize>,
    rule: Option<&str>,
) {
    let diagnostics = compile_rows(env, src, options)
        .into_iter()
        .map(diagnostic)
        .collect::<Vec<_>>();
    let prefix = &src[..span.start];
    let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let column = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
    let first = &diagnostics[0];
    for d in &diagnostics {
        assert_eq!(
            (
                d.code.as_ref(),
                d.span.start,
                d.span.end,
                d.span.line,
                d.span.column
            ),
            (code, span.start, span.end, line, column),
            "{src:?}, {options:?}, {rule:?}: {d:?}"
        );
        assert_eq!(
            (&d.operation, &d.cause, d.source_id()),
            (&first.operation, &first.cause, first.source_id()),
            "{src:?}, {options:?}"
        );
    }
}

fn diagnostic_fields(d: &Diagnostic) -> (&str, &str, &str, feelite::Span, &str) {
    (&d.code, &d.operation, &d.cause, d.span, d.source_id())
}

fn with_tokens(tokens: &[&str], between: &str) -> (String, Vec<Range<usize>>) {
    let mut s = String::new();
    let mut bounds = Vec::new();
    for token in tokens {
        if !s.is_empty() {
            s.push_str(between);
        }
        let start = s.len();
        s.push_str(token);
        bounds.push(start..s.len());
    }
    (s, bounds)
}

// Standalone range values are unsupported.
#[test]
fn range_rejection_preserves_the_opening_span() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (tokens, opening) in [
        (&["]", "1", "..", "2", "]"][..], 0),
        (&["[", "1", "..", "2", "]"][..], 0),
        (&["(", "1", "..", "2", ")"][..], 0),
        (&["2", "in", "[", "1", "..", "3", "]"][..], 2),
    ] {
        for sep in [" ", "  ", "\n  ", " /* gap */ ", "\t /* gap */\n "] {
            let (src, bounds) = with_tokens(tokens, sep);
            check(
                &env,
                &src,
                CompileOptions::default(),
                "SUBSET_UNSUPPORTED",
                bounds[opening].clone(),
                Some(RANGE_VALUE),
            );
        }
    }
}

// The enclosing construct determines how range syntax and quoted keys are classified.
#[test]
fn incomplete_range_and_excluded_forms_report_grammar_errors() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (src, start, end, message) in [
        ("{ok:[1..]}", 4, 5, RANGE_VALUE),
        ("{ok:(1..)}", 4, 5, RANGE_VALUE),
        ("{ok:]1..(2 +)]}", 4, 5, RANGE_VALUE),
        ("for valid in ]1 + * 2..3] return 0", 13, 14, RANGE_VALUE),
        ("{ok:>}", 4, 5, COMPARISON_UNARY_TEST),
        (r#"{"key"}"#, 1, 6, STRING_CONTEXT_KEY),
        ("{ok:>1}", 4, 5, COMPARISON_UNARY_TEST),
        (r#"{"key":4}"#, 1, 6, STRING_CONTEXT_KEY),
    ] {
        check(
            &env,
            src,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            start..end,
            Some(message),
        );
    }
}

// Context keys must be identifiers. Compile limits are checked separately.
#[test]
fn string_context_key_is_rejected_at_the_key() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, span) in [(r#"{"a": > 1}"#, 1..4), (r#"{x: {"key": [1..2]}}"#, 5..10)] {
        check(
            &env,
            source,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            span,
            Some(STRING_CONTEXT_KEY),
        );
    }
}

// Context keys and formal parameters must be valid names. Compile diagnostics point to the
// invalid token.
#[test]
fn definitions_keep_grammar_diagnostics_after_a_successful_scan() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (src, span) in [
        ("{f:function(] 1)}", 12..13),
        ("{f:function(] /* */ }", 12..13),
        ("{f:function(] + 1)}", 12..13),
        ("{] a:4}", 1..2),
    ] {
        check(
            &env,
            src,
            CompileOptions::default(),
            "SYNTAX_ERROR",
            span,
            None,
        );
    }
    for sep in [" ", "  ", "\n ", " /* gap */ ", "\t /* gap */\n "] {
        for suffix in [
            &["1", ")", "}"][..],
            &["/**/", "}"][..],
            &["+", "1", ")", "}"][..],
        ] {
            let tokens = ["{", "f", ":", "function", "(", "]"];
            let all: Vec<_> = tokens.into_iter().chain(suffix.iter().copied()).collect();
            let (src, spans) = with_tokens(&all, sep);
            check(
                &env,
                &src,
                CompileOptions::default(),
                "SYNTAX_ERROR",
                spans[5].clone(),
                None,
            );
        }
    }
}

// Invalid definitions, unbound names and unsupported source types exercise distinct compile
// rules.
#[test]
fn names_and_types_report_the_rejected_token() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for suffix in ["", " 12foo next", " 12foo next 1", " 12foo next /**/"] {
        check(
            &env,
            &format!("no{suffix}"),
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            0..2,
            Some(UNBOUND_NAME),
        );
    }
    check(
        &env,
        "1 instance of 1abc",
        CompileOptions::default(),
        "SYNTAX_ERROR",
        14..18,
        None,
    );
}

fn nested_comparison_contexts(n: usize, operand: &str) -> String {
    format!("{}{operand}{}", "{a:>".repeat(n), "}".repeat(n))
}

// A leading comparison unary test is excluded before its operand is required.
#[test]
fn nested_comparison_unary_tests_report_the_first_outer_comparator() {
    let env = Environment::new([] as [&str; 0]).unwrap();

    // The outer unsupported comparator owns the diagnostic span.
    for n in 1..=70 {
        let source = nested_comparison_contexts(n, "2");
        let (code, span, message) = ("SUBSET_UNSUPPORTED", 3..4, Some(COMPARISON_UNARY_TEST));
        check(
            &env,
            &source,
            CompileOptions::default(),
            code,
            span,
            message,
        );
    }
    check(
        &env,
        "{ok: > y}",
        CompileOptions::default(),
        "SUBSET_UNSUPPORTED",
        5..6,
        Some(COMPARISON_UNARY_TEST),
    );
}

// Walking the accepted input prefix does not require a unary-test operand.
#[test]
fn comparison_unary_tests_ignore_malformed_operands() {
    let env = Environment::new([] as [&str; 0]).unwrap();

    for source in ["{a:>{a:>}}", "{a:>{a:>(2 + )}}"] {
        check(
            &env,
            source,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            3..4,
            Some(COMPARISON_UNARY_TEST),
        );
    }
}

// The enclosing construct determines whether a token continues a multiword name or acts as a
// delimiter.
#[test]
fn multiword_names_respect_the_parent_delimiter() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (src, span, message) in [
        ("1 in (string join,2)", 2..4, COMMA_MEMBERSHIP),
        ("1 in (upper case,2)", 2..4, COMMA_MEMBERSHIP),
        ("1 in (date and time,2)", 2..4, COMMA_MEMBERSHIP),
        ("[string join..2]", 0..1, RANGE_VALUE),
        ("[list contains..2]", 0..1, RANGE_VALUE),
        ("[date and time..2]", 0..1, RANGE_VALUE),
    ] {
        check(
            &env,
            src,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            span,
            Some(message),
        );
    }
}

// Accessing a member of a declared scalar reports TYPE_MISMATCH at the member.
#[test]
fn a_scalar_member_stops_before_its_suffix() {
    use feelite::{Declaration, Shape};
    let env = Environment::from_declarations([Declaration::new("x", Shape::number())]).unwrap();
    for (src, span) in [
        ("x.typo 1", 2..6),
        ("x.typo /**/", 2..6),
        ("x.typo \"abc\"", 2..6),
        ("{f:function() x.typo 1}", 16..20),
        ("x.typo \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"", 2..6),
    ] {
        let options = CompileOptions {
            source_id: b"grammar/admitted",
        };
        for options in [CompileOptions::default(), options] {
            let direct = diagnostic(env.compile_with_options(src.as_bytes(), options));
            assert_eq!(
                (direct.code.as_ref(), direct.span.start..direct.span.end),
                ("TYPE_MISMATCH", span.clone()),
                "{src}: {direct}"
            );
            if options == CompileOptions::default() {
                assert_eq!(
                    diagnostic_fields(&diagnostic(env.compile(src))),
                    diagnostic_fields(&direct)
                );
            }
        }
    }
}

// A declared scalar reports the error at the member. An undeclared receiver reports it at the
// receiver.
#[test]
fn scalar_member_controls_keep_existing_locations() {
    use feelite::{Declaration, Shape};
    let env = Environment::from_declarations([Declaration::new("x", Shape::number())]).unwrap();
    for (src, span) in [
        ("x.typo", (2, 6, 1, 3)),
        ("x . /*gap*/\n typo", (13, 17, 2, 2)),
        ("x.typo + > 1", (2, 6, 1, 3)),
        ("x.typo foo", (2, 6, 1, 3)),
        ("[x.typo..2]", (3, 7, 1, 4)),
    ] {
        let direct = diagnostic(env.compile(src));
        assert_eq!(direct.code, "TYPE_MISMATCH");
        assert_eq!(
            (
                direct.span.start,
                direct.span.end,
                direct.span.line,
                direct.span.column
            ),
            span
        );
    }
    for error in [
        diagnostic(compile("x.typo 1")),
        diagnostic(compile_with_options(b"x.typo 1", CompileOptions::default())),
    ] {
        assert_eq!(error.code, "SUBSET_UNSUPPORTED");
        assert_eq!(error.span.start..error.span.end, 0..1);
    }
}

#[test]
fn definitions_reject_the_apostrophe_at_its_own_position() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (src, span, message) in [
        ("{a ’ b:1}", 3..6, CONTEXT_ENTRY_NAME),
        ("{a ’b:1}", 3..6, CONTEXT_ENTRY_NAME),
        ("{a ’:1}", 3..6, CONTEXT_ENTRY_NAME),
        ("{f:function(a ’ b) 1}", 14..17, FORMAL_NAME),
        ("for a ’ b in [1] return 1", 6..9, ITERATOR_NAME),
        ("some a ’ b in [1] satisfies true", 7..10, ITERATOR_NAME),
        ("every a ’ b in [1] satisfies true", 8..11, ITERATOR_NAME),
    ] {
        check(
            &env,
            src,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            span,
            Some(message),
        );
    }
}

// Invalid names and excluded grammar forms are separate from invalid decimal spelling.
#[test]
fn excluded_name_stops_preserve_full_names_and_ignore_later_suffixes() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (src, span, message) in [
        ("1 in (sum,2)", 2..4, COMMA_MEMBERSHIP),
        ("[now..2]", 0..1, RANGE_VALUE),
        ("string join", 0..11, FUNCTION_NAME),
        ("[1, string join]", 4..15, FUNCTION_NAME),
        ("if string join then 1 else 2", 3..14, FUNCTION_NAME),
        ("sum(string join:1)", 4..15, "named arguments"),
        ("1 in (date and time,1)", 2..4, COMMA_MEMBERSHIP),
        ("[list contains..1]", 0..1, RANGE_VALUE),
        (
            "[string join..\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"]",
            0..1,
            RANGE_VALUE,
        ),
        ("{a’b:1}", 2..5, CONTEXT_ENTRY_NAME),
        ("{a’ b:1}", 2..5, CONTEXT_ENTRY_NAME),
        ("{a - b:1}", 1..6, CONTEXT_ENTRY_NAME),
        ("{a -:1}", 1..4, CONTEXT_ENTRY_NAME),
        ("{f:function(a - b) 1}", 12..17, FORMAL_NAME),
        (
            "{a ’ b:\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"}",
            3..6,
            CONTEXT_ENTRY_NAME,
        ),
    ] {
        check(
            &env,
            src,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            span,
            Some(message),
        );
    }
    for (src, span) in [("1 + 1e2", 4..7), ("1E-2", 0..4)] {
        check(
            &env,
            src,
            CompileOptions::default(),
            "SYNTAX_ERROR",
            span,
            None,
        );
    }
}

// The default-option grammar tests above and below still cover each spelling.
#[test]
fn invalid_forms_preserve_diagnostics_with_labelled_compile_options() {
    use feelite::{Declaration, Shape};
    let typed = Environment::from_declarations([Declaration::new("x", Shape::number())]).unwrap();
    let empty = Environment::new([] as [&str; 0]).unwrap();
    let options = CompileOptions {
        source_id: b"grammar/labelled",
    };
    for (env, source, code, span) in [
        (&empty, "1 in (string join,2)", "SUBSET_UNSUPPORTED", 2..4),
        (&empty, "[date and time..2]", "SUBSET_UNSUPPORTED", 0..1),
        (&typed, r#"x.typo "abc""#, "TYPE_MISMATCH", 2..6),
        (&empty, "{a ’b:1}", "SUBSET_UNSUPPORTED", 3..6),
        (
            &empty,
            "{f:function(a ’ b) 1}",
            "SUBSET_UNSUPPORTED",
            14..17,
        ),
        (
            &empty,
            "some a ’ b in [1] satisfies true",
            "SUBSET_UNSUPPORTED",
            7..10,
        ),
    ] {
        let d = diagnostic(env.compile_with_options(source.as_bytes(), options));
        assert_compile_diagnostic(&d, source, "grammar/labelled", code, span);
    }
}

// The case labels identify the disallowed grammar forms.
#[test]
fn accepted_stop_rows_keep_their_owner() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    const MULTIPLE_BINDINGS: &str = "multiple iterator bindings";
    const HIDDEN_SPECIAL: &str = "hidden special name";
    for (source, span, message) in [
        ("[1 + sum..2]", 0..1, RANGE_VALUE),
        ("[-sum..2]", 0..1, RANGE_VALUE),
        ("[if true then 1 else sum..2]", 0..1, RANGE_VALUE),
        ("1 in (1+z,2)", 2..4, COMMA_MEMBERSHIP),
        ("[1 + string join..2]", 0..1, RANGE_VALUE),
        ("for i in sum, j in [2] return i", 12..13, MULTIPLE_BINDINGS),
        (
            "some i in sum, j in [2] satisfies true",
            13..14,
            MULTIPLE_BINDINGS,
        ),
        (
            "for i in 1..sum, j in [2] return i",
            15..16,
            MULTIPLE_BINDINGS,
        ),
        ("( {a: sum, b:2} )", 6..9, FUNCTION_NAME),
        ("for i in [1,sum,2] return i", 12..15, FUNCTION_NAME),
        ("{a ** b:1}", 1..7, CONTEXT_ENTRY_NAME),
        ("{a .. b:1}", 1..7, CONTEXT_ENTRY_NAME),
        ("{a ... b:1}", 1..8, CONTEXT_ENTRY_NAME),
        ("1 instance of foo.bar", 14..21, SOURCE_TYPE),
        ("1 instance of list.foo", 14..22, SOURCE_TYPE),
        ("1 instance of number.foo.bar", 14..28, SOURCE_TYPE),
        ("sum...", 3..6, "descendant operator"),
        ("sum between 1 and 2", 4..11, "between expression"),
        ("? 1", 0..1, HIDDEN_SPECIAL),
        ("partial 1", 0..7, HIDDEN_SPECIAL),
        ("sum(a - b:2)", 4..9, "named arguments"),
    ] {
        check(
            &env,
            source,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            span,
            Some(message),
        );
    }
    for (source, span) in [
        ("external 1", 0..8),
        ("then 1", 0..4),
        ("else 1", 0..4),
        ("abs $", 4..5),
        ("abs `", 4..5),
    ] {
        check(
            &env,
            source,
            CompileOptions::default(),
            "SYNTAX_ERROR",
            span,
            None,
        );
    }
    check(
        &env,
        "1 instance of ) 0",
        CompileOptions::default(),
        "SYNTAX_ERROR",
        14..15,
        None,
    );
}

// Accessing an absent member of a declared closed context reports MISSING_FIELD at the member.
#[test]
fn context_shape_members_stop_at_the_member() {
    use feelite::{Declaration, Shape};
    let leaf = Shape::context([("ok", Shape::number())], []).unwrap();
    let shape = Shape::context([("field", leaf)], []).unwrap();
    let env = Environment::from_declarations([Declaration::new("x", shape)]).unwrap();
    for (source, expected) in [("x.typo 1", 2..6), ("x.field.typo 1", 8..12)] {
        for d in [
            diagnostic(env.compile(source)),
            diagnostic(env.compile_with_options(source.as_bytes(), CompileOptions::default())),
        ] {
            assert_eq!(
                (d.code.as_ref(), d.span.start..d.span.end),
                ("MISSING_FIELD", expected.clone())
            );
        }
    }
    assert!(env.compile("x.field.ok").is_ok());
}

// Compile limits are separate from the shape checks on admitted inputs.
#[test]
fn shaped_member_sources_report_member_diagnostics() {
    use feelite::{Declaration, Shape};
    let leaf = Shape::context([("b", Shape::number())], []).unwrap();
    let root = Shape::context([("a", leaf)], []).unwrap();
    let env = Environment::from_declarations([Declaration::new("x", root)]).unwrap();

    for (source, missing_member) in [
        ("x.a", None),
        ("x.z + 1", Some(2..3)),
        ("x.a.b", None),
        ("x.a.z + 1", Some(4..5)),
        ("(x).a.b", None),
    ] {
        if let Some(member) = missing_member {
            let error = diagnostic(env.compile(source));
            assert_eq!(error.code, "MISSING_FIELD", "{source}");
            assert_eq!(error.span.start..error.span.end, member, "{source}");
        } else {
            assert!(env.compile(source).is_ok(), "{source}");
        }
    }
}

// Source functions are allowed only in outermost context entries.
#[test]
fn iteration_body_context_cannot_declare_a_function() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    check(
        &env,
        "for i in [1] return {f:function(x) i+x,r:1}",
        CompileOptions::default(),
        "SUBSET_UNSUPPORTED",
        23..31,
        Some("function definition outside an outermost context entry"),
    );
}

// A source function body cannot contain a function definition.
#[test]
fn nested_function_capture_of_an_enclosing_formal_keeps_the_definition_rule() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    check(
        &env,
        "{f:function(x) {g:function(y) x+y},r:1}",
        CompileOptions::default(),
        "SUBSET_UNSUPPORTED",
        18..26,
        Some("function definition outside an outermost context entry"),
    );
}

// The diagnostic identifies the first function outside an outermost context entry.
#[test]
fn nested_function_definitions_report_the_first_inner_function() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, span) in [
        ("{f:function(x) function(y) function(z) x}", 15..23),
        (
            "{f:function(x) {hold:x, g:function(y) function(z) x}}",
            26..34,
        ),
        (
            "{f:function(x) for n in [x] return {g:function(y) function(z) x}}",
            38..46,
        ),
    ] {
        let error = diagnostic(env.compile(source));
        assert_eq!(error.code, "SUBSET_UNSUPPORTED", "{source}");
        assert_eq!(error.span.start..error.span.end, span, "{source}");
    }
}

// The first bare name is unbound. Valid string content does not supply a definition.
#[test]
fn admitted_source_with_long_string_preserves_the_unbound_name_diagnostic() {
    let source = format!("no 12foo next \"{}\"", "x".repeat(32_000));
    let env = Environment::new([] as [&str; 0]).unwrap();
    for d in [
        diagnostic(compile(&source)),
        diagnostic(compile_with_options(
            source.as_bytes(),
            CompileOptions::default(),
        )),
        diagnostic(env.compile(&source)),
        diagnostic(env.compile_with_options(source.as_bytes(), CompileOptions::default())),
    ] {
        assert_eq!(
            (d.code.as_ref(), d.span.start..d.span.end),
            ("SUBSET_UNSUPPORTED", 0..2)
        );
    }
}

// Unsupported source types, invalid decimal spelling and compile limits exercise separate rules.
#[test]
fn qualified_source_type_reads_its_actual_boundary_before_the_type_rule() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, end) in [
        ("1 instance of number.extra", 26),
        ("1 instance of number.extra.more", 31),
    ] {
        check(
            &env,
            source,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            14..end,
            Some(SOURCE_TYPE),
        );
    }
}

#[test]
fn excluded_prefixes_stop_without_completing_an_operand() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, rule, span) in [
        ("= 10", COMPARISON_UNARY_TEST, (0, 1)),
        ("!= 10", COMPARISON_UNARY_TEST, (0, 2)),
        ("<\n", COMPARISON_UNARY_TEST, (0, 1)),
        ("{ok:>}", COMPARISON_UNARY_TEST, (4, 5)),
        ("]y 1", RANGE_VALUE, (0, 1)),
        ("[7..]", RANGE_VALUE, (0, 1)),
        ("(1..)", RANGE_VALUE, (0, 1)),
        ("sum(1,])", RANGE_VALUE, (6, 7)),
        ("sum(0, ])", RANGE_VALUE, (7, 8)),
        ("{\"key\"}", "quoted context key", (1, 6)),
    ] {
        let options = CompileOptions {
            source_id: b"grammar/admitted",
        };
        let defaults = (!matches!(source, "{ok:>}" | r#"{"key"}"#))
            .then(|| [diagnostic(compile(source)), diagnostic(env.compile(source))])
            .into_iter()
            .flatten();
        for error in defaults.chain([
            compile_with_options(source.as_bytes(), options)
                .err()
                .unwrap(),
            env.compile_with_options(source.as_bytes(), options)
                .err()
                .unwrap(),
        ]) {
            assert_eq!(
                error.code, "SUBSET_UNSUPPORTED",
                "{source}, {rule}: {error}"
            );
            assert_eq!((error.span.start, error.span.end), span, "{source}");
        }
    }
}

// Iterators accept one binding. A permitted compile limit does not change that grammar rule.
#[test]
fn admitted_multiple_bindings_report_the_separator() {
    for source in [
        "for x in [1], y in [2] return x",
        "some x in [1], y in [2] satisfies true",
        "every x in [1], y in [2] satisfies true",
        "for x in 1..2, y in [3] return x",
    ] {
        let comma = source.find(',').unwrap();
        let d = compile(source).err().unwrap();
        assert_eq!(d.code, "SUBSET_UNSUPPORTED", "{source}: {d}");
        assert_eq!((d.span.start, d.span.end), (comma, comma + 1), "{source}");
        let admitted = compile_with_options(source.as_bytes(), CompileOptions::default())
            .err()
            .unwrap();
        assert_eq!(diagnostic_fields(&admitted), diagnostic_fields(&d));
    }
}

// The case labels identify the grammar or name rule.
#[test]
fn admitted_grammar_and_lexical_failures_have_source_locations() {
    const CALLEE: &str = "unsupported callee";
    const HIDDEN_SPECIAL: &str = "hidden special name";
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, code, rule, span) in [
        ("[sum..2]", "SUBSET_UNSUPPORTED", RANGE_VALUE, (0, 1)),
        ("1 in (y, )", "SUBSET_UNSUPPORTED", COMMA_MEMBERSHIP, (2, 4)),
        ("1 in (1,)", "SUBSET_UNSUPPORTED", COMMA_MEMBERSHIP, (2, 4)),
        (
            "sum(count:1)",
            "SUBSET_UNSUPPORTED",
            "named arguments",
            (4, 9),
        ),
        ("sum(1, a:2)", "SYNTAX_ERROR", "named arguments", (8, 9)),
        ("{f:1,r:f(2)}.r", "SUBSET_UNSUPPORTED", CALLEE, (7, 8)),
        ("f(1)", "SUBSET_UNSUPPORTED", UNBOUND_NAME, (0, 1)),
        (
            "y z()",
            "SUBSET_UNSUPPORTED",
            "unregistered multiword callee",
            (0, 3),
        ),
        (
            "{f:function(x) x,r:(f)(2)}.r",
            "SUBSET_UNSUPPORTED",
            "parenthesized callee",
            (20, 21),
        ),
        (
            "{f:function(x,x)x}",
            "SUBSET_UNSUPPORTED",
            "duplicate formal parameter (FEEL 2.13.2)",
            (14, 15),
        ),
        (
            "{f:function(x:number)x}",
            "SUBSET_UNSUPPORTED",
            "typed formal parameter",
            (13, 14),
        ),
        (
            "1 /*",
            "SYNTAX_ERROR",
            "FEEL lexical comment syntax",
            (2, 4),
        ),
        (
            "{a\u{2019}b:1}",
            "SUBSET_UNSUPPORTED",
            "excluded character",
            (2, 5),
        ),
        ("[] (1)", "SUBSET_UNSUPPORTED", CALLEE, (0, 2)),
        (
            "[] -1..2]]",
            "SYNTAX_ERROR",
            "range outside iteration",
            (5, 7),
        ),
        (
            "1 instance of function<number> -> number",
            "SUBSET_UNSUPPORTED",
            SOURCE_TYPE,
            (14, 22),
        ),
        (
            "1 instance of range<number>",
            "SUBSET_UNSUPPORTED",
            SOURCE_TYPE,
            (14, 19),
        ),
        (
            "1 instance of number.extra",
            "SUBSET_UNSUPPORTED",
            SOURCE_TYPE,
            (14, 26),
        ),
        (
            "1 instance of number.",
            "SYNTAX_ERROR",
            "incomplete source type",
            (21, 21),
        ),
        (
            "1 ... a",
            "SUBSET_UNSUPPORTED",
            "descendant operator",
            (2, 5),
        ),
        ("item", "SUBSET_UNSUPPORTED", UNBOUND_NAME, (0, 4)),
        ("?", "SUBSET_UNSUPPORTED", HIDDEN_SPECIAL, (0, 1)),
        ("partial", "SUBSET_UNSUPPORTED", HIDDEN_SPECIAL, (0, 7)),
        (
            "{true:1}",
            "SUBSET_UNSUPPORTED",
            "reserved definition name",
            (1, 5),
        ),
        (
            r#"@"2020""#,
            "SUBSET_UNSUPPORTED",
            "temporal literal",
            (0, 1),
        ),
        (
            "{f:function() external}",
            "SUBSET_UNSUPPORTED",
            "external function definition",
            (14, 22),
        ),
        (
            r#""\u00zz""#,
            "SYNTAX_ERROR",
            "malformed Unicode escape",
            (0, 6),
        ),
    ] {
        check(
            &env,
            source,
            CompileOptions::default(),
            code,
            span.0..span.1,
            Some(rule),
        );
    }
}

// Compile limits bound source bytes and AST depth. Admitted inputs still follow the range
// syntax rules.
#[test]
fn bounded_debug_and_release_compile_matrix_runs_on_a_two_mib_stack() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let env = Environment::new([] as [&str; 0]).unwrap();
            let source = "[sum..2]";
            let options = CompileOptions {
                source_id: b"small-stack/range",
            };
            for row in compile_rows(&env, source, options) {
                let d = diagnostic(row);
                assert_compile_diagnostic(
                    &d,
                    source,
                    "small-stack/range",
                    "SUBSET_UNSUPPORTED",
                    0..1,
                );
            }

            let source = "[[1]]";
            let labelled = CompileOptions {
                source_id: b"small-stack/limit",
            };
            let too_long = format!("/*{}*/1", "a".repeat(64 * 1024));
            let too_deep = format!("{}1{}", "[".repeat(128), "]".repeat(128));
            for excessive in [&too_long, &too_deep] {
                for row in compile_rows(&env, excessive, labelled) {
                    let d = diagnostic(row);
                    assert_eq!(
                        (d.code.as_ref(), d.source_id()),
                        ("COMPILE_LIMIT", "small-stack/limit")
                    );
                }
            }
            for row in compile_rows(&env, source, labelled) {
                assert_eq!(
                    row.unwrap()
                        .evaluate_value()
                        .unwrap()
                        .to_json(usize::MAX)
                        .unwrap(),
                    b"[[1]]"
                );
            }

            let safe_nesting = format!("{}1{}", "(".repeat(32), ")".repeat(32));
            for (source, json) in [
                ("1 in ([1,2])", "true"),
                ("{x:1,f:function(a) x+a,v:f(2)}.v", "3"),
                ("if true then [1,2] else [3]", "[1,2]"),
                ("for x in [1,2] return x+1", "[2,3]"),
                (&safe_nesting, "1"),
            ] {
                for row in compile_rows(&env, source, CompileOptions::default()) {
                    assert_eq!(
                        row.unwrap()
                            .evaluate_value()
                            .unwrap()
                            .to_json(usize::MAX)
                            .unwrap(),
                        json.as_bytes(),
                        "{source}"
                    );
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

// Unary comparisons and exponent notation are excluded. Each input isolates one lexer or parser
// error.
#[test]
fn isolated_unary_comparison_reports_its_operator() {
    let comparison = diagnostic(compile(r#"= "a""#));
    assert_eq!(
        (
            comparison.code.as_ref(),
            comparison.span.start..comparison.span.end
        ),
        ("SUBSET_UNSUPPORTED", 0..1)
    );
}

fn assert_compile_diagnostic(
    d: &Diagnostic,
    source: &str,
    label: &str,
    code: &str,
    span: Range<usize>,
) {
    let prefix = &source[..span.start];
    let line = 1 + prefix.bytes().filter(|&byte| byte == b'\n').count();
    let column = 1 + prefix.rsplit('\n').next().unwrap().chars().count();
    assert_eq!(
        diagnostic_fields(d),
        (
            code,
            "",
            "",
            feelite::Span {
                start: span.start,
                end: span.end,
                line,
                column
            },
            label
        ),
        "{source:?}",
    );
}

#[test]
fn visible_host_function_names_are_rejected_at_definitions() {
    let env = Environment::new([] as [&str; 0])
        .unwrap()
        .with_host_functions(vec![HostFunction::new("echo", &[], |_, _| {
            Ok(HostCallReport::Success {
                value: Value::Null,
                warnings: Vec::new(),
            })
        })])
        .unwrap();
    for (before, after) in [
        ("{", ": function(x) x}"),
        ("{", ": ((function(x) x))}"),
        ("{", ": 1}"),
        ("{outer: {\n /* 눈 */ ", ": 1}}"),
        ("{f: function(", ") 1}"),
        ("for ", " in [1] return 1"),
        ("some ", " in [1] satisfies true"),
        ("every ", " in [1] satisfies true"),
    ] {
        let source = format!("{before}echo{after}");
        assert_compile_diagnostic(
            &diagnostic(env.compile(&source)),
            &source,
            "",
            "SUBSET_UNSUPPORTED",
            before.len()..before.len() + "echo".len(),
        );
    }
}

#[test]
fn prior_source_function_names_are_rejected_at_inner_definitions() {
    for (before, after) in [
        ("r: {", ": 1}"),
        ("g: function(", ") 1"),
        ("r: for ", " in [1] return 1"),
        ("r: some ", " in [1] satisfies true"),
        ("r: every ", " in [1] satisfies true"),
    ] {
        let prefix = format!("{{f: function() 1, {before}");
        let source = format!("{prefix}f{after}}}");
        assert_compile_diagnostic(
            &diagnostic(compile(&source)),
            &source,
            "",
            "SUBSET_UNSUPPORTED",
            prefix.len()..prefix.len() + 1,
        );
    }
}

#[test]
fn input_names_are_rejected_for_source_functions_before_the_body() {
    let env = Environment::new(["x"]).unwrap();
    for source in ["{x: function() 1}", "{x: (function() missing)}"] {
        assert_compile_diagnostic(
            &diagnostic(env.compile(source)),
            source,
            "",
            "SUBSET_UNSUPPORTED",
            1..2,
        );
    }
}

#[test]
fn ordinary_definitions_can_shadow_input_names() {
    let env = Environment::new(["x"]).unwrap();
    let input = env
        .prepare_input([("x", Value::new_number("9").unwrap())])
        .unwrap();
    for (source, expected) in [
        ("{x: 2, r: x}.r", "2"),
        ("{r: {x: 2, seen: x}.seen}.r", "2"),
        ("{f: function(x) x, r: f(2)}.r", "2"),
        ("for x in [2] return x", "[2]"),
        ("some x in [2] satisfies x = 2", "true"),
        ("every x in [2] satisfies x = 2", "true"),
    ] {
        let value = env
            .compile(source)
            .unwrap()
            .evaluate_prepared_value(&input)
            .unwrap();
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn duplicate_context_keys_keep_the_evaluation_diagnostic_with_functions() {
    let env = Environment::new(["x"]).unwrap();
    for (source, second_key) in [
        ("{f: function(x) x, f: 1}", 19),
        ("{x: 1, x: function() 2}", 7),
    ] {
        let EvaluationOutcome::NullWithError(error) =
            env.compile(source).unwrap().evaluate().unwrap()
        else {
            panic!("{source}: expected a duplicate key diagnostic");
        };
        assert_eq!(error.code, "DUPLICATE_KEY", "{source}");
        assert_eq!(
            error.span,
            feelite::Span {
                start: second_key,
                end: second_key + 1,
                line: 1,
                column: second_key + 1,
            },
            "{source}",
        );
    }
}

#[test]
fn reserved_function_key_is_rejected_before_the_body() {
    let source = "{sum: function() missing}";
    assert_compile_diagnostic(
        &diagnostic(compile(source)),
        source,
        "",
        "SUBSET_UNSUPPORTED",
        1..4,
    );
}

#[test]
fn source_function_names_are_visible_only_after_their_entries() {
    for (source, expected) in [
        ("{f: function(f) f + 1, r: f(1)}.r", "2"),
        (
            "{early: {later: 2}.later, f: function(later) later + 1, iter: for later in [3] return later, later: function() 4, r: [early, f(1), iter, later()]}.r",
            "[2,2,[3],4]",
        ),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn visible_function_names_can_be_members_and_argument_labels() {
    let env = Environment::new(["data"])
        .unwrap()
        .with_host_functions(vec![HostFunction::new(
            "echo",
            &["echo"],
            |_, arguments: &[Value]| {
                Ok(HostCallReport::Success {
                    value: arguments[0].clone(),
                    warnings: Vec::new(),
                })
            },
        )])
        .unwrap();
    let input = env
        .prepare_input([("data", Value::from_json(br#"{"echo":2}"#).unwrap())])
        .unwrap();
    let source = "{f: function(x) x + 1, r: f(echo(echo: data.echo))}.r";
    let value = env
        .compile(source)
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"3");
}

#[test]
fn parsing_and_compiling_agree_on_a_visible_function_name_conflict() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    let source = "{f: function() 1, r: {f: 2}}";
    let options = CompileOptions {
        source_id: b"names",
    };
    let parsed = env.parse(source.as_bytes(), options).err().unwrap();
    let compiled = diagnostic(compile_with_options(source.as_bytes(), options));
    assert_compile_diagnostic(&parsed, source, "names", "SUBSET_UNSUPPORTED", 22..23);
    assert_eq!(parsed, compiled);
}

// Invalid definitions and decimals retain their diagnostic locations and attribution.
#[test]
fn definition_slots_preserve_independent_diagnostics_across_entrypoints() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for options in [
        CompileOptions::default(),
        CompileOptions {
            source_id: "definition/雪".as_bytes(),
        },
    ] {
        for row in compile_rows(&env, "{힣:1}", options) {
            let value = row.unwrap().evaluate_value().unwrap();
            assert_eq!(value.to_json(usize::MAX).unwrap(), r#"{"힣":1}"#.as_bytes());
        }
    }
    for (source, code, span) in [
        ("{\n  1é:1}", "SUBSET_UNSUPPORTED", 4..7),
        ("{é:1,e\u{301}:2}.e\u{301}", "SUBSET_UNSUPPORTED", 6..9),
        ("{sum:1}", "SUBSET_UNSUPPORTED", 1..4),
        ("{f:function(sum) 1,r:f(0)}.r", "SUBSET_UNSUPPORTED", 12..15),
        ("for sum in [1] return 0", "SUBSET_UNSUPPORTED", 4..7),
        (
            "{f:function(x 1abc) 1,r:f(0)}",
            "SUBSET_UNSUPPORTED",
            12..18,
        ),
        (
            "{outer:for 3_漢 in [1] return 0}",
            "SUBSET_UNSUPPORTED",
            11..16,
        ),
        ("{ok:1e2}", "SYNTAX_ERROR", 4..7),
    ] {
        for (options, label) in [
            (CompileOptions::default(), ""),
            (
                CompileOptions {
                    source_id: "definition/雪".as_bytes(),
                },
                "definition/雪",
            ),
        ] {
            for row in compile_rows(&env, source, options) {
                assert_compile_diagnostic(&diagnostic(row), source, label, code, span.clone());
            }
        }
    }
}

fn pin(env: &Environment, source: &str, code: &str, start: usize, end: usize) {
    for row in compile_rows(env, source, CompileOptions::default()) {
        assert_compile_diagnostic(&diagnostic(row), source, "", code, start..end);
    }
}

// Definitions, members, iteration, source types and numbers each follow their own syntax rules.
#[test]
fn definition_and_expression_tokens_are_classified() {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    for (source, code, start, end) in [
        ("for x 1abc in [1] return 0", "SUBSET_UNSUPPORTED", 4, 10),
        ("{1abc", "SYNTAX_ERROR", 1, 5),
        ("{1abc 1}", "SYNTAX_ERROR", 1, 5),
        ("{f:function(1abc", "SYNTAX_ERROR", 12, 16),
        ("{f:function(1abc = 1) 1,r:f(0)}", "SYNTAX_ERROR", 12, 16),
        ("{ok:1abc}", "SYNTAX_ERROR", 4, 8),
        ("{fn:function(ok) 1abc}", "SYNTAX_ERROR", 17, 21),
        ("for valid in in 0", "SYNTAX_ERROR", 13, 15),
        ("{1abc:1}", "SUBSET_UNSUPPORTED", 1, 5),
        ("{valid:`}", "SYNTAX_ERROR", 7, 8),
        ("{valid:'}", "SYNTAX_ERROR", 7, 8),
        ("{valid:1e2}", "SYNTAX_ERROR", 7, 10),
        (
            "{a:for x in [1],1abc in [2] return 0,z:1}",
            "SUBSET_UNSUPPORTED",
            15,
            16,
        ),
        (
            "{a:every x in [1],1abc in [2] satisfies true,z:1}",
            "SUBSET_UNSUPPORTED",
            17,
            18,
        ),
        ("1abc", "SYNTAX_ERROR", 0, 4),
        ("1e2", "SYNTAX_ERROR", 0, 3),
        ("{a:{b:1},v:a.for}", "SYNTAX_ERROR", 13, 16),
        ("1 instance of date", "SUBSET_UNSUPPORTED", 14, 18),
        ("1 instance of 1", "SYNTAX_ERROR", 14, 15),
    ] {
        pin(&env, source, code, start, end);
    }
}

// Diagnostic spans cover invalid definition names, iteration expressions and numeric syntax.
#[test]
fn invalid_expression_tokens_have_source_locations() {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    for (source, start, end) in [
        ("12foo", 0, 5),
        ("{ok:1 1abc}", 6, 10),
        ("for x in 1 1abc return 0", 11, 15),
        ("some x in [1] 1abc satisfies true", 14, 18),
        ("every x in [1] 1abc satisfies true", 15, 19),
        ("{f:function(x) 2 1abc}", 17, 21),
        ("1 + )", 4, 5),
        ("{fnx:function(next70\t, `}", 23, 24),
        ("``", 0, 1),
        ("`#", 0, 1),
    ] {
        pin(&env, source, "SYNTAX_ERROR", start, end);
    }
}

// A malformed text token is rejected at its source location.
#[test]
fn compiler_paths_agree_on_bad_lexical_tokens() {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    for (left, start) in [("", 0), ("1 + ", 4)] {
        for bad in ["`", "'", "\""] {
            let source = format!("{left}{bad}");
            pin(&env, &source, "SYNTAX_ERROR", start, start + 1);
        }
    }
}

// Standalone range values are unsupported. A malformed arithmetic endpoint does not form a range
// expression.
#[test]
fn operand_bracket_stops_before_endpoint_formation() {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    for source in [
        "]1 2..3]",
        "]1..2 3]",
        "]1abc..3]",
        "]1..2abc]",
        "]1..3]",
        "]1..3)",
        "]salary band..top rate]",
    ] {
        pin(&env, source, "SUBSET_UNSUPPORTED", 0, 1);
    }
    pin(&env, "[1 + ..2]", "SYNTAX_ERROR", 5, 7);
}

// Invalid formals and invalid number syntax have separate diagnostics with their source
// locations.
#[test]
fn invalid_definition_start_preserves_source_attribution() {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    for (source, start, end) in [
        ("{f:function(] /**/ }", 12, 13),
        ("{] :4}", 1, 2),
        ("{f:function(+ 1)}", 12, 13),
        ("{. 1}", 1, 2),
        ("for ] in [1] return 0", 4, 5),
    ] {
        pin(&env, source, "SYNTAX_ERROR", start, end);
    }

    let source = "{f:function(\n  x) 1e2}";
    let options = CompileOptions {
        source_id: b"test/definition",
    };
    let diagnostic = compile_with_options(source.as_bytes(), options)
        .err()
        .unwrap();
    assert_eq!(
        diagnostic_fields(
            &env.compile_with_options(source.as_bytes(), options)
                .err()
                .unwrap()
        ),
        diagnostic_fields(&diagnostic),
    );
    assert_eq!(diagnostic.code, "SYNTAX_ERROR");
    assert_eq!(
        (
            diagnostic.span.start,
            diagnostic.span.end,
            diagnostic.span.line,
            diagnostic.span.column
        ),
        (18, 21, 2, 6)
    );
    assert_eq!(diagnostic.source_id(), "test/definition");
    assert_eq!(diagnostic.operation.as_ref(), "");
    assert_eq!(diagnostic.cause.as_ref(), "");
}

fn assert_entrypoints(source: &str, (code, start, end): (&str, usize, usize)) {
    let env = Environment::new([] as [&str; 0]).unwrap();
    check(
        &env,
        source,
        CompileOptions::default(),
        code,
        start..end,
        None,
    );
}

#[test]
fn definition_lookahead_does_not_change_multiple_binding_or_member_errors() {
    for (source, expected) in [
        (
            "{a:for x in [1],y in [2] return 0}",
            ("SUBSET_UNSUPPORTED", 15, 16),
        ),
        (
            "{a:some x in [1],y in [2] satisfies true}",
            ("SUBSET_UNSUPPORTED", 16, 17),
        ),
        (
            "{a:every x in [1],y in [2] satisfies true}",
            ("SUBSET_UNSUPPORTED", 17, 18),
        ),
        ("{a:{b:1},v:a.some}", ("SYNTAX_ERROR", 13, 17)),
        ("{a:{b:1},v:a.every}", ("SYNTAX_ERROR", 13, 18)),
    ] {
        assert_entrypoints(source, expected);
    }
}

// A digit-leading binding is invalid. The diagnostic covers its source span.
#[test]
fn completed_definition_names_reject_digit_leading_identifiers() {
    for (source, name_start) in [
        ("{f:function(1abc) 1,r:f(0)}", 12),
        ("{f:function(1abc,x) 1,r:f(0,0)}", 12),
        ("for 1abc in [1] return 0", 4),
        ("some 1abc in [1] satisfies true", 5),
        ("every 1abc in [1] satisfies true", 6),
    ] {
        assert_entrypoints(source, ("SUBSET_UNSUPPORTED", name_start, name_start + 4));
    }
}

fn definitions(name: &str) -> [String; 5] {
    [
        format!("{{{name}:1}}"),
        format!("{{f:function({name}) 1,x:f(0)}}"),
        format!("for {name} in [1] return 0"),
        format!("some {name} in [1] satisfies true"),
        format!("every {name} in [1] satisfies true"),
    ]
}

// A definition requires an identifier even when it contains a number token.
#[test]
fn numeric_tokens_in_completed_definitions_are_invalid_names() {
    for name in ["123", "0", "1.2", "1 abc"] {
        for source in definitions(name) {
            let start = source.find(name).unwrap();
            assert_entrypoints(&source, ("SUBSET_UNSUPPORTED", start, start + name.len()));
        }
    }
}

// Decimals use plain notation. Exponent notation cannot be reinterpreted as a name.
#[test]
fn exponent_notation_is_rejected_as_lexical_syntax() {
    for name in ["1e2", "1E-2"] {
        if name != "1e2" {
            assert_entrypoints(name, ("SYNTAX_ERROR", 0, name.len()));
        }
        for source in definitions(name) {
            let start = source.find(name).unwrap();
            assert_entrypoints(&source, ("SYNTAX_ERROR", start, start + name.len()));
        }
    }
}

#[test]
fn exponent_ends_before_a_name_if_punctuation_breaks_the_identifier() {
    for (exponent, suffix) in [
        ("1e+2", "가"),
        (".5E-12", "x"),
        ("1.2e+3", "_a"),
        (".5e2", "가"),
        ("1.2E3", "_b"),
        ("0.0e1", "\u{300}"),
    ] {
        let spelling = format!("{exponent}{suffix}");
        assert_entrypoints(&spelling, ("SYNTAX_ERROR", 0, exponent.len()));
        for source in definitions(&spelling) {
            let start = source.find(exponent).unwrap();
            assert_entrypoints(&source, ("SYNTAX_ERROR", start, start + exponent.len()));
        }
    }
    let long = format!("0.{}e2", "0".repeat(38));
    let spelling = format!("{long}가");
    assert_entrypoints(&spelling, ("INVALID_VALUE", 0, long.len()));
    for source in definitions(&spelling) {
        let start = source.find(&long).unwrap();
        assert_entrypoints(&source, ("INVALID_VALUE", start, start + long.len()));
    }
    for name in ["1e2가", "1E2abc", "1e"] {
        for source in definitions(name) {
            let start = source.find(name).unwrap();
            assert_entrypoints(&source, ("SUBSET_UNSUPPORTED", start, start + name.len()));
        }
    }
}

#[test]
fn exponent_limit_counts_only_the_unsigned_token() {
    for (token, code) in [
        (format!("1e+{}", "0".repeat(38)), "SYNTAX_ERROR"),
        (format!("1e+{}", "0".repeat(39)), "INVALID_VALUE"),
        (format!("{}e2", "9".repeat(40)), "INVALID_VALUE"),
        (format!("{}E-2", "9".repeat(42)), "INVALID_VALUE"),
    ] {
        for source in definitions(&token).into_iter().chain([
            format!("-{token}"),
            format!("- {token}"),
            format!("-({token})"),
            format!("0 -{token}"),
            format!("1/{token}"),
        ]) {
            let start = source.find(&token).unwrap();
            assert_entrypoints(&source, (code, start, start + token.len()));
        }
    }
}

// A for expression requires a source expression. Malformed tokens do not form definitions.
#[test]
fn outside_name_controls_report_syntax_error_spans() {
    assert_entrypoints("for valid in return 0", ("SYNTAX_ERROR", 13, 19));
    assert_entrypoints("1abc+2", ("SYNTAX_ERROR", 0, 4));
    assert_entrypoints("1e2", ("SYNTAX_ERROR", 0, 3));
    assert_entrypoints("1\u{300}", ("SYNTAX_ERROR", 0, 3));
}

fn diagnostics(source: &str) -> (Diagnostic, Diagnostic) {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    let options = CompileOptions { source_id: b"n1" };
    let [free, ordinary] = compile_rows(&env, source, options)
        .try_into()
        .unwrap_or_else(|_| panic!("{source}: expected only option-bearing entry points"));
    (diagnostic(free), diagnostic(ordinary))
}

#[test]
fn digit_leading_definition_names_are_rejected_at_the_name_in_all_compilers() {
    for (source, name) in [
        ("{1abc:1}", "1abc"),
        ("{a:[1],1abc:1}", "1abc"),
        ("{a 1abc:1}", "a 1abc"),
        ("{\n  1가:1}", "1가"),
        ("{f:function(1abc) 1,x:f(0)}", "1abc"),
        ("{f:function(x,1abc) 1,r:f(0,1)}", "1abc"),
        ("for 1abc in [1] return 0", "1abc"),
        ("some 1abc in [1] satisfies true", "1abc"),
        ("every 1abc in [1] satisfies true", "1abc"),
    ] {
        let (a, b) = diagnostics(source);
        assert_eq!(diagnostic_fields(&a), diagnostic_fields(&b), "{source}");
        let start = source.find(name).unwrap();
        assert_eq!(a.code, "SUBSET_UNSUPPORTED", "{source}");
        assert_eq!(a.source_id(), "n1");
        assert_eq!(
            (a.span.start, a.span.end),
            (start, start + name.len()),
            "{source}"
        );
        let prefix = &source[..start];
        assert_eq!(
            (a.span.line, a.span.column),
            (
                prefix.matches('\n').count() + 1,
                prefix.rsplit('\n').next().unwrap().chars().count() + 1
            ),
            "{source}"
        );
    }
}

// Iterators and functions require expressions for their sources or bodies. Exponent notation and compile
// limits are checked separately.
#[test]
fn digit_leading_definition_checks_do_not_override_other_compiler_errors() {
    for source in [
        "{key:}",
        "{f:function(p) ,x:f(0)}",
        "for name in [1] return )",
        "1e2",
        // The exponent token is invalid syntax in both compiler entrypoints.
        "1E-2",
    ] {
        let (a, b) = diagnostics(source);
        assert_eq!(diagnostic_fields(&a), diagnostic_fields(&b), "{source}");
        assert_eq!(a.code, "SYNTAX_ERROR", "{source}");
    }

    for source in [
        "for x in 1abc return 0",
        "some x in 1abc satisfies true",
        "every x in 1abc satisfies true",
    ] {
        let start = source.find("1abc").unwrap();
        let (free, ordinary) = diagnostics(source);
        assert_eq!(free, ordinary, "{source}");
        assert_eq!(free.code, "SYNTAX_ERROR", "{source}");
        assert_eq!(free.span.start..free.span.end, start..start + 4);
    }

    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    let source = format!("1 /*{}*/", "x".repeat(4096));
    assert!(env.compile(&source).is_ok());
}

#[test]
fn unbound_names_and_malformed_tokens_have_distinct_diagnostics() {
    let env = Environment::new(["declared"]).unwrap();
    for (source, expected, span) in [
        ("no", "SUBSET_UNSUPPORTED", 0..2),
        ("no 12foo next", "SUBSET_UNSUPPORTED", 0..2),
        ("1e2", "SYNTAX_ERROR", 0..3),
        ("1 /*", "SYNTAX_ERROR", 2..4),
    ] {
        let options = CompileOptions::default();
        for diagnostic in [
            compile_with_options(source.as_bytes(), options)
                .err()
                .unwrap(),
            env.compile_with_options(source.as_bytes(), options)
                .err()
                .unwrap(),
        ] {
            assert_eq!(diagnostic.code, expected, "{source}");
            assert_eq!(diagnostic.span.start..diagnostic.span.end, span, "{source}");
        }
    }
}

// Multiword calls are limited to registered builtins.
#[test]
fn compound_calls_and_definition_names_follow_the_subset_grammar() {
    let env = Environment::new(["declared"]).unwrap();
    let source = "no 12foo next(1)";
    let diagnostic = env.compile(source).err().unwrap();
    assert_eq!(diagnostic.code, "SUBSET_UNSUPPORTED");
    assert_eq!(
        diagnostic.span.start..diagnostic.span.end,
        0.."no 12foo next".len()
    );

    for source in ["declared", "{no:1}.no", r#"string join(["x"],",")"#] {
        assert!(env.compile(source).is_ok(), "{source}");
    }
    for source in ["{true:1}", "{true next:1}"] {
        assert_eq!(
            env.compile(source).err().unwrap().code,
            "SUBSET_UNSUPPORTED"
        );
    }
}

#[test]
fn ordered_local_index_preserves_source_order_and_nearest_bindings() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    let source = "{z:2, a:z + 3, y:{z:7, b:z + a}.b, r:y + z}.r";
    let result = env.compile(source).unwrap().evaluate().unwrap();
    assert!(matches!(
        result,
        feelite::EvaluationOutcome::Value(ref value)
            if value.to_json(usize::MAX).unwrap() == b"14"
    ));
}

#[test]
fn long_unicode_string_literals_preserve_their_values() {
    let literal = |count| format!("\"{}\"", "가".repeat(count));
    let (small, large) = (literal(1365), literal(2730));
    for source in [&small, &large] {
        let program = compile_with_options(source.as_bytes(), CompileOptions::default()).unwrap();
        assert_eq!(
            program.evaluate_value().unwrap().as_str(),
            Some(&source[1..source.len() - 1])
        );
    }
}

#[test]
fn a_noncall_starts_with_its_simple_name() {
    for source in ["no 12foo", "ghost word"] {
        let diagnostic = compile(source).err().unwrap();
        let end = source.find(' ').unwrap();
        assert_eq!(
            (
                diagnostic.code.as_ref(),
                diagnostic.span.start,
                diagnostic.span.end
            ),
            ("SUBSET_UNSUPPORTED", 0, end),
            "{source}"
        );
    }
    // An excluded builtin still owns its complete call head.
    let excluded_call = compile("date and time()").err().unwrap();
    assert_eq!(
        (
            excluded_call.code.as_ref(),
            excluded_call.span.start..excluded_call.span.end
        ),
        ("SUBSET_UNSUPPORTED", 0..13)
    );
}

// A member consumes an identifier, not its unrelated trailing source token.
#[test]
fn a_member_does_not_absorb_unexpected_suffix_tokens() {
    let env = Environment::from_declarations([]).unwrap();
    let prefix = "{a:1}.a 12foo";
    let suffix = " another_name /* bounded */";
    for source in [
        format!("{prefix}{}", " ".repeat(suffix.len())),
        format!("{prefix}{suffix}"),
    ] {
        let diagnostic = env
            .compile(&source)
            .err()
            .expect("expected source diagnostic");
        assert_eq!(
            (
                diagnostic.code.as_ref(),
                diagnostic.span.start,
                diagnostic.span.end
            ),
            ("SYNTAX_ERROR", 8, 13)
        );
    }
}

#[test]
fn admitted_text_uses_its_own_decoded_identity_at_all_compile_entries() {
    let environment = Environment::from_declarations([]).unwrap();
    let options = CompileOptions::default();
    let source = r#"["", "雪", "\u96ea", "a\t", "a\t"]"#;
    let programs = [
        compile(source).unwrap(),
        compile_with_options(source.as_bytes(), options).unwrap(),
        environment.compile(source).unwrap(),
        environment
            .compile_with_options(source.as_bytes(), options)
            .unwrap(),
    ];
    for program in programs {
        let value = program.evaluate_value().unwrap();
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            "[\"\",\"雪\",\"雪\",\"a\\t\",\"a\\t\"]".as_bytes()
        );
    }
}

// A string literal requires a closing quote. The missing-quote diagnostic stands once decided.
// Escape syntax is independent of that error.
#[test]
fn unsuccessful_lexing_preserves_its_diagnostic() {
    let environment = Environment::from_declarations([]).unwrap();
    let source = r#"["a","unfinished"#;
    let ordinary = compile(source).err().unwrap();
    assert_eq!(ordinary.code, "SYNTAX_ERROR");
    for actual in compile_rows(&environment, source, CompileOptions::default()) {
        assert_eq!(
            diagnostic_fields(&ordinary),
            diagnostic_fields(&diagnostic(actual))
        );
    }
}

// Decimal literals exclude exponent notation. The lexical error is returned once decided.
#[test]
fn exponent_literal_errors_preserve_their_classification() {
    let environment = Environment::from_declarations([]).unwrap();
    let boundary = format!("1e+{}", "0".repeat(38));
    assert_eq!(boundary.len(), 41);
    for (source, code) in [
        ("1e2".to_owned(), "SYNTAX_ERROR"),
        (format!("0-{boundary}"), "SYNTAX_ERROR"),
        (format!("-{boundary}"), "SYNTAX_ERROR"),
        (format!("if true then -{boundary} else 0"), "SYNTAX_ERROR"),
        (
            format!("{{f:function(a,b) -{boundary},r:f(0,0)}}"),
            "SYNTAX_ERROR",
        ),
        (format!("(1)-{boundary}"), "SYNTAX_ERROR"),
    ] {
        assert!(
            matches!(
                environment.compile(&source),
                Err(error) if error.code == code
            ),
            "{source}"
        );
    }
}

#[test]
fn definition_names_do_not_undergo_numeric_domain_checks() {
    for (spelling, exponent_error) in [
        ("9".repeat(39), "SYNTAX_ERROR"),
        ("7".repeat(42), "INVALID_VALUE"),
        (format!("0.{}", "0".repeat(39)), "INVALID_VALUE"),
    ] {
        assert_entrypoints(&spelling, ("INVALID_VALUE", 0, spelling.len()));
        for (before, after) in [
            ("{", ":1}"),
            ("{f:function(", ") 1,r:f(0)}.r"),
            ("for ", " in [1] return 1"),
            ("some ", " in [1] satisfies true"),
            ("every ", " in [1] satisfies true"),
        ] {
            let end = before.len() + spelling.len();
            assert_entrypoints(
                &format!("{before}{spelling}{after}"),
                ("SUBSET_UNSUPPORTED", before.len(), end),
            );
            assert_entrypoints(
                &format!("{before}{spelling}e2{after}"),
                (exponent_error, before.len(), end + 2),
            );
        }
    }
}

#[test]
fn signed_decimal_spellings_share_the_unsigned_text_limit() {
    let boundary = format!("10.{}", "0".repeat(38));
    assert_eq!(boundary.len(), 41);
    for build in [
        (|x: &str| format!("-{x}")) as fn(&str) -> String,
        |x| format!("- {x}"),
        |x| format!("-({x})"),
        |x| format!("0 -{x}"),
    ] {
        let good = build(&boundary);
        let value = compile(&good).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json(usize::MAX).unwrap(), b"-10");
        let bad_token = format!("{boundary}0");
        let bad = build(&bad_token);
        let at = bad.find(&bad_token).unwrap();
        assert_entrypoints(&bad, ("INVALID_VALUE", at, at + bad_token.len()));
    }
}

#[test]
fn unicode_identifiers_cover_binding_call_and_member_positions() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, expected) in [
        (
            "{가격:2, 세금계산:function(금액) 금액+1, 값:세금계산(가격)}.값",
            "3",
        ),
        ("{힣:7}.힣", "7"),
        ("{𐐀:7}.𐐀", "7"),
        ("{é:1}.é", "1"),
        ("{τεστ:3,名:function(x·y) τεστ+x·y,数:名(x·y:4)}.数", "7"),
        ("{가:1,각:2}.각", "2"),
    ] {
        for program in compile_rows(&env, source, CompileOptions::default()) {
            let value = program.unwrap().evaluate_value().unwrap();
            assert_eq!(
                value.to_json(usize::MAX).unwrap(),
                expected.as_bytes(),
                "{source}"
            );
        }
    }
}

#[test]
fn unicode_name_tokens_keep_their_original_byte_boundaries() {
    for (source, offending, code) in [
        ("/* 한글 */\n 1가", "1가", "SYNTAX_ERROR"),
        ("/* 한글 */\n {1가:1}", "1가", "SUBSET_UNSUPPORTED"),
        ("/* 한글 */\n \u{300}a", "\u{300}", "SUBSET_UNSUPPORTED"),
        ("/* 한글 */\n ’a", "’", "SUBSET_UNSUPPORTED"),
        ("/* 한글 */\n ?", "?", "SUBSET_UNSUPPORTED"),
        ("/* 한글 */\n ☃", "☃", "SUBSET_UNSUPPORTED"),
    ] {
        let start = source.rfind(offending).unwrap();
        assert_entrypoints(source, (code, start, start + offending.len()));
    }
    let source = r#"/* 한글 ? */ "가격?𐐀""#;
    let value = compile(source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_str(), Some("가격?𐐀"));
}
