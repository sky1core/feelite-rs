// SPDX-License-Identifier: Apache-2.0
//! An evaluation diagnostic names the construct that failed. Its span is that
//! construct, or the operand written at a position that takes one kind of
//! value: an iteration source, a range endpoint, a filter receiver, an index
//! or a condition.
use feelite::{
    Diagnostic, Environment, EvaluationOutcome, HostCallReport, HostFunction, HostIssue, compile,
};

/// The diagnostic of the source text without the two marks around the part
/// that the diagnostic must locate.
fn located(environment: &Environment, marked: &str) -> (Diagnostic, std::ops::Range<usize>) {
    let start = marked.find('«').expect("opening mark");
    let end = marked.find('»').expect("closing mark") - '«'.len_utf8();
    let source = marked.replace(['«', '»'], "");
    let program = environment
        .compile(&source)
        .unwrap_or_else(|error| panic!("{source}: {error}"));
    let error = match program.evaluate().unwrap() {
        EvaluationOutcome::NullWithError(error) => error,
        EvaluationOutcome::Invalid { error, .. } => error,
        outcome => panic!("{source}: {outcome:?}"),
    };
    (error, start..end)
}

#[test]
fn each_construct_is_named_and_located() {
    let fails = HostFunction::new("fails", &["x"], |_, _| {
        Ok(HostCallReport::Failure {
            warnings: vec![],
            error: HostIssue {
                code: "HOST".into(),
                message: "host".into(),
                cause: String::new(),
            },
        })
    });
    let environment = Environment::new(["absent"])
        .unwrap()
        .with_host_functions(vec![fails])
        .unwrap();
    let mut failures = Vec::new();
    for (marked, code, operation) in [
        ("[1, «\"a\" + 1»]", "TYPE_MISMATCH", "+"),
        ("[1, «1 - \"a\"»]", "TYPE_MISMATCH", "-"),
        ("«true * 2» + 1", "TYPE_MISMATCH", "*"),
        ("1 + «1 / 0»", "DIVISION_BY_ZERO", "/"),
        ("1 + «0 ** -1»", "DIVISION_BY_ZERO", "**"),
        ("[«2 ** 0.5»]", "INVALID_ARGUMENT", "**"),
        ("[«0 ** 0»]", "SUBSET_UNSUPPORTED", "**"),
        ("«-\"a\"» + 1", "TYPE_MISMATCH", "-"),
        ("[«1 = \"a\"»]", "TYPE_MISMATCH", "="),
        ("[«1 != \"a\"»]", "TYPE_MISMATCH", "!="),
        ("[«1 < \"a\"»]", "TYPE_MISMATCH", "<"),
        ("[«1 <= \"a\"»]", "TYPE_MISMATCH", "<="),
        ("[«1 > \"a\"»]", "TYPE_MISMATCH", ">"),
        ("[«1 >= \"a\"»]", "TYPE_MISMATCH", ">="),
        ("[«1 in 1»]", "SUBSET_UNSUPPORTED", "in"),
        ("[«(1).b»]", "TYPE_MISMATCH", "."),
        ("{a: 1, «a»: 2}", "DUPLICATE_KEY", "a"),
        ("[«absent»]", "UNKNOWN_NAME", "absent"),
        (
            "«if true then 99999999999999999999999999999999999999 + 1 else 0»",
            "NUMBER_OVERFLOW",
            "if",
        ),
        ("1 + «abs(\"a\")»", "TYPE_MISMATCH", "abs"),
        ("1 + «abs()»", "INVALID_ARITY", "abs"),
        (
            "1 + «string/**/length(1)»",
            "TYPE_MISMATCH",
            "string length",
        ),
        ("1 + «count(5)»", "SUBSET_UNSUPPORTED", "count"),
        ("1 + «number(\"a\")»", "INVALID_ARGUMENT", "number"),
        ("[«not(1)»]", "TYPE_MISMATCH", "not"),
        ("[«string()»]", "INVALID_ARITY", "string"),
        ("[«fails(1)»]", "HOST", "fails"),
        ("[«fails()»]", "INVALID_ARITY", "fails"),
        ("{f: function(a) a, r: «f()»}.r", "INVALID_ARITY", "f"),
        (
            "{f: function(a) «a + true», r: f(1)}.r",
            "TYPE_MISMATCH",
            "+",
        ),
        ("[for x in «(5)» return x]", "SUBSET_UNSUPPORTED", "for"),
        (
            "[some x in «1 + 1» satisfies x]",
            "SUBSET_UNSUPPORTED",
            "some",
        ),
        (
            "[every x in «{}» satisfies x]",
            "SUBSET_UNSUPPORTED",
            "every",
        ),
        ("[for x in 1..«\"a\"» return x]", "TYPE_MISMATCH", "for"),
        ("[for x in 0.5..«\"a\"» return x]", "TYPE_MISMATCH", "for"),
        (
            "[for x in «0.5»..1.5 return x]",
            "SUBSET_UNSUPPORTED",
            "for",
        ),
        ("[for x in 1..«1.5» return x]", "SUBSET_UNSUPPORTED", "for"),
        (
            "[for x in 1..«10 ** 18» return x]",
            "SUBSET_UNSUPPORTED",
            "for",
        ),
        ("[for x in 2..«1» return x]", "SUBSET_UNSUPPORTED", "for"),
        ("[for x in [1] return «x + true»]", "TYPE_MISMATCH", "+"),
        ("[«5»[1]]", "SUBSET_UNSUPPORTED", "["),
        ("[«(5)»[item > 1]]", "SUBSET_UNSUPPORTED", "["),
        ("[[1][«2.5»]]", "SUBSET_UNSUPPORTED", "["),
        ("[[1][«\"a\" + \"b\"»]]", "SUBSET_UNSUPPORTED", "["),
        ("[[1][«null»]]", "SUBSET_UNSUPPORTED", "["),
        ("[[1, 2][«item + 1»]]", "SUBSET_UNSUPPORTED", "["),
        ("[[1, 2][item > 1][«0.5»]]", "SUBSET_UNSUPPORTED", "["),
        ("if «1 + true» then 1 else 2", "TYPE_MISMATCH", "+"),
        ("true and «1 + true»", "TYPE_MISMATCH", "+"),
        ("«(1 + true)» instance of number", "TYPE_MISMATCH", "+"),
    ] {
        let (error, range) = located(&environment, marked);
        let span = error.span.start..error.span.end;
        if (&*error.code, &*error.operation, &span) != (code, operation, &range) {
            failures.push(format!(
                "{marked}: {} {} {span:?}, not {code} {operation} {range:?}",
                error.code, error.operation
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    for (source, sibling, expected) in [
        ("[{a: 1}.b]", r#"[«1 + ""»]"#, b"[null]".as_slice()),
        ("[null.b]", r#"[«1 + ""»]"#, b"[null]"),
        ("1 + string  length(null)", r#"1 + «(1 + "")»"#, b"null"),
        (
            "[for x in null return x]",
            r#"[for x in «(1 + "")» return x]"#,
            b"[null]",
        ),
        (
            "[some x in null satisfies x]",
            r#"[some x in «(1 + "")» satisfies x]"#,
            b"[null]",
        ),
        (
            "[every x in null satisfies x]",
            r#"[every x in «(1 + "")» satisfies x]"#,
            b"[null]",
        ),
        (
            "[for x in null..2 return x]",
            r#"[for x in «(1 + "")»..2 return x]"#,
            b"[null]",
        ),
    ] {
        let outcome = environment.compile(source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::Value(value) = outcome else {
            panic!("{source}: {outcome:?}");
        };
        assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{source}");
        let (error, range) = located(&environment, sibling);
        assert_eq!(
            (
                error.code.as_ref(),
                error.operation.as_ref(),
                error.span.start..error.span.end
            ),
            ("TYPE_MISMATCH", "+", range),
            "{sibling}"
        );
    }
}

#[test]
fn a_diagnostic_outside_evaluation_names_no_construct() {
    for source in [
        "1 +",
        "@\"2020-01-01\"",
        "x",
        "1234567890123456789012345678901234567890",
        "0.000000000000000000000000000000000000001",
        "{f: function(a, a) a}",
    ] {
        assert_eq!(&*compile(source).err().unwrap().operation, "", "{source}");
    }
}

#[test]
fn a_diagnostic_displays_its_label_position_code_and_message() {
    let options = feelite::CompileOptions { source_id: b"rule" };
    let labeled = feelite::compile_with_options(b"[1,\n 1 / 0]", options).unwrap();
    for (program, prefix) in [
        (labeled, "rule:2:2: DIVISION_BY_ZERO: "),
        (compile("[1,\n 1 / 0]").unwrap(), "2:2: DIVISION_BY_ZERO: "),
    ] {
        let EvaluationOutcome::NullWithError(error) = program.evaluate().unwrap() else {
            panic!("expected a diagnostic");
        };
        assert_eq!(error.to_string(), format!("{prefix}{}", error.message));
        assert!(!error.message.is_empty());
    }
}
