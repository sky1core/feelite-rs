// SPDX-License-Identifier: Apache-2.0
use feelite::{CompileOptions, Diagnostic, Environment, compile_with_options};

fn check(source: &str, options: CompileOptions<'_>, expected: &str, span: (usize, usize)) {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    let expect = |d: &Diagnostic| {
        assert_eq!(d.code.as_ref(), expected, "{source}: {d:?}");
        assert_eq!((d.span.start, d.span.end), span, "{source}: {d:?}");
        let prefix = &source[..span.0];
        assert_eq!(
            (d.span.line, d.span.column),
            (
                prefix.bytes().filter(|&b| b == b'\n').count() + 1,
                prefix.rsplit('\n').next().unwrap().chars().count() + 1
            ),
            "{source}: {d:?}"
        );
    };
    let raw = source.as_bytes();
    expect(&compile_with_options(raw, options).err().unwrap());
    expect(&env.compile_with_options(raw, options).err().unwrap());
}

// Standalone ranges are rejected at their source spans. Ranges in iteration are supported.
#[test]
fn unsupported_range_value_forms_report_the_opening_token() {
    for (source, start) in [
        ("]4..7]", 0),
        ("[1..2]", 0),
        ("2 in [1..3]", 5),
        ("(4..7)", 0),
    ] {
        check(
            source,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            (start, start + 1),
        );
    }
}

// Standalone ranges, standalone unary tests and string-literal definitions are unsupported.
#[test]
fn complete_exclusions_and_malformed_operands_share_the_expression_grammar() {
    for gap in ["", " ", "/*x*/", "\n  ", "/*é*/\n"] {
        let cases = [
            (format!("{{ok:[1..{gap}]}}"), '[', "SUBSET_UNSUPPORTED"),
            (format!("{{ok:(1..{gap})}}"), '(', "SUBSET_UNSUPPORTED"),
            (format!("{{ok:]1..(2 +{gap})]}}"), ']', "SUBSET_UNSUPPORTED"),
            (
                format!("for valid in ]1 +{gap}* 2..3] return 0"),
                ']',
                "SUBSET_UNSUPPORTED",
            ),
            (format!("{{ok:>{gap}}}"), '>', "SUBSET_UNSUPPORTED"),
            (format!("{{\"key\"{gap}}}"), '"', "SUBSET_UNSUPPORTED"),
            (format!("{{ok:[1..{gap}2]}}"), '[', "SUBSET_UNSUPPORTED"),
            (format!("{{ok:>{gap}1}}"), '>', "SUBSET_UNSUPPORTED"),
            (format!("{{\"key\"{gap}:1}}"), '"', "SUBSET_UNSUPPORTED"),
        ];
        for (source, marker, code) in cases {
            let start = if marker == '*' {
                source.find("* 2").unwrap()
            } else {
                source.find(marker).unwrap()
            };
            // The diagnostic span identifies the excluded opener or quoted key.
            check(
                &source,
                CompileOptions::default(),
                code,
                (start, start + if marker == '"' { 5 } else { 1 }),
            );
        }
    }
    for (source, start) in [
        ("{ok:]1..2[}", 4),
        ("[1..x[2][", 0),
        ("[1..[2][1]]", 0),
        ("[1..[2,3][", 0),
    ] {
        check(
            source,
            CompileOptions::default(),
            "SUBSET_UNSUPPORTED",
            (start, start + 1),
        );
    }
}
