// SPDX-License-Identifier: Apache-2.0

use feelite::{CompileOptions, Diagnostic, Environment, Program, compile, compile_with_options};

fn compile_diagnostics(source: &str) -> Vec<Diagnostic> {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    let raw = source.as_bytes();
    let options = CompileOptions::default();
    let rejected = |result: Result<Program, Diagnostic>| {
        result
            .err()
            .unwrap_or_else(|| panic!("{source:?} unexpectedly compiled"))
    };
    let mut diagnostics = vec![rejected(compile(source)), rejected(env.compile(source))];
    diagnostics.extend([
        rejected(compile_with_options(raw, options)),
        rejected(env.compile_with_options(raw, options)),
    ]);
    diagnostics
}

// Source functions are restricted to the outermost context. Function values cannot be used as operands.
#[test]
fn rejects_function_restrictions_at_the_witness() {
    for (source, needle) in [
        ("function(x) (x + 1", "function"),
        ("{nested: {f:function(x) x}}", "function"),
        ("{f:function(x) x}.f /**/", ".f"),
        ("{f:1,r:f(2)}.r", "f(2)"),
        ("{f:function(x) x, g:[f]}", "[f]"),
    ] {
        let witness = source.find(needle).unwrap();
        let (start, len) = match needle {
            ".f" | "[f]" => (witness + 1, 1),
            "f(2)" => (witness, 1),
            _ => (witness, needle.len()),
        };
        for actual in compile_diagnostics(source) {
            assert_eq!(actual.code, "SUBSET_UNSUPPORTED", "{source}");
            assert_eq!(
                (actual.span.start, actual.span.end),
                (start, start + len),
                "{source}"
            );
        }
    }
}

// A context used as an operand cannot contain source functions except in a direct projection.
#[test]
fn a_witnessed_outer_context_suffix_invalidates_its_declarations() {
    for source in [
        "{f:function(x) x, r:f(1)} + 1",
        "{f:function(x) x, r:{x:f(1)}}.r.x",
        "({f:function(x) x, r:f(1)})[1]",
    ] {
        let start = source.find("function").unwrap();
        for actual in compile_diagnostics(source) {
            assert_eq!(actual.code, "SUBSET_UNSUPPORTED", "{source}");
            assert_eq!(
                (actual.span.start, actual.span.end),
                (start, start + 8),
                "{source}"
            );
        }
    }
}

// Exponent notation is invalid even inside a function in a supported location.
#[test]
fn supported_function_location_still_checks_body_syntax() {
    let source = "{f:function(x) (x + 1e2)}";
    let start = source.find("1e2").unwrap();
    for actual in compile_diagnostics(source) {
        assert_eq!(actual.code, "SYNTAX_ERROR");
        assert_eq!((actual.span.start, actual.span.end), (start, start + 3));
    }
}

#[test]
fn supported_functions_in_outer_contexts_compile_and_call() {
    for source in [
        "{f:function(x) x+1, r:f(1)}.r",
        "(({f:function(x) x+1, r:f(1)}).r)",
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(128).unwrap(),
            "2"
        );
    }
    assert!(compile("{f:function(x) x+1, r:f(1)}").is_ok());
}
