// SPDX-License-Identifier: Apache-2.0

use feelite::{CompileOptions, compile, compile_with_options};

#[test]
fn compiler_preserves_raw_multiword_diagnostic_spelling() {
    let trivia = format!("/*{}*/", "한".repeat(5_000));
    let spelling = format!("string {trivia} length");
    let source = format!("{spelling}(null)");

    // FEEL Table 75 (string length): null is not a nonnull string argument.
    let feelite::ValueEvaluationError::Diagnostic(error) =
        compile_with_options(source.as_bytes(), CompileOptions::default())
            .unwrap()
            .evaluate_value()
            .unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(error.code, "INVALID_ARGUMENT");
    assert_eq!(error.operation.as_ref(), spelling);
}

#[test]
fn wide_and_deep_argument_frames_preserve_builtin_results() {
    let count = 1_000;
    let args = vec!["1"; count].join(",");
    let source = format!("sum({args})");
    let result = compile_with_options(source.as_bytes(), CompileOptions::default())
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(result.to_json().unwrap(), count.to_string().as_bytes(),);

    let deep = b"abs(abs(abs(1)))";
    let value = compile_with_options(deep, CompileOptions::default())
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json().unwrap(), b"1");
}

#[test]
fn wide_source_list_compiles_and_counts_its_values() {
    let count = 17_000;
    let source = format!("count([{}])", vec!["1"; count].join(","));
    let result = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(result.to_json().unwrap(), b"17000");
}

#[test]
fn wide_context_resolves_earlier_entries_and_the_last_member() {
    use std::fmt::Write;
    let mut source = String::from("{k0000:42");
    for i in 1..5_000 {
        write!(&mut source, ",k{i:04}:k{:04}", i - 1).unwrap();
    }
    source.push_str("}.k4999");
    let result = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(result.to_json().unwrap(), b"42");
}
