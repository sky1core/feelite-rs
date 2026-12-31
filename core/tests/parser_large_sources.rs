// SPDX-License-Identifier: Apache-2.0

use feelite::{CompileOptions, compile, compile_with_options};

#[test]
fn a_diagnostic_names_the_builtin_without_the_comment_written_inside_it() {
    let source = format!("string /*{}*/ length(null)", "한".repeat(5_000));

    let value = compile_with_options(source.as_bytes(), CompileOptions::default())
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert!(value.is_null());

    let source = format!("string /*{}*/ length(1)", "한".repeat(5_000));
    let feelite::ValueEvaluationError::Diagnostic(error) =
        compile_with_options(source.as_bytes(), CompileOptions::default())
            .unwrap()
            .evaluate_value()
            .unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(error.code, "TYPE_MISMATCH");
    assert_eq!(error.operation.as_ref(), "string length");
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
    assert_eq!(
        result.to_json(usize::MAX).unwrap(),
        count.to_string().as_bytes(),
    );

    let deep = b"abs(abs(abs(1)))";
    let value = compile_with_options(deep, CompileOptions::default())
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"1");
}

#[test]
fn wide_source_list_compiles_and_counts_its_values() {
    let count = 17_000;
    let source = format!("count([{}])", vec!["1"; count].join(","));
    let result = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(result.to_json(usize::MAX).unwrap(), b"17000");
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
    assert_eq!(result.to_json(usize::MAX).unwrap(), b"42");
}
