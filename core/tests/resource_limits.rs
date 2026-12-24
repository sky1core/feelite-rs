// SPDX-License-Identifier: Apache-2.0

use feelite::{
    BindingError, CompileOptions, Environment, RuntimeFailure, Value, compile, compile_with_options,
};

// The regex stack limit refuses the operation.
#[test]
fn regex_stack_exhaustion_refuses_matches_without_a_value() {
    let source = format!(r#"matches("{}", "^(a)*$")"#, "a".repeat(60_000));
    assert!(matches!(
        compile(&source).unwrap().evaluate(),
        Err(RuntimeFailure::Diagnostic(error))
            if error.code == "RESOURCE_LIMIT" && error.operation.as_ref() == "matches"
    ));
}

// An oversized declaration set is rejected.
#[test]
fn oversized_declaration_set_is_rejected() {
    assert!(matches!(
        Environment::new((0..30_000).map(|i| format!("decl{i:064}"))),
        Err(BindingError::ResourceLimit)
    ));
}

#[test]
fn many_short_declarations_fit_and_can_be_used() {
    let environment = Environment::new((0..70_000).map(|i| format!("decl{i}"))).unwrap();
    assert!(
        environment
            .prepare_input([("decl69999", Value::Null)])
            .is_ok()
    );
}

#[test]
fn undeclared_prepared_input_name_is_checked_without_a_separate_byte_limit() {
    let environment = Environment::new(["x"]).unwrap();
    let name = format!("{}x", " ".repeat(2 << 20));
    assert!(matches!(
        environment.prepare_input([(name.as_str(), Value::Null)]),
        Err(BindingError::UndeclaredInput)
    ));
}

// Compilation rejects oversized source labels.
#[test]
fn oversized_source_label_is_rejected() {
    let label = "가".repeat(4096);
    assert!(matches!(
        compile_with_options(
            b"1",
            CompileOptions {
                source_id: label.as_bytes(),
            },
        ),
        Err(error) if error.code == "INVALID_OPTIONS"
    ));
}
