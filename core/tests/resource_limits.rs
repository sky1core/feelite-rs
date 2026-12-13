// SPDX-License-Identifier: Apache-2.0

use feelite::{
    BindingError, CompileOptions, Environment, HostCallReport, HostFunction, HostRegistrationError,
    RuntimeFailure, Value, compile, compile_with_options,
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

// Oversized host declarations and registrations are rejected.
#[test]
fn oversized_declaration_set_is_rejected() {
    assert!(matches!(
        Environment::new((0..90_000).map(|i| format!("decl{i}"))),
        Err(BindingError::ResourceLimit)
    ));
}

#[test]
fn oversized_host_function_registration_is_rejected() {
    let environment = Environment::new([] as [&str; 0]).unwrap();
    let functions = (0..90_000)
        .map(|i| {
            HostFunction::new(format!("host{i}"), &[], |_, _| {
                Ok(HostCallReport {
                    value: Value::Null,
                    issues: Vec::new(),
                })
            })
        })
        .collect();
    assert!(matches!(
        environment.with_host_functions(functions),
        Err(HostRegistrationError::ResourceLimit)
    ));
}

// Prepared-input names have a fixed size limit.
#[test]
fn oversized_prepared_input_name_is_rejected() {
    let environment = Environment::new(["x"]).unwrap();
    let name = format!("{}x", " ".repeat(2 << 20));
    assert!(matches!(
        environment.prepare_input([(name.as_str(), Value::Null)]),
        Err(BindingError::ResourceLimit)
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
                ..Default::default()
            },
        ),
        Err(error) if error.code == "INVALID_OPTIONS"
    ));
}
