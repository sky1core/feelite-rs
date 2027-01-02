// SPDX-License-Identifier: Apache-2.0
use super::*;

fn function(name: &str, parameters: &[&str]) -> HostFunction {
    HostFunction::new(name, parameters, |_, values| {
        Ok(HostCallReport::Success {
            value: values.first().cloned().unwrap_or(Value::Null),
            warnings: Vec::new(),
        })
    })
}

#[test]
fn registration_preserves_callback_behavior_and_arity_without_invoking_it() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let calls = Arc::new(AtomicUsize::new(0));
    let observed = Arc::clone(&calls);
    let first = HostFunction::new("zed", &["value", "fallback"], move |_, values| {
        observed.fetch_add(1, Ordering::SeqCst);
        Ok(HostCallReport::Success {
            value: values[1].clone(),
            warnings: Vec::new(),
        })
    });
    let registered = register(&[], vec![first, function("alpha", &[])]).unwrap();
    assert_eq!(
        registered
            .iter()
            .map(|f| (f.name.as_ref(), f.parameters.len()))
            .collect::<Vec<_>>(),
        [("alpha", 0), ("zed", 2)]
    );
    assert_eq!(calls.load(Ordering::SeqCst), 0);
    let report = (registered[1].callback)(
        &EvaluationContext::default(),
        &[Value::Boolean(false), Value::Boolean(true)],
    )
    .unwrap();
    let HostCallReport::Success { value, warnings } = report else {
        panic!("expected a successful callback")
    };
    assert_eq!(value.as_bool(), Some(true));
    assert!(warnings.is_empty());
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

#[test]
fn registration_rejects_collisions_and_duplicate_formals() {
    assert_eq!(
        register(&[], vec![function("relay", &[]), function("relay", &[])]).err(),
        Some(HostRegistrationError::DuplicateFunction)
    );
    assert_eq!(
        register(&[Arc::from("relay")], vec![function("relay", &[])]).err(),
        Some(HostRegistrationError::DuplicateFunction)
    );
    assert_eq!(
        register(&[], vec![function("relay", &["value", "value"])]).err(),
        Some(HostRegistrationError::DuplicateParameter)
    );
}

#[test]
fn host_function_accepts_names_and_a_required_callback() {
    let HostFunction {
        name,
        parameters,
        invoke,
    } = function("relay", &["x", "y"]);
    assert_eq!(name, "relay");
    assert_eq!(parameters, ["x", "y"]);
    let _: Arc<HostCallback> = invoke;
}

#[test]
fn callback_reserved_names_follow_the_subset_contract() {
    assert!(register(&[], vec![function("item", &[])]).is_ok());
    assert!(register(&[], vec![function("relay", &["item"])]).is_ok());
    for name in [
        "and",
        "or",
        "if",
        "then",
        "else",
        "for",
        "in",
        "return",
        "some",
        "every",
        "satisfies",
        "instance",
        "of",
        "function",
        "external",
        "between",
        "true",
        "false",
        "null",
        "partial",
        "abs",
        "count",
        "string",
        "number",
        "not",
        "date",
        "range",
        "div",
        "divround",
    ] {
        assert_eq!(
            register(&[], vec![function(name, &[])]).err(),
            Some(HostRegistrationError::ReservedFunctionName),
            "{name}"
        );
        assert_eq!(
            register(&[], vec![function("relay", &[name])]).err(),
            Some(HostRegistrationError::ReservedParameterName),
            "{name}"
        );
    }
}

// Host registration rejects an oversized aggregate of valid identifiers
// and rejects invalid identifier syntax independently.
#[test]
fn registration_bounds_actual_name_bytes_and_reports_unparsable_names() {
    let name = "a".repeat(MAX_HOST_BYTES / 8);
    assert!(register(&[], vec![function(&name, &["x"])]).is_ok());
    let parameters = ['p', 'q', 'r'].map(|c| c.to_string().repeat(MAX_HOST_BYTES * 3 / 4));
    let keys = parameters.each_ref().map(String::as_str);
    assert_eq!(
        register(&[], vec![function(&name, &keys)]).err(),
        Some(HostRegistrationError::ResourceLimit)
    );
    assert!(matches!(
        register(&[], vec![function("!", &[])]).err(),
        Some(HostRegistrationError::InvalidFunctionName)
    ));
}

// names supplied by registration must be accepted raw
// identifiers, not normalized from selectors.
#[test]
fn callback_names_are_raw_identifiers() {
    assert!(register(&[], vec![function("호출", &["인자"])]).is_ok());
    assert!(register(&[], vec![function("relay", &["호출"])]).is_ok());
    for name in [
        "",
        " relay ",
        "/* comment */relay",
        "relay other",
        "호 출",
        "1a",
        "a-b",
        "e\u{301}",
        "string length",
        "get value",
        "date and time",
    ] {
        assert_eq!(
            register(&[], vec![function(name, &[])]).err(),
            Some(HostRegistrationError::InvalidFunctionName)
        );
        assert_eq!(
            register(&[], vec![function("relay", &[name])]).err(),
            Some(HostRegistrationError::InvalidParameterName)
        );
    }
}

#[test]
fn registration_distinguishes_invalid_parameter_and_function_names() {
    assert_eq!(
        register(&[], vec![function("relay", &["value", " value "])]).err(),
        Some(HostRegistrationError::InvalidParameterName),
    );
    assert!(matches!(
        register(&[], vec![function("relay", &["value", "!"])]).err(),
        Some(HostRegistrationError::InvalidParameterName),
    ));
    assert_eq!(
        register(
            &[],
            vec![function("relay", &[]), function(" relay ", &["value"])]
        )
        .err(),
        Some(HostRegistrationError::InvalidFunctionName),
    );
}
