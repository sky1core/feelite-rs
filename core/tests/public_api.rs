// SPDX-License-Identifier: Apache-2.0

use feelite::{
    Environment, EvaluationContext, EvaluationOutcome, RuntimeFailure, SourceRef, Value, compile,
};

// Prepared and plain expressions share division and list-domain diagnostics
// and check cancellation at the evaluator boundary.
#[test]
fn uses_the_same_product_api_for_prepared_and_plain_expressions()
-> Result<(), Box<dyn std::error::Error>> {
    let env = Environment::new(["price"])?;
    let program = env.compile("if price > 10 then [price, 10] else []")?;
    let input = env.prepare_input([("price", Value::from(15))])?;
    let EvaluationOutcome::Value(value) = program.evaluate_prepared(&input)? else {
        panic!("expected a list without diagnostics");
    };
    assert_eq!(value.as_list().unwrap().len(), 2);

    assert!(matches!(
        compile("null")?.evaluate()?,
        EvaluationOutcome::Value(Value::Null)
    ));
    assert!(matches!(
        compile("1/0")?.evaluate()?,
        EvaluationOutcome::NullWithError(d) if d.code == "DIVISION_BY_ZERO"
    ));
    assert!(matches!(
        compile("-null")?.evaluate()?,
        EvaluationOutcome::Value(Value::Null)
    ));
    for source in ["not([true])", "[-null,not([true])]"] {
        let EvaluationOutcome::Invalid { warnings, error } = compile(source)?.evaluate()? else {
            panic!("expected FEEL subset rejection for {source}");
        };
        assert_eq!(error.code, "SUBSET_UNSUPPORTED");
        assert!(warnings.is_empty());
    }
    let (context, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    assert!(matches!(
        program.evaluate_with_context(Some(&input), &context),
        Err(RuntimeFailure::Cancelled)
    ));
    Ok(())
}

#[test]
fn list_debug_shows_shape_without_elements() {
    let list = Value::new_list(vec![
        Value::new_string(b"unrendered child one").unwrap(),
        Value::new_string(b"unrendered child two").unwrap(),
    ])
    .unwrap();
    assert_eq!(format!("{list:?}"), "List(Collection { len: 2, depth: 2 })");
}

#[test]
fn prepared_values_do_not_depend_on_shared_allocations() {
    use feelite::{Environment, Value};

    fn value() -> Value {
        Value::new_list(vec![
            Value::new_number("123.4500").unwrap(),
            Value::new_string(b"owner probe").unwrap(),
        ])
        .unwrap()
    }

    let env = Environment::new(["left", "rght"]).unwrap();
    let original = value();

    let program = env.compile("[left,rght]").unwrap();
    let result = |input| {
        program
            .evaluate_prepared_value(input)
            .unwrap()
            .to_json()
            .unwrap()
    };
    let shared_input = env
        .prepare_input([("left", original.clone()), ("rght", original)])
        .unwrap();
    let distinct_input = env
        .prepare_input([("left", value()), ("rght", value())])
        .unwrap();
    let expected = br#"[[123.45,"owner probe"],[123.45,"owner probe"]]"#;
    assert_eq!(result(&shared_input), expected);
    assert_eq!(result(&distinct_input), expected);
}

#[test]
fn host_constructor_accepts_empty_and_populated_name_slices() {
    use feelite::{Environment, HostCallReport, HostFunction, Value};

    let ping = HostFunction::new("ping", &[], |_, args| {
        assert!(args.is_empty());
        Ok(HostCallReport::Success {
            value: Value::Boolean(true),
            warnings: vec![],
        })
    });
    let echo = HostFunction::new("echo", &["value"], |_, args| {
        assert_eq!(args.len(), 1);
        Ok(HostCallReport::Success {
            value: args[0].clone(),
            warnings: vec![],
        })
    });
    let environment = Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![ping, echo])
        .unwrap();
    for (source, expected) in [("ping()", true), ("echo(false)", false)] {
        let value = environment
            .compile(source)
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(value.as_bool(), Some(expected));
    }
}

#[test]
fn evaluation_stop_remains_a_typed_error() {
    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    let program = compile("for x in 1..17 return x").unwrap();
    assert!(matches!(
        program.evaluate_with_context(None, &cancelled),
        Err(RuntimeFailure::Cancelled)
    ));
}

#[test]
fn overwide_power_padding_does_not_escape_into_storage() {
    for (source, expected) in [
        ("2.00**100", (1u128 << 100).to_string()),
        ("round half up(2.00**100, 8)", (1u128 << 100).to_string()),
        ("2.0000**10", (1u128 << 10).to_string()),
    ] {
        let value = feelite::compile(source).unwrap().evaluate_value().unwrap();
        let number = value.as_number().unwrap();
        assert_eq!(number.to_decimal_text().unwrap(), expected, "{source}");
    }
}

#[test]
fn immutable_program_and_prepared_input_can_be_shared_between_threads() {
    let environment = Environment::new(["value"]).unwrap();
    let program = environment.compile("value + 2").unwrap();
    let input = environment
        .prepare_input([("value", Value::from(3))])
        .unwrap();
    std::thread::scope(|scope| {
        let workers = std::array::from_fn::<_, 2, _>(|_| {
            scope.spawn(|| program.evaluate_prepared_value(&input).unwrap())
        });
        for worker in workers {
            assert_eq!(
                worker
                    .join()
                    .unwrap()
                    .as_number()
                    .unwrap()
                    .to_decimal_text()
                    .unwrap(),
                "5"
            );
        }
    });
}

#[test]
fn evaluation_stops_have_no_nested_error() {
    let error: &dyn std::error::Error = &RuntimeFailure::Cancelled;
    assert!(error.source().is_none());
}

#[test]
fn errors_state_their_reason_and_expose_the_error_they_wrap() {
    use feelite::{
        BindingError, HostRegistrationError, JsonError, NumberFormatError, ValueBuildError,
        ValueEvaluationError,
    };
    use std::error::Error;

    fn row(error: &dyn Error) -> (String, Option<String>) {
        (error.to_string(), error.source().map(ToString::to_string))
    }
    let plain = |text: &str| (text.to_owned(), None);

    let overflow = Value::new_number("99999999999999999999999999999999999999.9").unwrap_err();
    let ValueBuildError::InvalidNumber(number) = &overflow else {
        panic!("expected a number diagnostic");
    };
    let number = number.to_string();
    let wrapped = |text: String| (text, Some(number.clone()));
    assert_eq!(row(&overflow), wrapped(number.clone()));
    for (error, text) in [
        (ValueBuildError::InvalidValue, "invalid FEEL value"),
        (
            ValueBuildError::DuplicateContextKey,
            "duplicate FEEL context key",
        ),
        (
            ValueBuildError::ResourceLimit,
            "FEEL value resource limit exceeded",
        ),
    ] {
        assert_eq!(row(&error), plain(text));
    }

    let json = Value::from_json(b"99999999999999999999999999999999999999.9").unwrap_err();
    assert_eq!(row(&json), wrapped(number.clone()));
    for (error, text) in [
        (
            JsonError::ResourceLimit,
            "FEEL JSON resource limit exceeded",
        ),
        (JsonError::InvalidValue, "invalid FEEL JSON value"),
        (
            JsonError::InvalidContextKey,
            "invalid FEEL JSON context key",
        ),
        (JsonError::Malformed, "malformed FEEL JSON"),
        (JsonError::DuplicateJsonKey, "duplicate JSON object key"),
        (
            JsonError::DuplicateContextKey,
            "duplicate FEEL JSON context key",
        ),
        (JsonError::Trailing, "trailing data after FEEL JSON value"),
        (JsonError::UnsupportedType, "unsupported FEEL JSON type"),
    ] {
        assert_eq!(row(&error), plain(text));
    }

    for (error, text) in [
        (
            BindingError::InvalidOptions,
            "invalid FEEL environment options",
        ),
        (BindingError::InvalidDeclaration, "invalid FEEL declaration"),
        (BindingError::InvalidValue, "invalid FEEL input value"),
        (
            BindingError::DuplicateDeclaration,
            "duplicate FEEL declaration",
        ),
        (BindingError::UndeclaredInput, "undeclared FEEL input"),
        (BindingError::DuplicateInput, "duplicate FEEL input"),
        (
            BindingError::ResourceLimit,
            "FEEL input resource limit exceeded",
        ),
    ] {
        assert_eq!(row(&error), plain(text));
    }
    for (error, text) in [
        (
            HostRegistrationError::InvalidFunctionName,
            "invalid FEEL host function name",
        ),
        (
            HostRegistrationError::InvalidParameterName,
            "invalid FEEL host parameter name",
        ),
        (
            HostRegistrationError::ReservedFunctionName,
            "reserved FEEL host function name",
        ),
        (
            HostRegistrationError::ReservedParameterName,
            "reserved FEEL host parameter name",
        ),
        (
            HostRegistrationError::DuplicateParameter,
            "duplicate FEEL host parameter",
        ),
        (
            HostRegistrationError::DuplicateFunction,
            "duplicate FEEL host function",
        ),
        (
            HostRegistrationError::ResourceLimit,
            "FEEL host registration resource limit exceeded",
        ),
    ] {
        assert_eq!(row(&error), plain(text));
    }

    for (error, text) in [
        (
            NumberFormatError::Overflow,
            "the numeric value is outside the supported range",
        ),
        (
            NumberFormatError::FractionalPrecision,
            "FEEL number exceeds supported fractional precision",
        ),
        (
            NumberFormatError::Precision,
            "FEEL number exceeds supported significant precision",
        ),
    ] {
        assert_eq!(row(&error), plain(text));
    }

    let stop = compile("count(1)").unwrap().evaluate_value().unwrap_err();
    let ValueEvaluationError::Diagnostic(diagnostic) = &stop else {
        panic!("expected a diagnostic");
    };
    let diagnostic = diagnostic.clone();
    assert_eq!(
        row(&stop),
        (diagnostic.to_string(), Some(diagnostic.to_string()))
    );
    let runtime = RuntimeFailure::Diagnostic(diagnostic.clone());
    assert_eq!(
        row(&runtime),
        (diagnostic.to_string(), Some(diagnostic.to_string()))
    );
    for (error, expected) in [
        (
            RuntimeFailure::EnvironmentMismatch,
            plain("prepared input belongs to another environment"),
        ),
        (
            RuntimeFailure::Cancelled,
            plain("FEEL evaluation cancelled"),
        ),
        (
            RuntimeFailure::HostPanic,
            plain("FEEL host callback panicked"),
        ),
        (
            RuntimeFailure::HostError(std::io::Error::other("no route").into()),
            (
                "FEEL host callback failed: no route".to_owned(),
                Some("no route".to_owned()),
            ),
        ),
        (
            RuntimeFailure::HostInvalidValue(BindingError::InvalidValue),
            (
                "invalid FEEL host return value: invalid FEEL input value".to_owned(),
                Some("invalid FEEL input value".to_owned()),
            ),
        ),
    ] {
        assert_eq!(row(&error), expected);
    }
    let cancelled = ValueEvaluationError::Runtime(RuntimeFailure::Cancelled);
    assert_eq!(
        row(&cancelled),
        (
            "FEEL evaluation cancelled".to_owned(),
            Some("FEEL evaluation cancelled".to_owned())
        )
    );
}

#[test]
fn source_references_are_equal_only_for_the_same_compilation() {
    let first = compile("1").unwrap();
    let again = compile("1").unwrap();
    assert_eq!(first.source_ref(), first.source_ref());
    assert_ne!(first.source_ref(), again.source_ref());

    let none = SourceRef::default();
    assert_eq!(none, SourceRef::default());
    assert_ne!(none, first.source_ref());
    assert_eq!((none.text(), none.source_id()), ("", ""));
}
