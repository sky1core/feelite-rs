// SPDX-License-Identifier: Apache-2.0

use feelite::{
    Environment, EvaluationContext, EvaluationOutcome, EvaluationStop, RuntimeFailure, Value,
    compile,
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
    for (source, count) in [("not([true])", 0), ("[-null,not([true])]", 1)] {
        let EvaluationOutcome::Invalid { warnings, error } = compile(source)?.evaluate()? else {
            panic!("expected FEEL subset rejection for {source}");
        };
        assert_eq!(error.code, "SUBSET_UNSUPPORTED");
        assert_eq!(warnings.len(), count);
        if count == 1 {
            assert_eq!(warnings[0].code, "NEGATING_NULL");
        }
    }
    let (context, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    assert!(matches!(
        program.evaluate_with_options(
            Some(&input),
            &context,
            feelite::EvaluationOptions::default()
        ),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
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
        Ok(HostCallReport {
            value: Value::Boolean(true),
            issues: vec![],
        })
    });
    let echo = HostFunction::new("echo", &["value"], |_, args| {
        assert_eq!(args.len(), 1);
        Ok(HostCallReport {
            value: args[0].clone(),
            issues: vec![],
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

// Cancellation and deadline expiry are distinct early stops.
#[test]
fn evaluation_stop_remains_a_typed_error() {
    use std::time::{Duration, Instant};

    let (cancelled, signal) = EvaluationContext::cancellable();
    signal.cancel();
    let expired = EvaluationContext::new().with_deadline(Instant::now() - Duration::from_secs(1));
    let program = compile("for x in 1..17 return x").unwrap();
    for (context, expected) in [
        (&cancelled, EvaluationStop::Cancelled),
        (&expired, EvaluationStop::DeadlineExceeded),
    ] {
        assert!(matches!(
            program.evaluate_with_options(None, context, Default::default()),
            Err(RuntimeFailure::Stopped(actual)) if actual == expected
        ));
    }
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
        assert_eq!(number.to_decimal_text(80).unwrap(), expected, "{source}");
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
                    .to_decimal_text(128)
                    .unwrap(),
                "5"
            );
        }
    });
}

#[test]
fn evaluation_stops_have_no_nested_error() {
    for stop in [EvaluationStop::Cancelled, EvaluationStop::DeadlineExceeded] {
        let error: &dyn std::error::Error = &stop;
        assert!(error.source().is_none());
    }
}
