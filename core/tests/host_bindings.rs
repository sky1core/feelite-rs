// SPDX-License-Identifier: Apache-2.0
use feelite::{BindingError, Environment, Value, ValueEvaluationError, compile};

fn text(value: Value) -> String {
    match value {
        Value::Number(number) => number.to_decimal_text().unwrap(),
        _ => panic!("expected numeric value"),
    }
}

#[test]
fn prepared_input_checks_each_value_separately() {
    let env = Environment::new(["x", "y"]).unwrap();
    let block = Value::new_string(&vec![b'a'; 48_000]).unwrap();
    let list = Value::new_list(vec![block; 12]).unwrap();
    let input = env
        .prepare_input([("x", list.clone()), ("y", list)])
        .unwrap();
    let result = env
        .compile("count(x)+count(y)")
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    assert_eq!(text(result), "24");
    assert!(matches!(
        env.compile("concatenate(x,y)").unwrap().evaluate_prepared(&input),
        Err(feelite::RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"
    ));
}

#[test]
fn declared_slots_resolve_through_prior_context_entries() {
    let environment = Environment::new(["x", "record"]).unwrap();
    let record = compile("{amount: 10}").unwrap().evaluate_value().unwrap();
    let input = environment
        .prepare_input([("record", record), ("x", Value::from(10_i64))])
        .unwrap();
    let program = environment
        .compile("{x: x+1, y: x}.y + record.amount")
        .unwrap();
    assert_eq!(text(program.evaluate_prepared_value(&input).unwrap()), "21");
}

// A missing definition is rejected at compile time. A declared but unbound slot reports UNKNOWN_NAME.
#[test]
fn undeclared_and_declared_but_absent_fail_at_different_boundaries() {
    assert!(matches!(compile("0 + x"), Err(e) if e.code == "SUBSET_UNSUPPORTED"));
    let environment = Environment::new(["x"]).unwrap();
    let program = environment.compile("0 + x").unwrap();
    let empty = environment.prepare_input([]).unwrap();
    let Err(ValueEvaluationError::Diagnostic(error)) = program.evaluate_prepared_value(&empty)
    else {
        panic!("declared absent value must fail");
    };
    assert_eq!(error.code.as_ref(), "UNKNOWN_NAME");
    assert_eq!(error.operation.as_ref(), "x");
    assert_eq!(
        (error.span.start, error.span.end, error.span.column),
        (4, 5, 5)
    );
    assert!(
        matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(d)) if d==error)
    );

    let zero = environment
        .prepare_input([("x", Value::from(0_i64))])
        .unwrap();
    assert_eq!(text(program.evaluate_prepared_value(&zero).unwrap()), "0");
    let explicit_false = environment
        .prepare_input([("x", Value::Boolean(false))])
        .unwrap();
    let read = environment.compile("x").unwrap();
    assert!(matches!(
        read.evaluate_prepared_value(&explicit_false),
        Ok(Value::Boolean(false))
    ));
}

// Prepared input requires the same environment identity; 1/0 is a numeric error.
#[test]
fn prepared_input_is_bound_to_the_exact_environment() {
    let environment = Environment::new(["x"]).unwrap();
    let equal_but_distinct = Environment::new(["x"]).unwrap();
    let own = environment
        .clone()
        .prepare_input([("x", Value::from(1_i64))])
        .unwrap();
    let foreign = equal_but_distinct
        .prepare_input([("x", Value::from(1_i64))])
        .unwrap();
    let program = environment.compile("x").unwrap();
    assert_eq!(text(program.evaluate_prepared_value(&own).unwrap()), "1");
    let foreign_empty = equal_but_distinct.prepare_input([]).unwrap();
    assert!(matches!(
        program.evaluate_prepared_value(&foreign_empty),
        Err(ValueEvaluationError::Runtime(
            feelite::RuntimeFailure::EnvironmentMismatch
        ))
    ));
    assert!(matches!(
        program.evaluate_prepared_value(&foreign),
        Err(ValueEvaluationError::Runtime(
            feelite::RuntimeFailure::EnvironmentMismatch
        ))
    ));
    let program = environment.compile("1/0").unwrap();
    // A foreign input is rejected without running the faulty expression.
    assert!(matches!(
        program.evaluate_prepared_value(&foreign),
        Err(ValueEvaluationError::Runtime(
            feelite::RuntimeFailure::EnvironmentMismatch
        ))
    ));
    assert!(
        matches!(program.evaluate_prepared_value(&own), Err(ValueEvaluationError::Diagnostic(e)) if e.code == "DIVISION_BY_ZERO")
    );
}

// Invalid declaration names are rejected. Duplicate declarations, duplicate inputs and undeclared bindings retain their typed errors.
#[test]
fn rejects_invalid_declarations_and_undeclared_or_duplicate_input() {
    assert!(Environment::new(["한글"]).is_ok());
    for name in ["item", "sum", "false", "two words", "한 글"] {
        assert!(matches!(
            Environment::new([name]),
            Err(BindingError::InvalidDeclaration)
        ));
    }
    assert!(matches!(
        Environment::new(["x", "x"]),
        Err(BindingError::DuplicateDeclaration)
    ));
    for name in [" x ", "/* comment */x"] {
        assert!(matches!(
            Environment::new(["x", name]),
            Err(BindingError::InvalidDeclaration)
        ));
    }
    let environment = Environment::new(["x"]).unwrap();
    assert!(matches!(
        environment.prepare_input([("y", Value::Boolean(false))]),
        Err(BindingError::UndeclaredInput)
    ));
    assert!(matches!(
        environment.prepare_input([("x", Value::Boolean(false)), ("x", Value::Boolean(true))]),
        Err(BindingError::DuplicateInput)
    ));
}

#[test]
fn input_shape_checks_use_exact_declaration_names() {
    use feelite::{Declaration, Shape};

    let env = Environment::from_declarations([
        Declaration::new("a", Shape::number()),
        Declaration::new("z", Shape::any()),
    ])
    .unwrap();
    for name in [
        "  z",
        " z",
        " /* comment */ z ",
        "z//c",
        " a ",
        "/* c */a",
        "a//c",
    ] {
        assert!(
            matches!(
                env.prepare_input([(name, Value::Boolean(true))]),
                Err(BindingError::UndeclaredInput)
            ),
            "{name}"
        );
    }
    let mut bindings = [("z", Value::Null), ("a", Value::Boolean(true))];
    for _ in 0..2 {
        bindings.reverse();
        assert!(matches!(
            env.prepare_input(bindings.clone()),
            Err(BindingError::InvalidValue)
        ));
    }

    assert!(matches!(
        env.prepare_input([
            ("z", Value::Null),
            ("z", Value::Null),
            ("a", Value::from(2))
        ]),
        Err(BindingError::DuplicateInput)
    ));
    let input = env
        .prepare_input([("z", Value::Null), ("a", Value::from(2))])
        .unwrap();
    assert_eq!(
        text(
            env.compile(" /* comment */ a // c")
                .unwrap()
                .evaluate_prepared_value(&input)
                .unwrap()
        ),
        "2"
    );
}

// Context shape field names must be raw identifiers. FEEL keywords are reserved in field
// position. Builtin names are allowed.
#[test]
fn context_shape_fields_do_not_accept_selector_trivia() {
    use feelite::Shape;

    for name in [" a ", "a /* comment */", "a b", "true"] {
        assert!(
            matches!(
                Shape::context([(name, Shape::number())], []),
                Err(BindingError::InvalidDeclaration)
            ),
            "{name}"
        );
        assert!(
            matches!(
                Shape::context([("a", Shape::number())], [(name, Shape::number())]),
                Err(BindingError::InvalidDeclaration)
            ),
            "{name}"
        );
    }
    assert!(Shape::context([("a", Shape::number()), ("count", Shape::number())], []).is_ok());
}

// Each nested list must match its declared element shape, including its leaves. Construction
// checks the value-depth limit before retaining a new enclosing row.
#[test]
fn deeply_nested_host_shape_is_checked_at_the_public_input_boundary() {
    use feelite::{Declaration, Shape};

    let mut expected = Shape::number();
    let mut valid = Value::from(7);
    let mut invalid = Value::Boolean(true);
    for _ in 0..128 {
        expected = Shape::list(expected).unwrap();
        valid = Value::new_list(vec![valid]).unwrap();
        invalid = Value::new_list(vec![invalid]).unwrap();
    }

    let environment =
        Environment::from_declarations([Declaration::new("x", expected.clone())]).unwrap();
    assert!(matches!(
        environment.prepare_input([("x", invalid)]),
        Err(BindingError::InvalidValue)
    ));
    assert!(matches!(
        environment.prepare_input([("/*trivia*/ x", valid.clone())]),
        Err(BindingError::UndeclaredInput)
    ));
    assert!(environment.prepare_input([("x", valid)]).is_ok());
    assert_eq!(
        (0..1024).try_fold(expected, |element, _| Shape::list(element)),
        Err(BindingError::ResourceLimit)
    );
    assert!(matches!(
        (0..1024).try_fold(Value::Null, |value, _| Value::new_list(vec![value])),
        Err(feelite::ValueBuildError::ResourceLimit)
    ));
}

// Key order does not matter, all required keys must exist, and absent optional keys are valid.
// Shared ASCII prefixes do not change key identity.
#[test]
fn host_shape_field_lookup_does_not_confuse_long_common_prefixes() {
    use feelite::{Declaration, Shape};
    let prefix = "x".repeat(600);
    let name = |index| format!("{prefix}{index:04}");
    let required = [(name(0), Shape::boolean()), (name(999), Shape::number())];
    let optional = (1..999).map(|i| (name(i), Shape::string()));
    let shape = Shape::context(required, optional).unwrap();
    let env = Environment::from_declarations([Declaration::new("x", shape)]).unwrap();
    let row = |index, value| feelite::Entry {
        name: name(index).into(),
        value,
    };
    let good = Value::new_context(vec![
        row(999, Value::from(8)),
        row(2, Value::Null),
        row(0, Value::Boolean(false)),
    ])
    .unwrap();
    let missing =
        Value::new_context(vec![row(998, Value::Null), row(0, Value::Boolean(false))]).unwrap();
    assert!(env.prepare_input([("x", good)]).is_ok());
    assert!(matches!(
        env.prepare_input([("x", missing)]),
        Err(BindingError::InvalidValue)
    ));
}

// Excessive field counts refuse a context shape.
#[test]
fn excessive_field_count_is_rejected_for_context_shapes() {
    use feelite::Shape;

    let required = (0..45_000).map(|i| (format!("field{i}"), Shape::any()));
    let optional = (45_000..90_000).map(|i| (format!("field{i}"), Shape::any()));
    assert!(matches!(
        Shape::context(required, optional),
        Err(BindingError::ResourceLimit)
    ));
}

// The current declaration determines the input shape.
#[test]
fn repeated_preparation_checks_the_current_declared_shape() {
    use feelite::{Declaration, Shape};

    let value = Value::new_list(vec![Value::new_string(b"not a number").unwrap()]).unwrap();
    let unrestricted = Environment::new(["x"]).unwrap();
    let numeric = Environment::from_declarations([Declaration::new(
        "x",
        Shape::list(Shape::number()).unwrap(),
    )])
    .unwrap();
    for _ in 0..2 {
        unrestricted.prepare_input([("x", value.clone())]).unwrap();
    }
    assert!(matches!(
        numeric.prepare_input([("x", value)]),
        Err(BindingError::InvalidValue)
    ));
}
