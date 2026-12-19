// SPDX-License-Identifier: Apache-2.0

use feelite::{BindingError, Environment, EvaluationOutcome, RuntimeFailure, Value};

fn text(outcome: Result<EvaluationOutcome, RuntimeFailure>) -> String {
    match outcome {
        Ok(EvaluationOutcome::Value(Value::Number(n))) => n.to_decimal_text().unwrap(),
        other => panic!("expected a number: {other:?}"),
    }
}

// Automatic scale outside 0..=38 is an option error; also preserve the exact environment
// binding at the prepared API boundary.
#[test]
fn scale_is_fixed_at_construction_and_shared_by_environment_compilation() {
    for invalid in [-1, 39] {
        assert!(matches!(
            Environment::from_declarations_with_automatic_rounding_scale([], invalid),
            Err(BindingError::InvalidOptions)
        ));
    }
    for (scale, answer) in [
        (0, "1"),
        (1, "0.7"),
        (19, "0.6666666666666666667"),
        (38, "0.66666666666666666666666666666666666667"),
    ] {
        let env = Environment::from_declarations_with_division(
            [],
            feelite::DivisionMode::DivRound,
            scale,
        )
        .unwrap()
        .with_host_functions(vec![])
        .unwrap();
        let program = env.compile("2/3").unwrap();
        assert_eq!(text(program.evaluate()), answer);
        let prepared = env.prepare_input([]).unwrap();
        assert_eq!(text(program.evaluate_prepared(&prepared)), answer);
        let other = Environment::from_declarations_with_division(
            [],
            feelite::DivisionMode::DivRound,
            scale,
        )
        .unwrap();
        let unrelated = other.prepare_input([]).unwrap();
        assert!(matches!(
            program.evaluate_prepared(&unrelated),
            Err(RuntimeFailure::EnvironmentMismatch)
        ));
    }
}

#[test]
fn default_entrypoints_use_scale_19_for_rounding_builtins() {
    let environment = Environment::new([] as [&str; 0]).unwrap();
    for (source, expected) in [
        ("divround(2,3)", "0.6666666666666666667"),
        ("mean([0,0,2])", "0.6666666666666666667"),
        // The exact root 2.5*10^-19 is 0 at scale 18 and unrounded at scale 20.
        (
            "sqrt(0.00000000000000000025*0.00000000000000000025)",
            "0.0000000000000000002",
        ),
    ] {
        let direct = feelite::compile(source).unwrap();
        assert_eq!(text(direct.evaluate()), expected, "compile: {source}");
        let declared = environment.compile(source).unwrap();
        assert_eq!(
            text(declared.evaluate()),
            expected,
            "Environment::new: {source}"
        );
    }
}

#[test]
fn sqrt_checks_the_radicand_producer_before_normalizing_the_root() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let m = "9".repeat(38);
    let source = format!("sqrt((({m}*{m})*10+16)*100) > 0");
    let result = env.compile(&source).unwrap().evaluate().unwrap();
    assert!(
        matches!(&result, EvaluationOutcome::NullWithError(d)
        if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "*"),
        "{result:?}"
    );
    let source = format!("sqrt({m}*{m}) = {m}");
    assert_eq!(
        env.compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .as_bool(),
        Some(true)
    );
}
