// SPDX-License-Identifier: Apache-2.0
use feelite::{
    CompileOptions, Diagnostic, Environment, EvaluationOutcome, PreparedEvaluationError, Value,
};

fn input(env: &Environment, flag: &str, x: &str) -> feelite::PreparedInput {
    let mut values = Vec::new();
    if flag != "-" {
        values.push(("flag", Value::Boolean(flag.parse().unwrap())));
    }
    if x != "-" {
        values.push(("x", Value::from(x.parse::<i64>().unwrap())));
    }
    env.prepare_input(values).unwrap()
}

fn run(
    env: &Environment,
    flag: &str,
    x: &str,
    source: &str,
) -> Result<Value, (&'static str, Box<Diagnostic>)> {
    let input = input(env, flag, x);
    let program = env.compile(source).map_err(|d| ("compile", Box::new(d)))?;
    program
        .evaluate_prepared_value(&input)
        .map_err(|err| match err {
            PreparedEvaluationError::Diagnostic(d) => ("evaluate", Box::new(d)),
            PreparedEvaluationError::EnvironmentMismatch => {
                panic!("same environment must accept prepared values")
            }
        })
}

fn result(value: Value) -> String {
    match value {
        Value::Number(n) => n.to_decimal_text(128).unwrap(),
        _ => panic!("non-numeric outcome in these arithmetic controls"),
    }
}

// Only the selected branch is evaluated and can produce arithmetic errors. Undefined names in
// either branch are rejected at compile time.
#[test]
fn selected_branch_only_and_binding_error_order() {
    let env = Environment::new(["flag", "x"]).unwrap();
    for (flag, x, source, expected) in [
        ("true", "41", "if flag then x+1 else 1/0", "42"),
        ("false", "41", "if flag then 1/0 else x+1", "42"),
        ("false", "-", "if flag then x else 42", "42"),
        ("true", "41", "if x then 1/0 else x+1", "42"),
        (
            "true",
            "41",
            "if flag then if x>40 then x+1 else 1/0 else 2/0",
            "42",
        ),
    ] {
        assert_eq!(
            result(run(&env, flag, x, source).unwrap()),
            expected,
            "{source}"
        );
    }
    let Err(("evaluate", d)) = run(&env, "-", "41", "if flag then x/0 else 1/0") else {
        panic!("absent condition must fail before either branch");
    };
    assert_eq!(
        (
            d.code.as_ref(),
            d.operation.as_ref(),
            d.span.start,
            d.span.end
        ),
        ("UNKNOWN_NAME", "flag", 3, 7)
    );
    let Err(("evaluate", d)) = run(&env, "true", "41", "if flag then 1/0 else x+1") else {
        panic!("selected runtime error must propagate");
    };
    assert_eq!(
        (
            d.code.as_ref(),
            d.operation.as_ref(),
            d.span.start,
            d.span.end
        ),
        ("DIVISION_BY_ZERO", "/", 13, 16)
    );
    assert!(
        matches!(run(&env, "false", "41", "if flag then ghost else x"), Err(("compile", d)) if d.code == "SUBSET_UNSUPPORTED")
    );
}

// If-then-else requires all three parts and evaluates only the selected branch. Compilation can
// reject excessive nesting.
#[test]
fn conditional_precedence_depth_and_delimiters() {
    let env = Environment::new(["flag", "x"]).unwrap();
    for source in [
        "(if flag then x else 1/0)+1",
        "{x:x+1,y:if flag then x else 1/0}.y",
    ] {
        assert_eq!(result(run(&env, "true", "41", source).unwrap()), "42");
    }
    let depth_limit = CompileOptions {
        max_depth: 16,
        ..Default::default()
    };
    let forms: [fn(usize) -> String; 2] = [
        |n| format!("{}1{}", "if true then ".repeat(n), " else 0".repeat(n)),
        |n| format!("{}1", "if false then 0 else ".repeat(n)),
    ];
    for conditional in forms {
        let fits = conditional(8);
        let program = env
            .compile_with_options(fits.as_bytes(), depth_limit)
            .unwrap();
        assert_eq!(result(program.evaluate_value().unwrap()), "1");
        let deep = conditional(32);
        let program = env.compile(&deep).unwrap();
        assert_eq!(result(program.evaluate_value().unwrap()), "1");
    }
    // Conditional nesting far over the configured depth has no Program.
    let too_deep = forms[0](130);
    assert!(matches!(
        env.compile_with_options(too_deep.as_bytes(), depth_limit),
        Err(d) if d.code == "COMPILE_LIMIT"
    ));
    for malformed in [
        "if flag else x then 1",
        "if flag then x",
        "if then x else 1",
    ] {
        assert!(
            matches!(run(&env, "true", "41", malformed), Err(("compile", d)) if d.code == "SYNTAX_ERROR"),
            "{malformed}"
        );
    }
}

// Input identity errors and unsupported exponents have distinct outcomes.
#[test]
fn observed_prepared_keeps_nonsemantic_failures_distinct() {
    let env = Environment::new(["flag", "x"]).unwrap();
    let foreign = Environment::new(["flag", "x"]).unwrap();
    let own = input(&env, "true", "41");
    let other = input(&foreign, "true", "41");
    let program = env.compile("if flag then 1/0 else x").unwrap();
    assert!(matches!(
        program.evaluate_prepared(&other),
        Err(feelite::RuntimeFailure::EnvironmentMismatch)
    ));
    let rejected = env.compile("if flag then 0**0 else x").unwrap();
    assert!(matches!(
        rejected.evaluate_prepared(&own),
        Ok(EvaluationOutcome::Invalid { error, warnings }) if error.code == "SUBSET_UNSUPPORTED" && warnings.is_empty()
    ));

    // The result [[true,true],[true,true]] has 7 items even when
    // both nested lists reference the same immutable value.
    let program = env
        .compile("if flag then {a:[true,true],b:[a,a]}.b else x")
        .unwrap();
    assert!(matches!(
        program.evaluate_prepared(&own),
        Ok(EvaluationOutcome::Value(value)) if value.to_json().unwrap() == b"[[true,true],[true,true]]"
    ));

    // Sharing does not discount repeated list occurrences. 300 × (400 + one list root) far
    // exceeds the configured item cap.
    let values = vec!["true"; 400].join(",");
    let references = vec!["a"; 300].join(",");
    let source = format!("if flag then {{a:[{values}],b:[{references}]}}.b else x");
    let limited = env.compile(&source).unwrap().evaluate_with_options(
        Some(&own),
        &feelite::EvaluationContext::new(),
        feelite::EvaluationOptions {
            max_items: 2_000,
            ..Default::default()
        },
    );
    assert!(
        matches!(limited, Err(feelite::RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT")
    );
}
