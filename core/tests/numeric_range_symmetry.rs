// SPDX-License-Identifier: Apache-2.0
use feelite::{
    Diagnostic, Environment, EvaluationOutcome, JsonError, Value, ValueBuildError, compile,
};

fn boundaries() -> (String, String) {
    (format!("0.{}1", "0".repeat(37)), "9".repeat(38))
}

fn public_result(expression: &str) -> String {
    let (lo, hi) = boundaries();
    format!("{{lo:{lo},hi:{hi},answer:{expression}}}.answer")
}

fn semantic_range(source: &str) -> Diagnostic {
    let program = compile(source).unwrap();
    let outcome = program.evaluate();
    let Ok(EvaluationOutcome::NullWithError(diagnostic)) = outcome else {
        panic!("{source}: {outcome:?}");
    };
    assert!(
        matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(strict)) if strict == diagnostic),
        "Strict must retain the same diagnostic: {source}"
    );
    diagnostic
}

// Both final magnitude violations produce NUMBER_OVERFLOW without rounding to zero.
#[test]
fn exact_public_range_errors_are_symmetric_in_value_and_channel() {
    // These exact nonzero results are outside the public range in opposite directions.
    for (small, large, operation) in [
        ("lo*0.1", "hi*2", "."),
        ("lo/10", "hi/0.1", "."),
        ("div(lo,10)", "div(hi,0.1)", "."),
        ("sum([lo*0.1,0])", "sum([hi,hi])", "."),
        ("product([lo,0.1])", "product([hi,2])", "."),
        ("modulo(lo*0.1,lo)", "modulo(hi*2,hi*3)", "."),
        ("string(lo*0.1)", "string(hi*2)", "string"),
    ] {
        for expression in [small, large] {
            let error = semantic_range(&public_result(expression));
            assert_eq!(error.code, "NUMBER_OVERFLOW", "{expression}");
            assert_eq!(error.operation.as_ref(), operation, "{expression}");
            assert_eq!(
                error.cause.as_ref(),
                "DMN-1.6/numeric-semantics",
                "{expression}"
            );
            assert!(error.message.contains("range"), "{expression}: {error:?}");
            let opposite = if expression == small {
                ["larger", "too large", "above"]
            } else {
                ["smaller", "too small", "below"]
            };
            assert!(
                opposite.iter().all(|word| !error.message.contains(word)),
                "{expression}: {error:?}"
            );
        }
    }
}

// Numeric input rejects excess written digits as text errors before checking magnitude.
#[test]
fn input_text_width_is_distinct_from_result_range() {
    let tiny = format!("0.{}1", "0".repeat(38));
    let huge = format!("1{}", "0".repeat(38));
    for text in [&tiny, &huge] {
        assert!(text.len() <= 41);
        assert_eq!(
            Value::new_number(text).unwrap_err(),
            ValueBuildError::InvalidValue
        );
        assert_eq!(
            Value::from_json(text.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
        let tagged = format!(r#"["feelite/v1",["number","{text}"]]"#);
        assert_eq!(
            Value::from_tagged_json(tagged.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
        let compiled = compile(text).err().unwrap();
        let evaluated = semantic_range(&format!(r#"number("{text}")"#));
        assert_eq!(compiled.code, "INVALID_VALUE");
        assert_eq!(evaluated.code, compiled.code);
        assert_eq!(evaluated.message, compiled.message);
        assert!(evaluated.message.contains("written digits"));
    }
}

// An explicitly rounded operation may produce zero. Publication applies no rounding.
#[test]
fn defined_rounding_and_exact_intermediate_values_remain_distinct() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    // These operations round to zero before result publication.
    for expr in [
        "divround(lo,10)",
        "mean([lo*0.1])",
        "floor(lo*0.1,0)",
        "decimal(lo*0.1,38)",
        "(lo*0.1)*0",
        "(hi*2)*0",
    ] {
        let value = env
            .compile(&public_result(expr))
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(value.to_json(usize::MAX).unwrap(), b"0", "{expr}");
    }
    for expr in [
        "divround(hi,0.1)",
        "mean([hi*2])",
        "floor(hi*2,0)",
        "decimal(hi*2,38)",
    ] {
        let result = env.compile(&public_result(expr)).unwrap().evaluate();
        assert!(
            matches!(result, Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW"),
            "{expr}"
        );
    }
}

#[test]
fn operation_storage_precedes_consumers_and_excludes_partial_aggregates() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    for (expression, operation) in [
        ("1 + lo*lo > 0", "+"),
        ("(-1 - lo*lo) * 0", "-"),
        ("((hi+1)*(hi+1)) * 0", "*"),
        ("((lo*lo)*0.1) * 0", "*"),
        ("(hi*hi*10) / 0", "*"),
        ("div(lo*lo, 10) = 0", "div"),
        ("div(1,2**77)*0", "div"),
        ("modulo(-(lo*lo),2)*0", "modulo"),
        ("(lo*lo / 10) > 0", "/"),
        ("ceiling(1,-76) * 0", "ceiling"),
        ("round up(-1,-76) * 0", "round up"),
        ("sum([1, lo*lo]) - lo*lo", "sum"),
        ("product([hi, hi, 10]) * 0", "product"),
        ("mean([8*(hi+1), lo*10]) > 0", "mean"),
        ("median([8*(hi+1), lo*10]) > 0", "median"),
        (
            "stddev([80000000000000000000000000000000000000, -80000000000000000000000000000000000000]) > 0",
            "stddev",
        ),
    ] {
        let program = env.compile(&public_result(expression)).unwrap();
        let Ok(EvaluationOutcome::NullWithError(error)) = program.evaluate() else {
            panic!("expected overflow at {operation}: {expression}");
        };
        assert_eq!(error.code, "NUMBER_OVERFLOW", "{expression}");
        assert_eq!(error.operation.as_ref(), operation, "{expression}");
        assert!(
            matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(strict)) if strict == error)
        );
    }
    for (expression, expected) in [
        ("(hi*hi)*0", "0"),
        ("lo*lo > 0", "true"),
        ("div(1,2**76)*((2**38)*(2**38))", "1"),
        ("1 + lo*lo*10 > 1", "true"),
        ("ceiling(1,-75) > 0", "true"),
        ("sum([1,lo*lo,-lo*lo])", "1"),
        (
            "sum([ceiling(9,-75)*9,ceiling(9,-75)*9,-ceiling(9,-75)*9,-ceiling(9,-75)*9,1])",
            "1",
        ),
        ("product([hi,hi,10,0])", "0"),
        ("product([hi,hi,10,0.1]) = hi*hi", "true"),
        ("mean([hi*hi, hi*hi]) = hi*hi", "true"),
        ("median([hi*hi, hi*hi]) = hi*hi", "true"),
    ] {
        let program = env.compile(&public_result(expression)).unwrap();
        let value = program
            .evaluate_value()
            .unwrap_or_else(|e| panic!("{expression}: {e}"));
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{expression}"
        );
    }
}
