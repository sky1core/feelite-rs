// SPDX-License-Identifier: Apache-2.0

use feelite::{
    DivisionMode, Environment, EvaluationContext, EvaluationOptions, EvaluationOutcome,
    EvaluationStop, RuntimeFailure, Value, compile,
};

fn number(result: Result<EvaluationOutcome, RuntimeFailure>) -> String {
    match result {
        Ok(EvaluationOutcome::Value(Value::Number(n))) => n.to_decimal_text(4096).unwrap(),
        Ok(EvaluationOutcome::NullWithError(d)) => {
            format!("null:{}:{}:{}", d.code, d.operation, d.cause)
        }
        Err(e) => panic!("{e:?}"),
        _ => panic!("expected number"),
    }
}

// Reject a pre-cancelled evaluation before performing otherwise valid division.
#[test]
fn raw_divide_honors_cancellation_before_work() {
    let (context, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    assert!(matches!(
        compile("(2.00**100)/10").unwrap().evaluate_with_options(
            None,
            &context,
            EvaluationOptions::default()
        ),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
}

#[test]
fn exact_division_ignores_operand_trailing_zeros() {
    let one = format!("1.{}", "0".repeat(26));
    let wide_one = format!("(({one} * {one}) * {one})");
    for (source, expected) in [
        ("string(div(6.00, 2))".to_string(), "3"),
        ("string(div(6, 2.00))".to_string(), "3"),
        (format!("string(div({wide_one}, 1))"), "1"),
        (format!("string(div(1, {wide_one}))"), "1"),
        (format!("string(div({wide_one}, {wide_one}))"), "1"),
    ] {
        let outcome = compile(&source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::Value(Value::String(value)) if value.as_ref() == expected),
            "{source}: expected {expected:?}, got {outcome:?}"
        );
    }
}

fn division_environment(mode: DivisionMode, scale: i32) -> Environment {
    Environment::from_declarations_with_division([], mode, scale).unwrap()
}

// An exact nonterminating division is invalid while rounded and directed modes have their own rules.
#[test]
fn slash_dispatches_by_compiled_environment() {
    let floor = division_environment(DivisionMode::Floor, 2);
    let ceil = division_environment(DivisionMode::Ceil, 2);
    let rounded = division_environment(DivisionMode::DivRound, 2);
    assert_eq!(number(compile("1/8").unwrap().evaluate()), "0.125");
    // 3 is not a factor of 10, so exact slash reports a numeric error.
    assert!(matches!(
        compile("1/3").unwrap().evaluate(),
        Ok(EvaluationOutcome::NullWithError(error)) if error.code == "INVALID_NUMBER"
            && error.operation.as_ref() == "/"
            && error.cause.as_ref() == "DMN-1.6/numeric-semantics"
    ));
    assert_eq!(number(rounded.compile("1/8").unwrap().evaluate()), "0.12");
    let zero = "0.00000000000000000000000000000000000001";
    for (a, b, f, c) in [
        ("7", "3", "2", "3"),
        ("-7", "3", "-3", "-2"),
        ("7", "-3", "-3", "-2"),
        ("-7", "-3", "2", "3"),
        ("6.00", "2", "3", "3"),
        ("1999", "1000", "1", "2"),
        ("1", "3", "0", "1"),
        ("-1", "3", "-1", "0"),
        ("0", "-3", "0", "0"),
        (zero, "10000000000000000000000000000000000000", "0", "1"),
    ] {
        let source = format!("({a})/({b})");
        let low = floor.compile(&source).unwrap();
        let high = ceil.compile(&source).unwrap();
        assert_eq!(number(high.evaluate()), c, "{source}");
        assert_eq!(number(low.evaluate()), f, "{source}");
    }
    for env in [&floor, &ceil, &rounded] {
        for (source, expected) in [
            ("div(1,8)", "0.125"),
            ("divround(1,8)", "0.12"),
            ("mean([1,2])", "1.5"),
            ("median([1,2])", "1.5"),
            ("3 ** -1", "0.33"),
            ("modulo(7,3)", "1"),
        ] {
            assert_eq!(
                number(env.compile(source).unwrap().evaluate()),
                expected,
                "{source}"
            );
        }
    }
    let value = compile("string(6.00/2)").unwrap().evaluate().unwrap();
    assert!(matches!(value, EvaluationOutcome::Value(Value::String(text)) if text.as_ref() == "3"));
}

// Exact 1/2^111 needs normalized coefficient 5^111 > 2^256; zero is an invalid divisor in every mode.
#[test]
fn exact_and_directed_slash_keeps_semantic_boundaries() {
    let floor = division_environment(DivisionMode::Floor, 19);
    let ceil = division_environment(DivisionMode::Ceil, 19);
    let exact = Environment::from_declarations_with_automatic_rounding_scale([], 0).unwrap();
    assert_eq!(number(exact.compile("1/8").unwrap().evaluate()), "0.125");
    let source = "{f: function(a, b) a / b, value: f(-7, 3)}.value";
    let program = floor.compile(source).unwrap();
    assert_eq!(number(program.evaluate()), "-3");
    assert!(matches!(
        program.evaluate_prepared(&ceil.prepare_input([]).unwrap()),
        Err(RuntimeFailure::EnvironmentMismatch)
    ));
    for exp in [110u32, 111] {
        let b = 1u128 << exp;
        let source = format!("div(1,{b}) * {b} = 1");
        let actual = compile(&source).unwrap().evaluate().unwrap();
        if exp == 110 {
            assert!(matches!(
                actual,
                EvaluationOutcome::Value(Value::Boolean(true))
            ));
        } else {
            assert!(matches!(actual, EvaluationOutcome::NullWithError(d)
                if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "div"));
        }
    }
    let one = format!("1.{}", "0".repeat(26));
    let wide_one = format!("(({one} * {one}) * {one})");
    for e in [
        format!("{wide_one}/1"),
        format!("1/{wide_one}"),
        format!("{wide_one}/{wide_one}"),
    ] {
        assert_eq!(number(compile(&e).unwrap().evaluate()), "1");
    }
    for env in [&floor, &ceil, &exact] {
        assert_eq!(
            number(env.compile("1/0").unwrap().evaluate()),
            "null:DIVISION_BY_ZERO:/:DMN-1.6/numeric-semantics"
        );
    }
}

// A nonterminating exact division stops evaluation before returning any list or replacing the error with zero.
#[test]
fn exact_slash_refusal_cannot_publish_a_zero_or_partially_built_list() {
    let floor = division_environment(DivisionMode::Floor, 19);
    for expression in ["[7, 1/3]", "{f: function(x) x/3, out: [7, f(1)]}.out"] {
        assert!(
            matches!(
                compile(expression).unwrap().evaluate(),
                Ok(EvaluationOutcome::NullWithError(d))
                    if d.code == "INVALID_NUMBER" && d.operation.as_ref() == "/"
            ),
            "{expression}"
        );
        let actual = floor.compile(expression).unwrap().evaluate().unwrap();
        match actual {
            EvaluationOutcome::Value(Value::List(values)) => {
                let texts: Vec<String> = values
                    .as_slice()
                    .iter()
                    .map(|value| {
                        let Value::Number(n) = value else {
                            panic!("expected number")
                        };
                        n.to_decimal_text(4096).unwrap()
                    })
                    .collect();
                assert_eq!(texts, ["7", "0"], "{expression}");
            }
            other => panic!("{expression}: {other:?}"),
        }
    }
}

#[test]
fn rounded_and_directed_quotients_agree_with_independent_integer_oracles() {
    // Each input pair represents +/-n/2 * 10^-38. Compute the
    // half-even coefficient at scale 38 with independent integer arithmetic.
    let m = format!("0.{}1", "0".repeat(37));
    let rounded = division_environment(DivisionMode::DivRound, 38);
    let floor = division_environment(DivisionMode::Floor, 38);
    let ceil = division_environment(DivisionMode::Ceil, 38);
    let exact = [
        division_environment(DivisionMode::Div, 19),
        division_environment(DivisionMode::Div, 38),
    ];

    for n in -9i32..=9 {
        let magnitude = n.unsigned_abs();
        let truncated = magnitude / 2;
        let coefficient = truncated + u32::from(magnitude % 2 != 0 && truncated % 2 != 0);
        let expected = if coefficient == 0 {
            "0".to_owned()
        } else {
            let sign = if n < 0 { "-" } else { "" };
            format!("{sign}0.{coefficient:038}")
        };
        for expression in [format!("({n}*{m})/2"), format!("divround({n}*{m},2)")] {
            assert_eq!(
                number(rounded.compile(&expression).unwrap().evaluate()),
                expected,
                "{expression}"
            );
        }
        for (mode, expected) in [
            (&floor, if n < 0 { "-1" } else { "0" }),
            (&ceil, if n > 0 { "1" } else { "0" }),
        ] {
            let expression = format!("({n}*{m})/2");
            assert_eq!(
                number(mode.compile(&expression).unwrap().evaluate()),
                expected,
                "{expression}"
            );
        }
        // Exact intermediates, including those below the public minimum,
        // must not be rounded before a consumer can recover their value.
        for quotient in [format!("({n}*{m})/2"), format!("div({n}*{m},2)")] {
            let expression = format!("({quotient})*2");
            let recovered = if n == 0 {
                "0".to_owned()
            } else {
                let sign = if n < 0 { "-" } else { "" };
                format!("{sign}0.{magnitude:038}")
            };
            for environment in &exact {
                assert_eq!(
                    number(environment.compile(&expression).unwrap().evaluate()),
                    recovered,
                    "{expression}"
                );
            }
        }
    }
    // The nonzero exact 5×10^-39 is below the public range and must raise NUMBER_OVERFLOW
    // rather than become 0.
    for quotient in [format!("{m}/2"), format!("div({m},2)")] {
        for environment in &exact {
            assert!(
                matches!(
                    environment.compile(&quotient).unwrap().evaluate(),
                    Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW"
                ),
                "{quotient}"
            );
        }
    }
}
