// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, compile};

// Publication checks precision, magnitude and fractional width without rounding.
#[test]
fn publication_rejects_unsupported_values_without_changing_intermediates() {
    let tiny = format!("0.{}1", "0".repeat(37));
    let too_precise = format!("1+{tiny}");
    for source in [
        too_precise.clone(),
        format!("[{too_precise}]"),
        format!("{{v:{too_precise}}}"),
    ] {
        let feelite::ValueEvaluationError::Diagnostic(err) =
            compile(&source).unwrap().evaluate_value().unwrap_err()
        else {
            panic!("expected a semantic error")
        };
        assert_eq!(err.code, "NUMBER_OVERFLOW", "{source}");
    }
    for source in [format!("{tiny}*0.1"), format!("{tiny}*1.1")] {
        let feelite::ValueEvaluationError::Diagnostic(err) =
            compile(&source).unwrap().evaluate_value().unwrap_err()
        else {
            panic!("expected a semantic error")
        };
        assert_eq!(err.code, "NUMBER_OVERFLOW", "{source}");
    }
    let got = compile(&format!("({too_precise})-1"))
        .unwrap()
        .evaluate_value()
        .unwrap()
        .to_json(usize::MAX)
        .unwrap();
    assert_eq!(got, tiny.as_bytes());
}

// Exact division rejects nonterminating quotients.
#[test]
fn public_division_modes_keep_exact_and_rounded_results_distinct() {
    use feelite::{DivisionMode, Environment};

    let value_text = |program: feelite::Program| {
        program
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap()
    };
    assert_eq!(value_text(compile("1 / 8").unwrap()), b"0.125");
    assert_eq!(
        match compile("1 / 3").unwrap().evaluate_value() {
            Err(feelite::ValueEvaluationError::Diagnostic(d)) => d.code,
            other => panic!("expected a semantic error, got {other:?}"),
        },
        "INVALID_NUMBER"
    );
    for (mode, expected) in [
        (DivisionMode::DivRound, &b"-2.33"[..]),
        (DivisionMode::Floor, &b"-3"[..]),
        (DivisionMode::Ceil, &b"-2"[..]),
    ] {
        let env = Environment::from_declarations_with_division([], mode, 2).unwrap();
        assert_eq!(value_text(env.compile("-7 / 3").unwrap()), expected);
        assert_eq!(
            value_text(env.compile("divround(-7, 3)").unwrap()),
            b"-2.33"
        );
        assert_eq!(value_text(env.compile("div(1, 8)").unwrap()), b"0.125");
    }
}

// Numeric text is limited to 41 bytes including sign and point, with at
// most 38 significant digits and no exponent spelling.
#[test]
fn public_numeric_text_accepts_the_plain_input_boundary_without_rounding() {
    use feelite::{JsonError, Value, ValueBuildError};

    let plain = format!("-0.{}1", "0".repeat(37));
    assert_eq!(plain.len(), 41);
    let tagged = format!(r#"["feelite/v1",["number","{plain}"]]"#);
    for value in [
        Value::new_number(&plain).unwrap(),
        Value::from_json(plain.as_bytes()).unwrap(),
        Value::from_tagged_json(tagged.as_bytes()).unwrap(),
    ] {
        assert_eq!(value.to_json(usize::MAX).unwrap(), plain.as_bytes());
    }

    let too_long = format!("{plain}0");
    assert_eq!(too_long.len(), 42);
    // Length and exponent syntax are checked separately. Exponent spelling
    // is a syntax error in a token and an invalid argument to number().
    for (invalid_text, literal_code, conversion_code) in [
        (too_long.as_str(), "INVALID_VALUE", "INVALID_VALUE"),
        ("1e-38", "SYNTAX_ERROR", "INVALID_ARGUMENT"),
    ] {
        assert_eq!(
            compile(invalid_text).err().unwrap().code,
            literal_code,
            "{invalid_text}"
        );
        let outcome = compile(&format!(r#"number("{invalid_text}")"#))
            .unwrap()
            .evaluate();
        assert!(
            matches!(&outcome, Ok(EvaluationOutcome::NullWithError(error)) if error.code == conversion_code),
            "{invalid_text}: {outcome:?}"
        );
        let tagged = format!(r#"["feelite/v1",["number","{invalid_text}"]]"#);
        assert_eq!(
            Value::new_number(invalid_text).unwrap_err(),
            ValueBuildError::InvalidValue
        );
        assert_eq!(
            Value::from_json(invalid_text.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
        assert_eq!(
            Value::from_tagged_json(tagged.as_bytes()).unwrap_err(),
            JsonError::InvalidValue
        );
    }
}

// All five input forms preserve the exact value. Both wire formats spell
// it canonically without exponents, trailing fractional zeros, or -0.
#[test]
fn numeric_ingress_preserves_canonical_value_across_all_five_lanes() {
    use feelite::{Environment, Value};

    let env = Environment::new(["input"]).unwrap();
    let read = env.compile("input").unwrap();
    let least = format!("0.{}1", "0".repeat(37));
    let negative_least = format!("-{least}");
    let greatest = "9".repeat(38);
    let max_precision = format!("1.{}", "2".repeat(37));

    // Avoid repeating the oracle's exact literal spellings for signed
    // zero and ±10^-38, and the direct plain-wire -10^-38 assertions above.
    for (text, canonical, check_literal, check_prepared_plain) in [
        ("0", "0", true, true),
        ("-0.000", "0", false, true),
        ("12.3400", "12.34", true, true),
        (least.as_str(), least.as_str(), false, true),
        (
            negative_least.as_str(),
            negative_least.as_str(),
            false,
            false,
        ),
        (greatest.as_str(), greatest.as_str(), true, true),
        (max_precision.as_str(), max_precision.as_str(), true, true),
    ] {
        // Independently known: least=10^-38, greatest=10^38−1, and
        // max_precision is one whole digit followed by 37 fractional digits.
        let input_wire = format!(r#"["feelite/v1",["number","{text}"]]"#);
        let canonical_wire = format!(r#"["feelite/v1",["number","{canonical}"]]"#);
        let through_host = |value: Value| {
            let input = env.prepare_input([("input", value)]).unwrap();
            read.evaluate_prepared_value(&input).unwrap()
        };
        let verify = |lane: &str, value: Value, check_plain| {
            if check_plain {
                assert_eq!(
                    value.to_json(usize::MAX).unwrap(),
                    canonical.as_bytes(),
                    "{lane}: {text}"
                );
            }
            assert_eq!(
                value.to_tagged_json(usize::MAX).unwrap(),
                canonical_wire.as_bytes(),
                "{lane}: {text}"
            );
        };
        if check_literal {
            verify(
                "literal",
                compile(text).unwrap().evaluate_value().unwrap(),
                true,
            );
        }
        verify(
            "number()",
            compile(&format!(r#"number("{text}")"#))
                .unwrap()
                .evaluate_value()
                .unwrap(),
            true,
        );
        for (lane, value) in [
            ("host", through_host(Value::new_number(text).unwrap())),
            (
                "plain JSON",
                through_host(Value::from_json(text.as_bytes()).unwrap()),
            ),
            (
                "tagged JSON",
                through_host(Value::from_tagged_json(input_wire.as_bytes()).unwrap()),
            ),
        ] {
            verify(lane, value, check_prepared_plain);
        }
    }
}

// Compilation checks numeric literals even in branches that may never execute.
#[test]
fn unsupported_numeric_literal_is_rejected_even_in_an_unselected_branch() {
    let too_precise = format!("1.{}1", "0".repeat(37));
    for expr in [
        too_precise.clone(),
        format!("if false then {too_precise} else 1"),
        format!("if false then -{too_precise} else 1"),
    ] {
        let Err(error) = compile(&expr) else {
            panic!("must reject the invalid input literal at compile time: {expr}");
        };
        assert_eq!(error.code, "NUMBER_OVERFLOW", "{expr}");
    }
    let too_small = format!("0.{}1", "0".repeat(38));
    // Either independent error may be reported first.
    let input = format!("[{too_small}, 1]");
    let Err(error) = compile(&input) else {
        panic!("a literal with 39 written fractional digits must be rejected");
    };
    assert_eq!(error.code, "INVALID_VALUE");
    assert_eq!((error.span.start, error.span.end), (1, 1 + too_small.len()));

    let value = compile("if false then 1 / 0 else 1")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"1");
}

// Comparison orders exact intermediate numbers before
// publishing its Boolean result. At exponent -3, the aligned larger
// coefficient is 2*10^77 > 2^256-1, while 0.001's coefficient is 1.
#[test]
fn order_intermediates_when_decimal_alignment_exceeds_four_limbs() {
    for source in [
        "2*(10**37)*(10**37) > 0.001",
        "0.001 < 2*(10**37)*(10**37)",
        "-(2*(10**37)*(10**37)) < -0.001",
        "-0.001 > -(2*(10**37)*(10**37))",
    ] {
        let value = feelite::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json(usize::MAX).unwrap(), b"true", "{source}");
    }
}

#[test]
fn automatic_rounding_limits_the_inexact_result_at_the_producer() {
    use feelite::{DivisionMode, Environment, Value};
    let wide = format!("1{} * 1{}", "0".repeat(36), "0".repeat(37));
    let env = Environment::from_declarations_with_division([], DivisionMode::DivRound, 4).unwrap();
    for (producer, operation, sign) in [
        (format!("(602 * {wide} + 298) / 301"), "/", "-"),
        (
            format!("divround(-(602 * {wide} + 298),301)"),
            "divround",
            "+",
        ),
    ] {
        let source = format!("{producer} {sign} 2 * {wide}");
        let result = env.compile(&source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::NullWithError(d) = result else {
            panic!("{source}: {result:?}");
        };
        assert_eq!(&*d.code, "NUMBER_OVERFLOW");
        assert_eq!(&*d.operation, operation);
        assert_eq!(&*d.cause, "DMN-1.6/numeric-semantics");
        assert_eq!(d.span.start..d.span.end, 0..producer.len());
    }
    let env = Environment::from_declarations_with_division([], DivisionMode::Div, 38).unwrap();
    let source = |expr: &str| {
        format!(
            "{{b:1{0} * 1{0},e:0.{1}1,t:20*b,m:{2},h:m*(m-1),r:{expr}}}.r",
            "0".repeat(19),
            "0".repeat(37),
            "9".repeat(38)
        )
    };
    for (producer, operation) in [
        ("mean([b,b,b-e])", "mean"),
        ("mean([-b,-b,-b+e])", "mean"),
        ("median([b,b-e])", "median"),
        ("stddev([b,b,-b+e,-b+e,e*0.5])", "stddev"),
        ("stddev([t,1,-t])", "stddev"),
    ] {
        let input = source(&format!("{producer} = b"));
        let result = env.compile(&input).unwrap().evaluate().unwrap();
        let EvaluationOutcome::NullWithError(d) = result else {
            panic!("{input}: {result:?}");
        };
        assert_eq!(&*d.code, "NUMBER_OVERFLOW");
        assert_eq!(&*d.operation, operation);
        assert_eq!(&input[d.span.start..d.span.end], producer);
    }
    for expr in [
        "mean([b,b]) = b",
        "median([b,b]) = b",
        "mean([b-e,b-2*e]) = b-2*e",
        "mean([h,h,e,-e]) = h*0.5",
        "mean([t,t,e*e,-e*e]) = t*0.5",
        "stddev([t,0,-t]) = t",
        "divround(h,m) = m-1",
        "divround(2*b,2) = b",
        "sqrt(m*m) = m",
    ] {
        let input = source(expr);
        let result = env.compile(&input).unwrap().evaluate_value().unwrap();
        assert!(
            matches!(result, Value::Boolean(true)),
            "{input}: {result:?}"
        );
    }
    for (expr, operation) in [
        ("stddev([b,1,-b]) < b", "stddev"),
        ("sqrt(m*m+2*m) < b", "sqrt"),
    ] {
        let input = source(expr);
        let result = env.compile(&input).unwrap().evaluate().unwrap();
        match result {
            EvaluationOutcome::Value(Value::Boolean(true)) => {}
            EvaluationOutcome::NullWithError(d)
                if d.code == "NUMBER_OVERFLOW" && &*d.operation == operation => {}
            other => panic!("{input}: {other:?}"),
        }
    }
}

// A value outside the public limits is refused for the first number that
// breaks one, whichever operation built the value.
#[test]
fn a_value_reports_the_same_limit_however_it_was_built() {
    const BIG: &str = "99999999999999999999999999999999999999 * 10";
    const FINE: &str = "0.00000000000000000000000000000000000011 / 10";
    const LONG: &str = "1234567890123456789012345678901234567.8 + 0.01";
    let publish = |source: &str| {
        let (big, fine, long) = (BIG, FINE, LONG);
        let source = source
            .replace("BIG", &format!("({big})"))
            .replace("FINE", &format!("({fine})"))
            .replace("LONG", &format!("({long})"));
        match compile(&source).unwrap().evaluate().unwrap() {
            EvaluationOutcome::NullWithError(error) => {
                assert_eq!(error.code, "NUMBER_OVERFLOW", "{source}");
                error.message
            }
            outcome => panic!("{source}: {outcome:?}"),
        }
    };
    let messages = ["[BIG]", "[FINE]", "[LONG]"].map(publish);
    assert_ne!(messages[0], messages[1]);
    assert_ne!(messages[1], messages[2]);
    assert_ne!(messages[0], messages[2]);
    let mut failures = Vec::new();
    for (literal, built) in [
        ("[BIG, FINE]", "insert before([FINE], 1, BIG)"),
        ("[FINE, BIG]", "insert before([BIG], 1, FINE)"),
        ("[BIG, FINE, 1]", "insert before([BIG, 1], 2, FINE)"),
        ("[FINE, BIG, LONG]", "insert before([FINE, LONG], 2, BIG)"),
        ("[1, BIG, FINE]", "insert before([1, FINE], 2, BIG)"),
        (
            "[1, 2, LONG, 3, BIG]",
            "insert before([1, 2, 3, BIG], 3, LONG)",
        ),
        ("[BIG, FINE]", "append([BIG], FINE)"),
        ("[1, FINE, BIG]", "append([1], FINE, BIG)"),
        ("[BIG, FINE, LONG]", "concatenate([BIG], [FINE], [LONG])"),
        ("[1, LONG, BIG]", "concatenate([1], [LONG, BIG])"),
        ("[BIG, LONG, FINE]", "reverse([FINE, LONG, BIG])"),
        ("[FINE, BIG]", "sublist([BIG, FINE, BIG], 2)"),
        ("[LONG]", "sublist([BIG, LONG, FINE], 2, 1)"),
        ("[FINE, LONG]", "remove([BIG, FINE, LONG], 1)"),
        ("[BIG, LONG]", "remove([BIG, FINE, LONG], 2)"),
        ("[BIG, FINE]", "list replace([1, FINE], 1, BIG)"),
        ("[1, FINE]", "list replace([BIG, FINE], 1, 1)"),
        ("[FINE, LONG]", "list replace([FINE, BIG], 2, LONG)"),
        ("[BIG, FINE]", "union([BIG, FINE], [BIG])"),
        ("[FINE, BIG]", "distinct values([FINE, BIG, FINE])"),
        ("[FINE, BIG]", "flatten([[1][item = 2], [[FINE]], BIG])"),
        ("[BIG, FINE]", "[1, BIG, FINE][item != 1]"),
        ("[FINE, BIG]", "for x in [FINE, BIG] return x"),
        ("[[LONG], [BIG]]", "for x in [LONG, BIG] return [x]"),
        ("[FINE, BIG]", "[{a: FINE}, {a: BIG}].a"),
        ("[BIG, FINE]", "get entries({a: BIG, b: FINE}).value"),
        ("{a: BIG, b: FINE}", "context put({a: BIG}, \"b\", FINE)"),
        (
            "{a: BIG, b: FINE}",
            "context put({a: FINE, b: FINE}, \"a\", BIG)",
        ),
        (
            "{a: 1, b: FINE}",
            "context put({a: BIG, b: FINE}, \"a\", 1)",
        ),
        (
            "{a: {b: LONG}, c: BIG}",
            "context put({a: {b: 1}, c: BIG}, [\"a\", \"b\"], LONG)",
        ),
        (
            "{a: LONG, b: FINE}",
            "context merge([{a: BIG}, {a: LONG, b: FINE}])",
        ),
        (
            "{a: FINE, b: BIG}",
            "context([{key: \"a\", value: FINE}, {key: \"b\", value: BIG}])",
        ),
    ] {
        let (required, actual) = (publish(literal), publish(built));
        if required != actual {
            failures.push(format!("{built}: {actual}, but {literal}: {required}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
