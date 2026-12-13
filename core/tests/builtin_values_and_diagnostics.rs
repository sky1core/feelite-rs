// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;

#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{EvaluationOutcome, Value, compile};

// Division or modulo by zero is a Strict semantic diagnostic.
#[test]
fn direct_zero_divisors_report_the_public_domain_diagnostic() {
    for (source, operation) in [
        ("1/0", "/"),
        ("modulo(1,0)", "modulo"),
        ("div(1,0)", "div"),
        ("divround(1,0)", "divround"),
        ("0**-1", "**"),
    ] {
        let value = rounded_slash::compile_rounded(source).unwrap().evaluate();
        let Ok(EvaluationOutcome::NullWithError(d)) = value else {
            panic!("{source}: {value:?}");
        };
        assert_eq!(
            (
                d.code.as_ref(),
                d.operation.as_ref(),
                d.span.start,
                d.span.end
            ),
            ("DIVISION_BY_ZERO", operation, 0, source.len()),
        );
    }
}

// Numeric-domain errors retain their diagnostic. A fractional scale is an excluded conversion.
#[test]
fn known_numeric_domains_keep_their_diagnostics() {
    use feelite::{DivisionMode, Environment};
    for mode in [
        DivisionMode::Div,
        DivisionMode::DivRound,
        DivisionMode::Floor,
        DivisionMode::Ceil,
    ] {
        let env = Environment::from_declarations_with_division(
            [feelite::Declaration::new(
                "radicand",
                feelite::Shape::number(),
            )],
            mode,
            19,
        )
        .unwrap();
        let input = env
            .prepare_input([("radicand", Value::new_number("-10.00").unwrap())])
            .unwrap();
        for (source, code) in [
            ("1/0", "DIVISION_BY_ZERO"),
            ("0/0", "DIVISION_BY_ZERO"),
            ("div(1,0)", "DIVISION_BY_ZERO"),
            ("div(1,0.000)", "DIVISION_BY_ZERO"),
            ("divround(1,0)", "DIVISION_BY_ZERO"),
            ("modulo(1,0)", "DIVISION_BY_ZERO"),
            ("sqrt(radicand)", "INVALID_ARGUMENT"),
            ("log(0)", "INVALID_ARGUMENT"),
            ("decimal(1,6177)", "INVALID_ARGUMENT"),
        ] {
            let program = env.compile(source).unwrap();
            let result = program.evaluate_prepared(&input).unwrap();
            assert!(
                matches!(result, EvaluationOutcome::NullWithError(d) if d.code == code),
                "{mode:?} {source}"
            );
        }
        let program = env.compile("floor(1,0.1)").unwrap();
        let fractional = program.evaluate_prepared(&input).unwrap();
        assert!(
            matches!(fractional, EvaluationOutcome::Invalid { error, .. } if error.code == "SUBSET_UNSUPPORTED")
        );
        for source in ["0/3", "div(0,3)", "divround(0,3)"] {
            let program = env.compile(source).unwrap();
            let result = program.evaluate_prepared(&input).unwrap();
            assert!(
                matches!(result, EvaluationOutcome::Value(v) if v.as_number().unwrap().to_decimal_text(41).unwrap() == "0"),
                "{mode:?} {source}"
            );
        }
    }
}

#[test]
fn power_evaluation_preserves_exact_result() {
    let program = feelite::compile("2**19").unwrap();
    let outcome = program.evaluate().unwrap();
    assert!(matches!(outcome, feelite::EvaluationOutcome::Value(v)
        if v.as_number().unwrap().to_decimal_text(38).unwrap() == "524288"));
}

#[test]
fn fixed_arithmetic_preserves_exact_public_values() {
    for (source, expected) in [
        (
            "99999999999999999999999999999999999998 + 1",
            "99999999999999999999999999999999999999",
        ),
        (
            "0.00000000000000000000000000000000000001 * 100",
            "0.000000000000000000000000000000000001",
        ),
    ] {
        let result = compile(source).unwrap().evaluate_value().unwrap();
        let Value::Number(n) = result else {
            panic!("{source}")
        };
        assert_eq!(n.to_decimal_text(256).unwrap(), expected, "{source}");
    }
}

// The same zero-divisor diagnostic applies to a prepared input.
#[test]
fn prepared_zero_divisors_are_rejected_at_the_feel_boundary() {
    let env = rounded_slash::rounded_environment(["d"]);
    let input = env
        .prepare_input([("d", Value::new_number("0.00").unwrap())])
        .unwrap();
    for (src, op) in [
        ("1/d", "/"),
        ("div(1,d)", "div"),
        ("divround(1,d)", "divround"),
        ("modulo(1,d)", "modulo"),
    ] {
        let p = env.compile(src).unwrap();
        let Ok(EvaluationOutcome::NullWithError(d)) = p.evaluate_prepared(&input) else {
            panic!("{src} did not produce the public domain diagnostic");
        };
        assert_eq!(
            (
                d.code.as_ref(),
                d.operation.as_ref(),
                d.span.start..d.span.end
            ),
            ("DIVISION_BY_ZERO", op, 0..src.len())
        );
    }
}

#[test]
fn alternate_decimal_cohorts_have_identical_values() {
    let render = |source| {
        compile(source)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap()
    };
    for [a, b] in [
        ["2**1", "2**1.0"],
        ["2**1", "2**1.000"],
        ["2**10", "2**10.0"],
        ["(-2)**-3", "(-2)**-3.000"],
        ["sqrt(4)", "sqrt(4.0000)"],
        ["exp(-2)", "exp(-2.000)"],
        ["log(2)", "log(2.000)"],
        ["stddev([4,7,1])", "stddev([4.000,7.0,1.00])"],
        ["mean([10,-10,3])", "mean([10.000,-10.0,3.00])"],
        ["median([4,2])", "median([4.000,2.0])"],
    ] {
        assert_eq!(render(a), render(b), "{a} versus {b}");
    }
}

#[test]
fn fixed_division_preserves_full_width_result() {
    let numerator = "99999999999999999999999999999999999999";
    for source in [
        format!("{numerator} / 1"),
        format!("[{numerator}] / 1"),
        format!("div({numerator}, 1)"),
        format!("divround({numerator}, 1)"),
    ] {
        let program = compile(&source).unwrap();
        let outcome = program.evaluate().unwrap();
        assert!(matches!(outcome, EvaluationOutcome::Value(v)
            if v.as_number().unwrap().to_decimal_text(41).unwrap() == numerator));
    }
}

#[test]
fn transcendental_dispatch_accepts_wide_internal_decimal_padding() {
    // 10^77 fits the internal four-word coefficient but cannot enter as
    // a literal. Its padding must only be normalized after authorization.
    for (expression, expected) in [("sqrt(x) * 0", "0"), ("log(x) > 0", "true")] {
        let source =
            format!("{{b:10000000000000000000000000000000000000,x:b*b*1000,r:{expression}}}.r");
        let actual = compile(&source).unwrap().evaluate_value().unwrap();
        let value = if let Value::Number(number) = actual {
            number.to_decimal_text(41).unwrap()
        } else if let Value::Boolean(value) = actual {
            value.to_string()
        } else {
            panic!("{source}: unexpected {actual:?}");
        };
        assert_eq!(value, expected, "{source}");
    }
    // Positive exp(-10^77) is below exp(-1000), hence below 10^-434.
    let source = "{b:10000000000000000000000000000000000000,x:b*b*1000,r:exp(-x)}.r";
    let value = compile(source).unwrap().evaluate_value().unwrap();
    let text = value.as_number().unwrap().to_decimal_text(41).unwrap();
    assert!(!text.starts_with('-'), "{source}: {text}");
    general_decimal::assert_general(
        &text,
        "0.000000000000000000000000000000000000000000000000",
        19,
        source,
    );
}

#[test]
fn repeated_small_roots_and_early_exponentials_produce_all_rows() {
    for source in [
        "count(for i in 1..1000 return sqrt(4))",
        "count(for i in 1..1000 return sqrt(4.0000))",
        "count(for i in 1..1000 return sqrt(1000))",
        "count(for i in 1..1000 return exp(-1000))",
        "count(for i in 1..1000 return exp(-1000.0000))",
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(41).unwrap(),
            "1000"
        );
    }
}

#[test]
fn repeated_zero_arithmetic_produces_all_rows() {
    for operation in ["exp(0)", "sqrt(0)", "modulo(0,3)", "0/3"] {
        let source = format!("count(for i in 1..1000 return {operation})");
        let value = compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap_or_else(|error| panic!("{source}: {error}"));
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(41).unwrap(),
            "1000",
            "{source}"
        );
    }
}

#[test]
fn exp_of_extreme_negative_values_obeys_the_general_bound() {
    // Decimal exp(-1000) is between 5e-435 and 6e-435; exp(-100) is the
    // independent Decimal value truncated toward zero.
    for (source, reference) in [
        (
            "exp(-1000)",
            "0.000000000000000000000000000000000000000000000000",
        ),
        (
            "exp(-100)",
            "0.0000000000000000000000000000000000000000000372007597602083596295969580386311833735889229",
        ),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        let text = actual.as_number().unwrap().to_decimal_text(41).unwrap();
        assert!(!text.starts_with('-'), "{source}: {text}");
        general_decimal::assert_general(&text, reference, 19, source);
    }
}

#[test]
fn repeated_shallow_reads_of_large_collections_produce_all_rows() {
    let big = r#"string join(for i in 1..8000 return "aaaaaaaa")"#;
    let mut failures = Vec::new();
    for source in [
        format!("{{xs: [{big}], r: count(for i in 1..5000 return count(xs))}}.r"),
        format!(
            r#"{{c: {{payload: {big}}}, r: count(for i in 1..5000 return get value(c, "missing"))}}.r"#
        ),
        format!("{{c: {{payload: {big}, k: 1}}, r: count(for i in 1..5000 return c.k)}}.r"),
        format!("{{xs: [{big}, 1], r: count(for i in 1..5000 return xs[2])}}.r"),
    ] {
        let actual = feelite::compile(&source).unwrap().evaluate();
        if !matches!(&actual, Ok(EvaluationOutcome::Value(value))
            if value.as_number().and_then(|number| number.to_decimal_text(41).ok()).as_deref() == Some("5000"))
        {
            failures.push(format!("{source}: {actual:?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn builtin_dispatch_preserves_values_and_argument_errors() {
    use feelite::{Declaration, Environment, EvaluationContext, EvaluationOptions, Shape};
    let env = Environment::from_declarations([
        Declaration::new("s", Shape::any()),
        Declaration::new("x", Shape::any()),
    ])
    .unwrap();
    let runtime = EvaluationContext::new();
    for size in [2, 257, 16_384] {
        let input = env
            .prepare_input([
                ("s", Value::String("a".repeat(size).into())),
                ("x", Value::new_list(vec![Value::Null; size]).unwrap()),
            ])
            .unwrap();
        for (source, code) in [
            ("abs(s)", "TYPE_MISMATCH"),
            ("div(s,1)", "TYPE_MISMATCH"),
            ("divround(s,1)", "TYPE_MISMATCH"),
            ("modulo(s,1)", "TYPE_MISMATCH"),
            ("odd(x)", "TYPE_MISMATCH"),
            ("even(x)", "TYPE_MISMATCH"),
            ("sqrt(s)", "TYPE_MISMATCH"),
            ("exp(s)", "TYPE_MISMATCH"),
            ("log(s)", "TYPE_MISMATCH"),
            ("sum(s)", "TYPE_MISMATCH"),
            ("mean(s)", "TYPE_MISMATCH"),
            ("product(s)", "TYPE_MISMATCH"),
            ("median(s)", "TYPE_MISMATCH"),
            ("mode(s)", "TYPE_MISMATCH"),
            ("stddev(s)", "TYPE_MISMATCH"),
            ("min(s,1)", "INVALID_ARGUMENT"),
            ("max(s,1)", "INVALID_ARGUMENT"),
        ] {
            let program = env.compile(source).unwrap();
            let actual =
                program.evaluate_with_options(Some(&input), &runtime, EvaluationOptions::default());
            assert!(
                matches!(actual, Ok(EvaluationOutcome::NullWithError(d)) if d.code == code),
                "{source} with operand size {size}",
            );
        }
        let result = env
            .compile("sublist(x,1,1)")
            .unwrap()
            .evaluate_with_options(Some(&input), &runtime, EvaluationOptions::default())
            .unwrap();
        assert!(matches!(result, EvaluationOutcome::Value(value)
            if matches!(value.as_list(), Some([Value::Null]))));
        // List count uses its cached length. String length counts every code point. Every ASCII
        // byte is one code point here.
        for source in ["count(x)", "string length(s)"] {
            let program = env.compile(source).unwrap();
            let actual = if source == "count(x)" {
                let EvaluationOutcome::Value(value) = program
                    .evaluate_with_options(Some(&input), &runtime, EvaluationOptions::default())
                    .unwrap()
                else {
                    panic!("count must return a number");
                };
                value
            } else {
                program.evaluate_prepared_value(&input).unwrap()
            };
            assert_eq!(
                actual.as_number().unwrap().to_decimal_text(41).unwrap(),
                size.to_string()
            );
        }
        let payload = Value::String("x".repeat(size).into());
        let records = Value::new_context(vec![feelite::Entry {
            name: "payload".into(),
            value: payload.clone(),
        }])
        .unwrap();
        let input = env
            .prepare_input([
                ("s", records),
                ("x", Value::new_list(vec![payload, Value::from(1)]).unwrap()),
            ])
            .unwrap();
        for (source, expected) in [
            ("count(x)", b"2".as_slice()),
            ("sublist(x,2,1)", b"[1]"),
            (r#"get value(s,"missing")"#, b"null"),
        ] {
            let actual = env.compile(source).unwrap().evaluate_with_options(
                Some(&input),
                &runtime,
                EvaluationOptions::default(),
            );
            assert!(
                matches!(&actual, Ok(EvaluationOutcome::Value(value))
                if value.to_json().unwrap() == expected),
                "{source} with payload size {size}: {actual:?}"
            );
        }
    }
}

#[test]
fn context_key_validation_checks_long_keys() {
    use feelite::Environment;

    let env = Environment::new(["k"]).unwrap();
    let program = env.compile("context put({},k,true)").unwrap();
    let suffix = "a".repeat(48_000);
    for (prefix, valid) in [("a", true), ("!", false)] {
        let key = format!("{prefix}{suffix}");
        let input = env
            .prepare_input([("k", Value::String(key.as_str().into()))])
            .unwrap();
        let ample = program.evaluate_prepared(&input).unwrap();
        if valid {
            let EvaluationOutcome::Value(value) = ample else {
                panic!("expected the inserted key, got {ample:?}");
            };
            let [entry] = value.as_entries().unwrap() else {
                panic!("expected one entry");
            };
            assert_eq!(entry.name.as_ref(), key);
            assert_eq!(entry.value.as_bool(), Some(true));
        } else {
            assert!(
                matches!(&ample, EvaluationOutcome::Invalid { error, .. }
                if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "context put"),
                "{ample:?}"
            );
        }
    }
}

#[test]
fn context_from_entries_accepts_records_with_extra_fields() {
    use feelite::{Entry, Environment};

    let env = Environment::new(["rows"]).unwrap();
    let program = env.compile("context(rows)").unwrap();
    for (key, valid) in [(Value::String("a".into()), true), (Value::Null, false)] {
        let mut fields = vec![
            Entry {
                name: "key".into(),
                value: key,
            },
            Entry {
                name: "value".into(),
                value: Value::Boolean(true),
            },
        ];
        fields.extend((2..8192).map(|index| Entry {
            name: format!("extra{index}").into(),
            value: Value::Null,
        }));
        let row = Value::new_context(fields).unwrap();
        let input = env
            .prepare_input([("rows", Value::new_list(vec![row]).unwrap())])
            .unwrap();
        let ample = program.evaluate_prepared(&input).unwrap();
        if valid {
            let EvaluationOutcome::Value(value) = ample else {
                panic!("expected an assembled context, got {ample:?}");
            };
            assert_eq!(value.to_json().unwrap(), br#"{"a":true}"#);
        } else {
            assert!(
                matches!(&ample, EvaluationOutcome::NullWithError(d)
                if d.code == "INVALID_ARGUMENT" && d.operation.as_ref() == "context"),
                "{ample:?}"
            );
        }
    }
}

#[test]
fn regex_flag_validation_checks_long_flag_strings() {
    use feelite::Environment;

    let env = Environment::new(["flags"]).unwrap();
    let program = env.compile(r#"matches("A","a",flags)"#).unwrap();
    let suffix = "i".repeat(48_000);
    for (flag, valid) in [("i", true), ("?", false)] {
        let flags = format!("{flag}{suffix}");
        let input = env
            .prepare_input([("flags", Value::String(flags.into()))])
            .unwrap();
        let ample = program.evaluate_prepared(&input).unwrap();
        if valid {
            assert!(
                matches!(ample, EvaluationOutcome::Value(Value::Boolean(true))),
                "{ample:?}"
            );
        } else {
            assert!(
                matches!(&ample, EvaluationOutcome::NullWithError(d)
                if d.code == "INVALID_ARGUMENT" && d.cause.as_ref() == "XPath2.0/FORX0001"),
                "{ample:?}"
            );
        }
    }
}

// The fixed pattern-source cap and XPath FORX0001 are domain diagnostics.
#[test]
fn regex_source_and_flag_domains_preserve_diagnostics() {
    use feelite::Environment;
    let env = Environment::new(["p", "f"]).unwrap();
    for (pattern, flags) in [
        ("a".repeat(16_385), "x"),
        (format!("a{}", " ".repeat(16_383)), "z"),
        (format!("a{}", " ".repeat(16_383)), "x"),
    ] {
        let input = env
            .prepare_input([
                ("p", Value::String(pattern.clone().into())),
                ("f", Value::String(flags.into())),
            ])
            .unwrap();
        let program = env.compile(r#"matches("a",p,f)"#).unwrap();
        let ordinary = program.evaluate_prepared(&input).unwrap();
        if pattern.len() > 16_384 {
            {
                let outcome = ordinary;
                assert!(matches!(outcome, EvaluationOutcome::Invalid { error, .. }
                    if error.code == "SUBSET_UNSUPPORTED"));
            }
        } else if flags == "z" {
            {
                let outcome = ordinary;
                assert!(matches!(outcome, EvaluationOutcome::NullWithError(d)
                    if d.code == "INVALID_ARGUMENT" && d.cause.as_ref() == "XPath2.0/FORX0001"));
            }
        } else {
            assert!(matches!(
                ordinary,
                EvaluationOutcome::Value(Value::Boolean(true))
            ));
        }
    }
}

// Rejected exponents precede zero handling; positive integer powers of zero are zero, and 0**0
// is outside the subset.
#[test]
fn integer_power_keeps_results_and_domain_errors() {
    let nontrivial = compile("2**7").unwrap();
    for (source, expected) in [
        ("2**0", "1"),
        ("2**0.000", "1"),
        ("0**2", "0"),
        ("null**2", "null"),
        ("null**null", "null"),
    ] {
        let program = compile(source).unwrap();
        let actual = program.evaluate().unwrap();
        assert!(
            matches!(actual, EvaluationOutcome::Value(v)
            if v.to_json().unwrap()==expected.as_bytes()),
            "{source}"
        );
    }
    for source in ["0**0.5", "2**0.5", "null**0.5", "2**1000000000"] {
        let program = compile(source).unwrap();
        let actual = program.evaluate().unwrap();
        assert!(
            matches!(actual, EvaluationOutcome::NullWithError(d)
            if d.code == "INVALID_ARGUMENT"),
            "{source}"
        );
    }
    let program = compile("0**0").unwrap();
    let zero = program.evaluate().unwrap();
    assert!(matches!(zero, EvaluationOutcome::Invalid {error,..}
        if error.code == "SUBSET_UNSUPPORTED"));
    assert_eq!(
        nontrivial.evaluate_value().unwrap().to_json().unwrap(),
        b"128"
    );
}

// Exact arithmetic with zero includes the product of valid numeric operands.
#[test]
fn exact_zero_arithmetic_keeps_values_and_errors() {
    for (source, expected) in [
        ("0+0", "0"),
        ("0-0", "0"),
        ("0*2", "0"),
        ("2*0", "0"),
        ("product([2,0])", "0"),
        ("product([0,2])", "0"),
        ("0+2", "2"),
        ("2-0", "2"),
        ("0-2", "-2"),
    ] {
        let program = compile(source).unwrap();
        let actual = program.evaluate().unwrap();
        assert!(
            matches!(actual, EvaluationOutcome::Value(v)
            if v.to_json().unwrap()==expected.as_bytes()),
            "{source}"
        );
    }
    // An invalid factor is not silently erased by a zero.
    let program = compile("product([0,1,null])").unwrap();
    let invalid = program.evaluate().unwrap();
    assert!(matches!(invalid, EvaluationOutcome::NullWithError(d) if d.code=="INVALID_ARGUMENT"));
}

// Preserve the exact representable sample root.
#[test]
fn stddev_of_exact_scaled_samples_preserves_the_root() {
    use feelite::{Environment, EvaluationContext, EvaluationOptions, Value};

    let environment = Environment::new(["xs"]).unwrap();
    let program = environment.compile("stddev(xs)").unwrap();
    let context = EvaluationContext::new();
    for unit in [1_i64, 1000] {
        // For 255 copies of 1 and one 17, n*Σx²−(Σx)² = n*(n−1).
        // Uniform scaling by unit therefore gives sample stddev unit.
        let mut rows = vec![Value::from(unit); 255];
        rows.push(Value::from(17 * unit));
        let input = environment
            .prepare_input([("xs", Value::new_list(rows).unwrap())])
            .unwrap();
        let result = program
            .evaluate_with_options(Some(&input), &context, EvaluationOptions::default())
            .unwrap();
        assert!(matches!(result, EvaluationOutcome::Value(v)
            if v.as_number().unwrap().to_decimal_text(41).unwrap() == unit.to_string()));
    }
}

// Exact floor modulo at the full internal exponent gap.
#[test]
fn modulo_preserves_exact_remainder_at_full_exponent_distance() {
    let mut rows = vec!["p0:10".to_string(), "n0:0.1".to_string()];
    for i in 1..=63 {
        let previous = i - 1;
        if i <= 62 {
            rows.push(format!("p{i}:p{previous}*p{previous}"));
        }
        rows.push(format!("n{i}:n{previous}*n{previous}"));
    }
    let product = (0..=62)
        .rev()
        .map(|i| format!("p{i}"))
        .collect::<Vec<_>>()
        .join("*");
    rows.push(format!("h:{product}"));
    // The positive exponent is 2^63−1 and the negative one −2^63.
    // Since 10^k mod 3 is 1, the remainder equals n63 exactly.
    // Divide before publication to keep the witness in the public range.
    rows.push("r:modulo(h,3*n63)/n63".to_string());
    let source = format!("{{{}}}.r", rows.join(","));
    let value = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.to_json().unwrap(), b"1");
}

#[test]
fn generated_numeric_work_finishes_at_default_limits() {
    use feelite::RuntimeFailure;

    let mut sample = 0x8317_4ad5_20e2_3b09_u64;
    for index in 0..240 {
        sample = sample
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        let a = sample % 100 + 1;
        let b = (sample >> 32) % 99 + 1;
        let source = match index % 10 {
            0 => format!("number(\"{a}.{b}\")"),
            1 => format!("sqrt({a}.{b})"),
            2 => format!("exp(-{a}.{b})"),
            3 => format!("log({a}.{b})"),
            4 => format!("{a}**-{}", b % 7),
            5 => format!("divround({a}.{b},{b})"),
            6 => format!("modulo({a}.{b},{b})"),
            7 => format!("mean([{a}.{b},{b},{a}])"),
            8 => format!("stddev([{a}.{b},{b},{a}])"),
            _ => format!("count(for i in 1..{a} return exp(-{b}))"),
        };
        match compile(&source).unwrap().evaluate() {
            Ok(EvaluationOutcome::Value(_)) => {}
            Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT" => {}
            other => panic!("{source}: {other:?}"),
        }
    }
}

// Builtin integer-slot conversions apply independently of the other arguments.
#[test]
fn fractional_integer_slots_precede_unrelated_argument_diagnostics() {
    for (source, operation) in [
        ("floor(null,0.5)", "floor"),
        ("ceiling(null,0.5)", "ceiling"),
        ("round up(null,0.5)", "round up"),
        ("round down(null,0.5)", "round down"),
        ("round half up(null,0.5)", "round half up"),
        ("round half down(null,0.5)", "round half down"),
        ("decimal(null,0.5)", "decimal"),
        (r#"decimal("a",0.5)"#, "decimal"),
        (r#"floor("a",0.5)"#, "floor"),
        ("sublist(null,1.5)", "sublist"),
        ("sublist(null,1,1.5)", "sublist"),
        ("sublist([1,2],null,1.5)", "sublist"),
        ("insert before(null,1.5,1)", "insert before"),
        ("remove(null,1.5)", "remove"),
        ("list replace(null,1.5,1)", "list replace"),
        ("substring(null,1.5)", "substring"),
        ("substring(1,1.5)", "substring"),
        ("substring(null,1,1.5)", "substring"),
        ("floor(1,0.5)", "floor"),
        (r#"sublist("a",1.5)"#, "sublist"),
        ("insert before([1],1.5,null)", "insert before"),
    ] {
        let actual = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&actual, EvaluationOutcome::Invalid { error, .. }
                if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == operation),
            "{source}: {actual:?}"
        );
    }
}

#[test]
fn integer_slot_precedence_does_not_change_other_diagnostics() {
    // The integer-slot rule does not change range-endpoint or nonnumeric errors.
    for (source, code) in [
        ("for i in null..1.5 return i", "TYPE_MISMATCH"),
        (r#"floor(1,"a")"#, "TYPE_MISMATCH"),
        ("decimal(null,1)", "INVALID_ARGUMENT"),
        ("floor(1,6177)", "INVALID_ARGUMENT"),
    ] {
        let actual = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&actual, EvaluationOutcome::NullWithError(error) if error.code == code),
            "{source}: {actual:?}"
        );
    }
    // Retain null propagation for filter targets and non-fractional scales.
    for source in ["null[1.5]", "floor(null,6177)"] {
        let actual = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(actual, EvaluationOutcome::Value(Value::Null)),
            "{source}: {actual:?}"
        );
    }
    for (source, expected) in [
        ("floor(12.75,1.0)", b"12.7".as_slice()),
        ("sublist([1,2],1.0,null)", b"[1,2]"),
        ("sublist([1,2],1.0,1.0)", b"[1]"),
        (r#"substring("abc",2.0,null)"#, br#""bc""#),
        (r#"substring("abc",2.0,1.0)"#, br#""b""#),
        ("list replace([1,2],2.0,3)", b"[1,3]"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json().unwrap(), expected, "{source}");
    }
}
