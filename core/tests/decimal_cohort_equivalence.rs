// SPDX-License-Identifier: Apache-2.0
use feelite::{
    Environment, EvaluationContext, EvaluationOptions, EvaluationOutcome, PreparedInput, Program,
    RuntimeFailure, Value, compile,
};
fn padded(text: &str, extra: usize) -> String {
    if extra == 0 {
        return text.to_owned();
    }
    format!(
        "{text}{}{}",
        if text.contains('.') { "" } else { "." },
        "0".repeat(extra)
    )
}
// Different written cohorts represent the same logical operands. Work limits apply equally to
// different spellings of the same input under one evaluator.
#[test]
fn decimal_cohorts_preserve_values_and_admission() {
    let env = Environment::new(["x", "y"]).unwrap();
    let specs = [
        ("x+y", "4.25", "3", "7.25"),
        ("x-y", "4.25", "3", "1.25"),
        ("x*y", "4.25", "3", "12.75"),
        ("x/y", "3", "8", "0.375"),
        ("div(x,y)", "3", "8", "0.375"),
        ("divround(x,y)", "3", "8", "0.375"),
        ("modulo(x,y)", "-13.5", "4", "2.5"),
        ("x**y", "1.25", "-2", "0.64"),
        ("sqrt(x)", "4", "0", "2"),
        ("log(x)", "1", "0", "0"),
        ("exp(x)", "0", "0", "1"),
        ("stddev([x,y,1])", "4", "7", "3"),
        ("mean([x,y,-x])", "6.5", "3", "1"),
        ("sum([x,y,-x])", "6.5", "3", "3"),
        ("product([x,y,0.2])", "5", "-3", "-3"),
        ("min([x,y])", "5", "-3", "-3"),
        ("max([x,y])", "5", "-3", "5"),
        ("abs(x)", "-7.5", "0", "7.5"),
        ("floor(x)", "-7.5", "0", "-8"),
        ("round half up(x)", "7.5", "0", "8"),
        ("string(x)", "1.25", "0", "\"1.25\""),
        ("number(string(x))", "1.25", "0", "1.25"),
    ];
    for (source, x, y, expected) in specs {
        let program = env.compile(source).unwrap();
        let prepare = |a, b| {
            env.prepare_input([
                ("x", Value::new_number(&padded(x, a)).unwrap()),
                ("y", Value::new_number(&padded(y, b)).unwrap()),
            ])
            .unwrap()
        };
        let input = prepare(0, 0);
        let baseline = thresholds(source, &program, Some(&input), Some(expected));
        for zeros in [1, 2, 7, 17, 31] {
            for (a, b) in [(zeros, 0), (0, zeros), (zeros, zeros)] {
                let input = prepare(a, b);
                assert_eq!(
                    thresholds(source, &program, Some(&input), Some(expected)),
                    baseline,
                    "{source}: decimal padding {a}/{b}",
                );
            }
        }
    }
}

type Boundaries = ([i64; 6], Vec<u8>);

fn thresholds(
    case: &str,
    program: &Program,
    input: Option<&PreparedInput>,
    expected: Option<&str>,
) -> Boundaries {
    let context = EvaluationContext::new();
    let attempt = |options| match program.evaluate_with_options(input, &context, options) {
        Ok(EvaluationOutcome::Value(value)) => Some(value.to_json().unwrap()),
        Err(RuntimeFailure::Diagnostic(diagnostic)) if diagnostic.code == "RESOURCE_LIMIT" => None,
        other => panic!("{case}: unexpected {other:?} at {options:?}"),
    };
    let baseline = attempt(EvaluationOptions::default()).expect(case);
    if let Some(expected) = expected {
        assert_eq!(baseline, expected.as_bytes(), "{case}");
    }
    let bounds = [
        ("steps", 100_000),
        ("string bytes", 65_536),
        ("call depth", 128),
        ("items", 100_000),
        ("value bytes", 1 << 20),
        ("operation units", 1 << 20),
    ]
    .map(|(axis, default)| {
        let permits = |limit| {
            let mut options = EvaluationOptions::default();
            match axis {
                "steps" => options.max_steps = limit,
                "string bytes" => options.max_string_bytes = limit,
                "call depth" => options.max_call_depth = limit,
                "items" => options.max_items = limit,
                "value bytes" => options.max_value_bytes = limit,
                _ => options.max_operation_units = limit,
            }
            let value = attempt(options);
            if let Some(ref value) = value {
                assert_eq!(value, &baseline, "{case}: {axis} at {limit}");
            }
            value.is_some()
        };
        let (mut lower, mut upper) = (1, default);
        assert!(permits(upper), "{case} at default {axis}");
        while lower < upper {
            let middle = lower + (upper - lower) / 2;
            if permits(middle) {
                upper = middle;
            } else {
                lower = middle + 1;
            }
        }
        lower
    });
    (bounds, baseline)
}

#[test]
fn mean_and_even_median_admit_equal_cohorts_at_the_same_work_boundary() {
    for name in ["mean", "median"] {
        let mut baseline = None;
        for text in [
            "1".to_owned(),
            "1.0".to_owned(),
            padded("1", 37),
            padded("1", 38),
        ] {
            let source = format!("{name}([{text},3])");
            let program = compile(&source).unwrap();
            let observed = thresholds(&source, &program, None, Some("2"));
            if let Some(ref baseline) = baseline {
                assert_eq!(&observed, baseline, "{source}");
            } else {
                baseline = Some(observed);
            }
        }
    }
}

#[test]
fn alternate_decimal_cohorts_have_identical_public_admission() {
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
        assert_eq!(
            thresholds(a, &compile(a).unwrap(), None, None),
            thresholds(b, &compile(b).unwrap(), None, None),
            "{a} versus {b}",
        );
    }
    let env = Environment::new(["x", "text"]).unwrap();
    let source =
        r#"{f:function() substring before(text, "!"), g:function() [f(),sqrt(x)], r:g()}.r"#;
    let program = env.compile(source).unwrap();
    let expected = format!(r#"["{}",2]"#, "a".repeat(8192));
    let [a, b] = ["4".to_owned(), padded("4", 38)].map(|text| {
        let input = env
            .prepare_input([
                ("x", Value::new_number(&text).unwrap()),
                (
                    "text",
                    Value::new_string(("a".repeat(8192) + "!").as_bytes()).unwrap(),
                ),
            ])
            .unwrap();
        thresholds(&text, &program, Some(&input), Some(&expected))
    });
    assert_eq!(a, b);
}

// Each occurrence counts, regardless of shared backing.
#[test]
fn repeated_and_independent_prepared_lists_admit_equally() {
    for text in [b"payload".to_vec(), vec![b'x'; 8192]] {
        let separate = || {
            Value::new_list((0..12).map(|_| Value::new_string(&text).unwrap()).collect()).unwrap()
        };
        let shared = Value::new_list(vec![Value::new_string(&text).unwrap(); 12]).unwrap();
        let admission = |env: &Environment, value| {
            let program = env.compile("count(value)").unwrap();
            let input = env.prepare_input([("value", value)]).unwrap();
            thresholds("count(value)", &program, Some(&input), Some("12"))
        };
        let env = Environment::new(["value"]).unwrap();
        let first = admission(&env, shared.clone());
        assert_eq!(admission(&env, shared), first);
        assert_eq!(admission(&env, separate()), first);
        assert_eq!(
            admission(&Environment::new(["value"]).unwrap(), separate()),
            first
        );
    }
}
