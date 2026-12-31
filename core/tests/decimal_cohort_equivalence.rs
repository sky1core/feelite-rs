// SPDX-License-Identifier: Apache-2.0
use feelite::{
    Environment, EvaluationContext, EvaluationOutcome, PreparedInput, Program, Value, compile,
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
        let baseline = public_value(source, &program, Some(&input), Some(expected));
        for zeros in [1, 2, 7, 17, 31] {
            for (a, b) in [(zeros, 0), (0, zeros), (zeros, zeros)] {
                let input = prepare(a, b);
                assert_eq!(
                    public_value(source, &program, Some(&input), Some(expected)),
                    baseline,
                    "{source}: decimal padding {a}/{b}",
                );
            }
        }
    }
}

fn public_value(
    case: &str,
    program: &Program,
    input: Option<&PreparedInput>,
    expected: Option<&str>,
) -> Vec<u8> {
    let context = EvaluationContext::new();
    let Ok(EvaluationOutcome::Value(value)) = program.evaluate_with_context(input, &context) else {
        panic!("{case}: expected a value")
    };
    let baseline = value.to_json(usize::MAX).unwrap();
    if let Some(expected) = expected {
        assert_eq!(baseline, expected.as_bytes(), "{case}");
    }
    let direct = match input {
        Some(input) => program.evaluate_prepared_value(input),
        None => program.evaluate_value(),
    }
    .unwrap();
    assert_eq!(direct.to_json(usize::MAX).unwrap(), baseline, "{case}");
    baseline
}

#[test]
fn mean_and_even_median_admit_equal_cohorts() {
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
            let observed = public_value(&source, &program, None, Some("2"));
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
            public_value(a, &compile(a).unwrap(), None, None),
            public_value(b, &compile(b).unwrap(), None, None),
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
        public_value(&text, &program, Some(&input), Some(&expected))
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
            public_value("count(value)", &program, Some(&input), Some("12"))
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
