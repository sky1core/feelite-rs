// SPDX-License-Identifier: Apache-2.0

use feelite::{EvaluationOutcome, Value};

fn exact_number(source: &str) -> String {
    let outcome = feelite::compile(source).unwrap().evaluate().unwrap();
    let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
        panic!("{source}: {outcome:?}");
    };
    result.to_decimal_text().unwrap()
}

#[test]
fn sum_mean_and_even_median_apply_the_bound_after_accumulation() {
    let programs = [
        ("sum([1,T,T,-T,-T])", "1"),
        ("sum([1,T,-T,T,-T])", "1"),
        ("sum([-T,1,T,-T,T])", "1"),
        ("mean([1,T,T,-T,-T])", "0.2"),
        ("mean([-T,1,T,-T,T])", "0.2"),
    ];
    for (expression, expected) in programs {
        let source = format!("{{p:2**126, T:p*p, result:{expression}}}.result");
        assert_eq!(exact_number(&source), expected, "{expression}");
    }
    for expression in ["sum([T,T,-T])=T", "median([T,T])=T"] {
        let source = format!("{{p:2**126, T:p*p, result:{expression}}}.result");
        assert!(matches!(
            feelite::compile(&source).unwrap().evaluate(),
            Ok(EvaluationOutcome::Value(Value::Boolean(true)))
        ));
    }

    let positives = ["T"; 16].join(",");
    let negatives = ["-T"; 16].join(",");
    let source = format!("{{p:2**126,T:p*p,result:sum([{positives},1,{negatives}])}}.result");
    assert_eq!(exact_number(&source), "1");
    assert!(matches!(
        feelite::compile("{p:2**126, T:p*p, result:sum([T,T])*0}.result")
            .unwrap()
            .evaluate(),
        Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "sum"
    ));
}

fn exponent_limits() -> String {
    let q = format!("0.{}1", "0".repeat(37));
    format!("{{q:{q},tiny:q*q,h:ceiling(1,-75),b:10**37*10**37")
}

#[test]
fn sum_cancels_distant_terms_before_deciding_alignment() {
    let prefix = exponent_limits();
    for expression in [
        "sum([h,tiny,-h])=tiny",
        "sum([h,-h,tiny])=tiny",
        "sum([tiny,-h,h])=tiny",
        "{mh:99999999999999999999999999999999999999*(10**37*10),result:sum([mh,tiny,-mh])=tiny}.result",
    ] {
        let source = format!("{prefix},result:{expression}}}.result");
        let actual = feelite::compile(&source).unwrap().evaluate();
        assert!(
            matches!(&actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
            "{expression}: {actual:?}",
        );
    }

    // Exact sum cannot store the surviving groups' joint coefficient,
    // rather than needing alignment work merely to discover that limit.
    // Sum and '+' use the same exact storage domain.
    for (expression, operation) in [
        ("(tiny+1)", "+"),
        ("sum([tiny,1])", "sum"),
        ("sum([h,tiny])", "sum"),
        ("sum([tiny,h,1])", "sum"),
        (
            "sum([99999999999999999999999999999999999999*(10**37*10),tiny])",
            "sum",
        ),
    ] {
        let source = format!("{prefix},result:{expression}*0}}.result");
        let program = feelite::compile(&source).unwrap();
        let Ok(EvaluationOutcome::NullWithError(d)) = program.evaluate() else {
            panic!("expected overflow in {expression}");
        };
        assert_eq!(d.code, "NUMBER_OVERFLOW");
        assert_eq!(d.operation.as_ref(), operation);
        assert_eq!(&source[d.span.start..d.span.end], expression);
        assert!(
            matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(observed)) if observed == d)
        );
    }

    for expression in ["mean([tiny,1])", "median([tiny,1])"] {
        let source = format!("{prefix},result:{expression}}}.result");
        let actual = feelite::compile(&source).unwrap().evaluate();
        assert!(
            matches!(&actual, Ok(EvaluationOutcome::Value(Value::Number(n)))
                    if n.to_decimal_text().unwrap() == "0.5"),
            "{expression}: {actual:?}",
        );
    }
}

#[test]
fn sparse_cancellation_also_groups_overlapping_nonidentical_exponents() {
    // 5b + 5b cancels -10b despite their different normalized exponents.
    // A subsequent comparison keeps the very small result internal.
    let prefix = exponent_limits();
    let source = format!("{prefix},result:sum([5*b,tiny,-(10*b),5*b])=tiny}}.result");
    let actual = feelite::compile(&source).unwrap().evaluate();
    assert!(
        matches!(&actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
        "{actual:?}",
    );
}

#[test]
fn lower_groups_with_trailing_zeros_align_before_final_storage() {
    let source = format!(
        "{},result:sum([(h-1)*tiny,tiny,10**22])=(10**23+1)*0.1}}.result",
        exponent_limits()
    );
    assert!(matches!(
        feelite::compile(&source).unwrap().evaluate(),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
}

#[test]
fn mean_keeps_the_ninth_aligned_word_before_public_rounding() {
    use feelite::{Declaration, Environment, Shape};

    let environment = Environment::from_declarations_with_automatic_rounding_scale(
        [Declaration::new("x", Shape::number())],
        0,
    )
    .unwrap();
    let largest = Value::new_number(&"9".repeat(38)).unwrap();
    let input = environment.prepare_input([("x", largest)]).unwrap();
    let q = format!("0.{}1", "0".repeat(37));
    for (large_samples, expected) in [
        (134, "99259259259259259259259259259259259257"),
        (135, "99264705882352941176470588235294117645"),
        (136, "99270072992700729927007299270072992699"),
    ] {
        let samples = vec!["large"; large_samples].join(",");
        let source = format!(
            "{{q:{q},tiny:q*q,large:x*x,factor:10000000000000000000,\
             result:divround(mean([tiny,{samples}]),factor*factor)}}.result"
        );
        let program = environment.compile(&source).unwrap();
        let result = program.evaluate_prepared_value(&input).unwrap();
        let text = result.as_number().unwrap().to_decimal_text().unwrap();
        assert_eq!(text, expected, "large samples={large_samples}");
    }
}
