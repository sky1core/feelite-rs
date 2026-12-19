// SPDX-License-Identifier: Apache-2.0

use feelite::compile;

fn check_followons(producer: &str, expected: &str) {
    let mut incorrect = Vec::new();
    for source in [
        format!("{producer} + 0"),
        format!("{producer} - 0"),
        format!("{producer} * 1"),
        format!("sum([{producer}, 0])"),
        format!("product([{producer}, 1])"),
    ] {
        let outcome = compile(&source).unwrap().evaluate_value();
        if !outcome
            .as_ref()
            .is_ok_and(|value| value.as_number().unwrap().to_decimal_text().unwrap() == expected)
        {
            incorrect.push((source, outcome));
        }
    }
    assert!(incorrect.is_empty(), "{incorrect:#?}");
}

#[test]
fn padded_modulo_remains_a_valid_input_to_exact_arithmetic() {
    let one = format!("1.{}", "0".repeat(38));
    check_followons(&format!("modulo(-((0.5 * {one}) * {one}), 999)"), "998.5");
}

#[test]
fn padded_mean_remains_a_valid_input_to_exact_arithmetic() {
    let one = format!("1.{}", "0".repeat(38));
    check_followons(&format!("mean([((0.5 * {one}) * {one}), 1000])"), "500.25");
}

#[test]
fn padded_median_remains_a_valid_input_to_exact_arithmetic() {
    let one = format!("1.{}", "0".repeat(38));
    check_followons(
        &format!("median([((0.5 * {one}) * {one}), 1000])"),
        "500.25",
    );
}

#[test]
fn padded_stddev_remains_a_valid_input_to_exact_arithmetic() {
    let one = format!("1.{}", "0".repeat(38));
    let a = format!("((0.5 * {one}) * {one})");
    check_followons(&format!("stddev([{a}, {a} + 1000, {a} + 2000])"), "1000");
}

#[test]
fn mean_accepts_an_overwide_nonterminating_intermediate() {
    let step = format!("0.{}1", "0".repeat(37));
    let source = format!("string(mean([1, ({step} * {step}) * {step}, 0]))");
    let feelite::ValueEvaluationError::Diagnostic(err) =
        compile(&source).unwrap().evaluate_value().unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(err.code, "NUMBER_OVERFLOW");
    assert_eq!(err.operation.as_ref(), "*");
    let source = format!("string(mean([1, {step} * {step}, 0]))");
    let result = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(result.as_str(), Some("0.3333333333333333333"));
}

#[test]
fn exact_product_with_identity_preserves_value_at_maximum_stored_exponent() {
    let prefix = "{w:10**37*10**37,v:5*w+5*w,result:";
    for expression in [
        "v*0",
        "v*1*0",
        "product([v,1])*0",
        "sum([v,0])*0",
        "(v/1)*0",
        "divround(v,1)*0",
    ] {
        let source = format!("{prefix}{expression}}}.result");
        let output = compile(&source).unwrap().evaluate_value().unwrap();
        assert_eq!(output.as_number().unwrap().to_decimal_text().unwrap(), "0");
    }
}

#[test]
fn producers_accept_the_same_values_on_both_sides_of_exponent_padding() {
    let upper = "{a:2*10**37,h:ceiling(1,-73),v:20*h+20*h,check:";
    for identity in [
        "v+0=v",
        "mean([v,v])=v",
        "median([v,v])=v",
        "sqrt(v)=a",
        "stddev([0,v,2*v])=v",
        "modulo(v,2*v)=v",
        "decimal(v,38)=v",
    ] {
        let source = format!("{upper}{identity}}}.check");
        assert_eq!(
            compile(&source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .as_bool(),
            Some(true),
            "{identity}",
        );
    }

    let lower = "{q:0.00000000000000000000000000000000000001,v:q*q,w:v*10,check:";
    for identity in [
        "v+0=v",
        "w*0.1=v",
        "sum([v,0])=v",
        "product([w,0.1])=v",
        "sqrt(v)=0",
        "stddev([0,v,2*v])=0",
        "modulo(v,2*v)=v",
        "v**1=0",
        "0.9999999999999999999<=exp(v) and exp(v)<=1.0000000000000000002",
    ] {
        let source = format!("{lower}{identity}}}.check");
        assert_eq!(
            compile(&source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .as_bool(),
            Some(true),
            "{identity}",
        );
    }
}

#[test]
fn rounded_power_quantize_and_sign_producers_share_result_storage() {
    let env = feelite::Environment::from_declarations_with_automatic_rounding_scale([], 1).unwrap();
    for source in [
        "0.96**1",
        "1**1",
        "decimal(0.96,1)",
        "round up(0.91,1)",
        "round down(1.04,1)",
        "round half up(0.96,1)",
        "round half down(0.96,1)",
        "floor(1.04,1)",
        "ceiling(0.96,1)",
        "abs(-1.00)",
        "-(-1.0)",
    ] {
        let value = env.compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            "1",
            "{source}",
        );
    }
}

#[test]
fn division_and_floor_accept_representable_exponent_padding() {
    let prefix = "{h:ceiling(1,-73),v:50*h+50*h,result:";
    for expression in [
        "div(v,1)*0",
        "div(h,0.1)*0",
        "(h/0.1)*0",
        "divround(h,0.1)*0",
        "divround(5*h,0.5)*0",
        "div(h,0.01)*0",
        "floor(h/0.1)*0",
    ] {
        let source = format!("{prefix}{expression}}}.result");
        let actual = compile(&source).unwrap().evaluate_value();
        let number = actual.unwrap_or_else(|err| panic!("{expression}: {err:?}"));
        assert_eq!(number.as_number().unwrap().to_decimal_text().unwrap(), "0");
    }
}

#[test]
fn exact_product_checks_only_its_final_normalized_coefficient_and_exponent() {
    let prefix = concat!(
        "{q:0.00000000000000000000000000000000000001,t:q*q,h:ceiling(1,-75),",
        "p:2**126,T:p*p*0.1,result:",
    );
    for (expression, expected) in [
        // The negative and positive exponents cancel to -2 in every order.
        ("product([t,t,h,h])", "0.01"),
        ("product([h,h,t,t])", "0.01"),
        ("product(t,h,t,h)", "0.01"),
        ("product([h,-t,-h,t])", "0.01"),
        ("div(product([T,32,0.3125,1]),T)", "10"),
        ("div(product([0.3125,T,1,32]),T)", "10"),
        ("div(product([-32,-T,0.3125,1]),T)", "10"),
        ("product([T,32,3,0])", "0"),
        ("product([0,T,32,3])", "0"),
        // The third coefficient product exceeds 256 bits before the zero is read.
        (
            "product([99999999999999999999999999999999999999,99999999999999999999999999999999999999,99999999999999999999999999999999999999,0])",
            "0",
        ),
    ] {
        let source = format!("{prefix}{expression}}}.result");
        let actual = compile(&source).unwrap().evaluate_value();
        let number = actual.unwrap_or_else(|err| panic!("{expression}: {err:?}"));
        assert_eq!(
            number.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{expression}"
        );
    }
}
