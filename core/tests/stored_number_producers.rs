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
            .is_ok_and(|value| value.as_number().unwrap().to_decimal_text(78).unwrap() == expected)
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
    let result = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(result.as_str(), Some("0.3333333333333333333"));
}

#[test]
fn exact_product_with_identity_preserves_value_at_maximum_stored_exponent() {
    // a62 = 10^(2^62), q = 10^(2^62 - 1), and h = 10^MAX.
    // v equals 10 * 10^MAX and fits with its final zero retained.
    // Only the last zero is published and both forms must produce it.
    let mut prefix = String::from("{a0:10");
    for i in 1..=62 {
        prefix.push_str(&format!(",a{i}:a{}*a{}", i - 1, i - 1));
    }
    prefix.push_str(",q:a62*0.1,h:a62*q,v:5*h+5*h,result:");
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
        assert_eq!(
            output.as_number().unwrap().to_decimal_text(78).unwrap(),
            "0"
        );
    }
}

#[test]
fn producers_accept_the_same_values_on_both_sides_of_exponent_padding() {
    let mut upper = String::from("{a0:10");
    for i in 1..=62 {
        upper.push_str(&format!(",a{i}:a{}*a{}", i - 1, i - 1));
    }
    upper.push_str(",q:a62*0.1,h:a62*q,v:5*h+5*h,check:");
    for identity in [
        "v+0=v",
        "mean([v,v])=v",
        "median([v,v])=v",
        "sqrt(v)=a62",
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

    let mut lower = String::from("{a0:0.1");
    for i in 1..=63 {
        lower.push_str(&format!(",a{i}:a{}*a{}", i - 1, i - 1));
    }
    lower.push_str(",v:a63,w:v*10,check:");
    for identity in [
        "v+0=v",
        "w*0.1=v",
        "sum([v,0])=v",
        "product([w,0.1])=v",
        "sqrt(v)=0",
        "stddev([0,v,2*v])=0",
        "modulo(v,2*v)=v",
        "v**1=0",
        // exp(10^i64::MIN) lies strictly between 1 and 1+10^-100; these are
        // the scale-19 grid points less than two quanta away.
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
            value.as_number().unwrap().to_decimal_text(78).unwrap(),
            "1",
            "{source}",
        );
    }
}

fn exponent_boundary_bindings() -> String {
    let mut prefix = String::from("{t0:0.1,b0:10");
    for i in 1..=63 {
        prefix.push_str(&format!(",t{i}:t{}*t{}", i - 1, i - 1));
        if i <= 62 {
            prefix.push_str(&format!(",b{i}:b{}*b{}", i - 1, i - 1));
        }
    }
    prefix.push_str(",q:b62*0.1,h:b62*q,v:5*h+5*h,p:2**126,T:p*p*8,result:");
    prefix
}

#[test]
fn division_and_floor_accept_representable_exponent_padding() {
    let prefix = exponent_boundary_bindings();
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
        assert_eq!(
            number.as_number().unwrap().to_decimal_text(78).unwrap(),
            "0"
        );
    }
}

#[test]
fn exact_product_checks_only_its_final_normalized_coefficient_and_exponent() {
    let prefix = exponent_boundary_bindings();
    for (expression, expected) in [
        // The negative and positive exponents cancel to -2 in every order.
        ("product([t63,t63,h,h])", "0.01"),
        ("product([h,h,t63,t63])", "0.01"),
        ("product(t63,h,t63,h)", "0.01"),
        ("product([h,-t63,-h,t63])", "0.01"),
        // T=2^255; T*2 would need 257 bits before the factor of five
        // from the other operand moves one pair to the decimal exponent.
        ("div(product([T,2,5,1]),T)", "10"),
        ("div(product([5,T,1,2]),T)", "10"),
        ("div(product([-2,-T,5,1]),T)", "10"),
        ("product([T,2,3,0])", "0"),
        ("product([0,T,2,3])", "0"),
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
            number.as_number().unwrap().to_decimal_text(78).unwrap(),
            expected,
            "{expression}"
        );
    }
}
