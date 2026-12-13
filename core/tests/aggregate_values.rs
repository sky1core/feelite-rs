// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;
use feelite::{
    Environment, EvaluationContext, EvaluationOptions, EvaluationOutcome, EvaluationStop,
    RuntimeFailure, Value, compile,
};

fn run(source: &str, scale: i32) -> EvaluationOutcome {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], scale).unwrap();
    env.compile(source).unwrap().evaluate().unwrap()
}

fn rendered(value: Value) -> String {
    String::from_utf8(value.to_json().unwrap()).unwrap()
}

fn assert_value(source: &str, scale: i32, expected: &str) {
    let EvaluationOutcome::Value(value) = run(source, scale) else {
        panic!("{source}: expected {expected}");
    };
    assert_eq!(rendered(value), expected, "{source}");
}

#[test]
fn aggregate_preparation_covers_maximum_decimal_padding() {
    let source = "{b:10000000000000000000000000000000000000, x:b*b*1000, r:mean([x,-x,3])}.r";
    let value = compile(source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_number().unwrap().to_decimal_text(41).unwrap(), "1");

    let source = source.replace("mean(", "sum(");
    let value = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_number().unwrap().to_decimal_text(41).unwrap(), "3");
}

#[test]
fn numeric_order_aggregates_preserve_full_width_values() {
    let environment = Environment::new(["x"]).unwrap();
    let integer = "10000000000000000000000000000000000007";
    for rows in [4, 65] {
        let input = environment
            .prepare_input([(
                "x",
                Value::new_list(vec![Value::new_number(integer).unwrap(); rows]).unwrap(),
            )])
            .unwrap();
        for (source, expected) in [
            ("min(x)", integer.to_owned()),
            ("max(x)", integer.to_owned()),
            ("median(x)", integer.to_owned()),
            ("mode(x)", format!("[{integer}]")),
        ] {
            let value = environment
                .compile(source)
                .unwrap()
                .evaluate_prepared_value(&input)
                .unwrap();
            assert_eq!(value.to_json().unwrap(), expected.as_bytes());
        }
    }
}

#[test]
fn stddev_checks_cancellation_at_the_boundary() {
    let program = compile("stddev(1,2)").unwrap();
    let (context, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_options(None, &context, Default::default()),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled))
    ));
}

#[test]
fn sum_mean_and_even_median_use_the_source_aggregation_path() {
    for (source, expected) in [
        ("sum([4,2,0])", "6"),
        ("mean([4,2,0])", "2"),
        ("median([4,2])", "3"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(rendered(value), expected, "{source}");
    }
}

#[test]
fn sum_of_repeated_large_intermediates_reaches_its_consumer() {
    let source = "{x:10000000000000000000000000000000000000*10, result:sum(for i in 1..32 return x)*0}.result";
    let EvaluationOutcome::Value(result) = run(source, 19) else {
        panic!("sum should return a value to its consuming multiplication");
    };
    assert_eq!(rendered(result), "0");
}

#[test]
fn surviving_exponent_bands_are_sized_after_exact_cancellation() {
    // exact cancellation of the first two terms
    // leaves (1 + 10^-128)/4 → 0.25 at scale 19.
    let mut source = String::from("{a0:0.1");
    for i in 1..=63 {
        source.push_str(&format!(",a{i}:a{}*a{}", i - 1, i - 1));
    }
    source.push_str(",result:mean([a63,-a63,a7,1])}.result");
    let EvaluationOutcome::Value(result) = run(&source, 19) else {
        panic!("the two surviving bands fit despite cancellation across the i64 range");
    };
    assert_eq!(rendered(result), "0.25");
}

#[test]
fn aggregate_builtins_return_expected_values() {
    for (name, expected) in [
        ("min", "0"),
        ("max", "4"),
        ("sum", "6"),
        ("mean", "2"),
        ("product", "0"),
        ("median", "2"),
        ("stddev", "2"),
        ("mode", "[0,2,4]"),
    ] {
        let source = format!("{name}([0,2,4])");
        let EvaluationOutcome::Value(result) = run(&source, 19) else {
            panic!("{source} did not produce an aggregate value");
        };
        assert_eq!(rendered(result), expected, "{source}");
    }
}

#[test]
fn borrowed_aggregates_publish_the_actual_coefficient() {
    let m = "9".repeat(38);
    for (source, expected) in [
        (format!("sum([{m}*{m}, -({m}*{m}), 3])"), "3"),
        (format!("product([{m}, {m}, 0])"), "0"),
        (format!("mean([{m}*{m}, {m}*{m}]) - {m}*{m}"), "0"),
        (format!("median([{m}*{m}, {m}*{m}]) - {m}*{m}"), "0"),
    ] {
        let value = compile(&source).unwrap().evaluate_value().unwrap();
        let number = value.as_number().unwrap();
        assert_eq!(number.to_decimal_text(41).unwrap(), expected, "{source}");
    }
}

#[test]
fn mean_preserves_tiny_residual_after_alignment_and_cancellation() {
    let max = "9".repeat(38);
    let huge = format!("({max} * {max})");
    let smallest = format!("0.{}1", "0".repeat(37));
    let three = format!("0.{}3", "0".repeat(37));
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    for source in [
        format!("mean([{huge}, {three}, -{huge}])"),
        format!("mean([-{huge}, {three}, {huge}])"),
        format!("mean([{three}, {huge}, -{huge}])"),
    ] {
        let value = env.compile(&source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(41).unwrap(),
            smallest,
            "{source}"
        );
    }
}

#[test]
fn mean_rounds_a_tiny_residual_after_large_exponent_alignment() {
    let smallest = format!("0.{}1", "0".repeat(37));
    let factors = std::iter::repeat_n(smallest.as_str(), 27)
        .collect::<Vec<_>>()
        .join("*");
    let source = format!("mean([1, -({factors}), -1])");
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let value = env.compile(&source).unwrap().evaluate_value().unwrap();
    // (1 - 10^(-38*27) - 1)/3 rounds to zero at scale 38.
    assert_eq!(value.as_number().unwrap().to_decimal_text(41).unwrap(), "0");
}

#[test]
fn stddev_preserves_exact_gaps_after_decimal_padding() {
    let one = format!("1.{}", "0".repeat(38));
    let padded = format!("((0.5 * {one}) * {one})");
    let detached = format!("(modulo(-{padded}, 999) + {padded})");
    for (input, gap) in [
        (padded.as_str(), "1000"),
        (padded.as_str(), "10000000000000000000000000000000000000"),
        (detached.as_str(), "10000000000000000000000000000000000000"),
    ] {
        let source = format!("stddev([{input}, {input} + {gap}, {input} + 2 * {gap}])");
        let value = compile(&source).unwrap().evaluate_value().unwrap();
        let number = value.as_number().unwrap();
        assert_eq!(number.to_decimal_text(78).unwrap(), gap, "{source}",);
    }
}

#[test]
fn shifted_stddev_stays_within_the_same_independent_error_bound() {
    let normal = "stddev(for i in 1..50 return i)";
    let shifted = "stddev(for i in 1..50 return 90000000000000000000000000000000000000+i)";
    // The sample variance of 1..50, shifted or not, is 50*51/12.
    let reference = "14.577379737113251177185382193863957691303495837214929886125016862169525";
    for source in [normal, shifted] {
        let EvaluationOutcome::Value(value) = run(source, 19) else {
            panic!("{source}: expected a sample deviation")
        };
        general_decimal::assert_general(&rendered(value), reference, 19, source);
    }
}

#[test]
fn aggregate_representatives_preserve_256_bit_intermediate_values() {
    // 10 * (10^38 - 1)^2 has 256 bits. Only the difference is public.
    let m = "9".repeat(38);
    for (call, expected) in [
        ("min([a,b])-b", "0"),
        ("max([a,b])-b", "1"),
        ("median([a,b,b])-b", "0"),
        ("mode([a,b,b])[1]-b", "0"),
        ("product([a])-b", "1"),
    ] {
        let source = format!("{{a:{m}*{m}*10, b:a-1, r:string({call})}}.r");
        let value = compile(&source).unwrap().evaluate_value().unwrap();
        assert!(
            matches!(value, Value::String(actual) if actual.as_ref() == expected),
            "{call}"
        );
    }
}

#[test]
fn singleton_sum_preserves_values_across_stored_exponent_extremes() {
    use std::fmt::Write as _;
    let mut source = String::from("{t0:0.1,h0:10");
    for i in 1..=63 {
        let prior = i - 1;
        write!(source, ",t{i}:t{prior}*t{prior},h{i}:h{prior}*h{prior}").unwrap();
    }
    let high = (0..63)
        .map(|i| format!("h{i}"))
        .collect::<Vec<_>>()
        .join("*");
    write!(
        source,
        ",high:{high},b:18446744073709551616,c:b-1,m:((c*b+c)*b+c)*b+c"
    )
    .unwrap();
    for quantum in [
        "t63",
        "t63*10",
        "t5*0.000001",
        "1",
        "h5*1000000",
        "high*0.1",
        "high",
    ] {
        for coefficient in ["0", "1", "10", "m"] {
            for sign in ["", "-"] {
                let original = format!("{sign}(({quantum})*{coefficient})");
                let expr = format!("{source},x:{original},same:sum([x])=x}}.same");
                assert_value(&expr, 19, "true");
            }
        }
    }
}

#[test]
fn string_extrema_keep_nul_padding_semantics() {
    let env = Environment::new(["x", "y"]).unwrap();
    let prefix = "é".repeat(4096);
    let low = format!("{prefix}a");
    let high = format!("{prefix}b");
    let prepare = |x: &str, y: &str| {
        env.prepare_input([
            ("x", Value::new_string(x.as_bytes()).unwrap()),
            ("y", Value::new_string(y.as_bytes()).unwrap()),
        ])
        .unwrap()
    };
    let extremes = prepare(&low, &high);
    for (source, expected) in [("min([x,y])", &low), ("max([x,y])", &high)] {
        let value = env
            .compile(source)
            .unwrap()
            .evaluate_prepared_value(&extremes)
            .unwrap();
        assert_eq!(value.as_str(), Some(expected.as_str()));
    }
    let padding = "\0".repeat(4096);
    let tie = prepare(&padding, "");
    let min = env
        .compile("min([x,y])")
        .unwrap()
        .evaluate_prepared_value(&tie)
        .unwrap();
    assert_eq!(min.as_str(), Some(padding.as_str()));
    let ordering = prepare("b", &format!("a{padding}"));
    let max = env
        .compile("max([x,y])")
        .unwrap()
        .evaluate_prepared_value(&ordering)
        .unwrap();
    assert_eq!(max.as_str(), Some("b"));
}

#[test]
fn mode_and_median_keep_equal_values_across_decimal_cohorts() {
    for (source, expected) in [
        ("mode([3.0,3.00,2.0,2.00,1])", "[2,3]"),
        ("median([6,5,4,4.0,4.00,1])", "4"),
        ("mode([1.00,-1.0,-1,1,1,-1,5,6,7,8,9,10,11,12])", "[-1,1]"),
    ] {
        assert_value(source, 19, expected);
    }
}

#[test]
fn stddev_respects_sign_with_maximally_padded_public_literals() {
    let one = format!("1.{}", "0".repeat(38));
    // For two samples the sample deviation is |x-y|/sqrt(2).
    for (sign, reference) in [
        (
            "",
            "0.70710678118654752440084436210484903928483593768847403658833986",
        ),
        (
            "-",
            "2.12132034355964257320253308631454711785450781306542210976501960",
        ),
    ] {
        let source = format!("stddev([{sign}{one},2])");
        let EvaluationOutcome::Value(value) = run(&source, 12) else {
            panic!("{source}: expected a sample deviation")
        };
        general_decimal::assert_general(&rendered(value), reference, 12, &source);
    }
}

#[test]
fn sample_variance_cancels_a_shared_wide_offset_exactly() {
    let tiny = format!("0.{}1", "0".repeat(37));
    // For [7,8,9]×q, sample variance is (q²+q²)/(3−1)=q², unchanged by a common offset, sign
    // reversal or reordering.
    for sign in ["", "-"] {
        for [a, b, c] in [[9, 8, 7], [7, 8, 9]] {
            let source = format!(
                "{{b:18446744073709551616,q:{tiny},offset:(((144115188075855872*b+2)*b+1)*b)*q,result:stddev([{sign}(offset+{a}*q),{sign}(offset+{b}*q),{sign}(offset+{c}*q)])}}.result",
            );
            assert_value(&source, 38, &tiny);
        }
    }
}

#[test]
fn stddev_of_large_positive_exponent_samples_keeps_the_exact_gap() {
    let step = format!("1{}", "0".repeat(37));
    let source = format!(
        "{{b:18446744073709551616,offset:2*b*b*b,step:{step},result:stddev(for i in 1..35 return (offset+(if i=1 then 2 else if i<=18 then 1 else 3))*step)}}.result",
    );
    assert_value(&source, 38, &step);
}

#[test]
fn numeric_aggregate_values_and_mode_result_limit_work_in_public_evaluation() {
    for (source, expected) in [
        ("min([4,2,0])", "0"),
        ("max([4,2,0])", "4"),
        ("product([4,2])", "8"),
        ("mode([4,2,0])", "[0,2,4]"),
        ("stddev([4,2,0])", "2"),
    ] {
        assert_value(source, 38, expected);
    }
    // The argument list is not generated as a FEEL value here; the mode result is.
    let result = compile("mode(4,2,0)").unwrap().evaluate_with_options(
        None,
        &EvaluationContext::new(),
        feelite::EvaluationOptions {
            max_items: 1,
            ..Default::default()
        },
    );
    assert!(matches!(result, Err(RuntimeFailure::Diagnostic(error))
        if error.code == "RESOURCE_LIMIT" && error.operation.as_ref() == "mode"));
}

#[test]
fn mean_and_sample_standard_deviation_are_exact_at_scale_19() {
    let environment = Environment::from_declarations_with_automatic_rounding_scale([], 19).unwrap();
    for source in ["mean([0,2,4])", "stddev([0,2,4])"] {
        let value = environment
            .compile(source)
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(41).unwrap(),
            "2",
            "{source}",
        );
    }
}

#[test]
fn string_extrema_refuse_insufficient_throughput_before_returning_a_value() {
    let environment = Environment::new(["x", "y"]).unwrap();
    let prefix = "é".repeat(4096);
    let low = format!("{prefix}a");
    let high = format!("{prefix}b");
    let input = environment
        .prepare_input([
            ("x", Value::new_string(low.as_bytes()).unwrap()),
            ("y", Value::new_string(high.as_bytes()).unwrap()),
        ])
        .unwrap();

    // A data throughput limit failure returns no value.
    let limit = EvaluationOptions {
        max_operation_units: 1,
        ..Default::default()
    };
    for (operation, source) in [("min", "min(x,y)"), ("max", "max(x,y)")] {
        let program = environment.compile(source).unwrap();
        let result = program.evaluate_with_options(Some(&input), &EvaluationContext::new(), limit);
        assert!(
            matches!(&result, Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == operation),
            "{source}: {result:?}",
        );
    }
}
