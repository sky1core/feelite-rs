// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;
use feelite::{Environment, EvaluationContext, EvaluationOutcome, RuntimeFailure, Value, compile};

fn run(source: &str, scale: i32) -> EvaluationOutcome {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], scale).unwrap();
    env.compile(source).unwrap().evaluate().unwrap()
}

fn rendered(value: Value) -> String {
    String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap()
}

fn assert_value(source: &str, scale: i32, expected: &str) {
    let EvaluationOutcome::Value(value) = run(source, scale) else {
        panic!("{source}: expected {expected}");
    };
    assert_eq!(rendered(value), expected, "{source}");
}

#[test]
fn aggregate_preparation_covers_maximum_decimal_padding() {
    let source = "{b:10000000000000000000000000000000000000, x:b*b*10, r:mean([x,-x,3])}.r";
    let value = compile(source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_number().unwrap().to_decimal_text().unwrap(), "1");

    let source = source.replace("mean(", "sum(");
    let value = compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_number().unwrap().to_decimal_text().unwrap(), "3");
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
            assert_eq!(value.to_json(usize::MAX).unwrap(), expected.as_bytes());
        }
    }
}

#[test]
fn stddev_checks_cancellation_at_the_boundary() {
    let program = compile("stddev(1,2)").unwrap();
    let (context, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_context(None, &context),
        Err(RuntimeFailure::Cancelled)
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
    let q = format!("0.{}1", "0".repeat(37));
    let source = format!("{{q:{q},h:ceiling(1,-75),result:mean([h,-h,q*q,1])}}.result");
    let EvaluationOutcome::Value(result) = run(&source, 19) else {
        panic!("expected the mean of the surviving terms");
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
        assert_eq!(number.to_decimal_text().unwrap(), expected, "{source}");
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
            value.as_number().unwrap().to_decimal_text().unwrap(),
            smallest,
            "{source}"
        );
    }
}

#[test]
fn mean_rounds_a_tiny_residual_after_large_exponent_alignment() {
    let smallest = format!("0.{}1", "0".repeat(37));
    let source = format!("mean([1, -({smallest}*{smallest}), -1])");
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let value = env.compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_number().unwrap().to_decimal_text().unwrap(), "0");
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
        assert_eq!(number.to_decimal_text().unwrap(), gap, "{source}",);
    }
}

#[test]
fn repeated_deviation_of_a_finite_decimal_sample_uses_the_full_alignment() {
    let q = format!("0.{}1", "0".repeat(37));
    let source = format!(
        "{{h:10000000000000000000000000000,q:{q},big:h*h,tiny:q*q,\
        xs:for i in 1..4096 return if i=1 then big else tiny,\
        ok:all(for k in 1..96 return stddev(xs)*64=big)}}.ok"
    );
    assert_value(&source, 19, "true");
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
fn aggregate_representatives_preserve_76_digit_intermediate_values() {
    let m = "9".repeat(38);
    for (call, expected) in [
        ("min([a,b])-b", "0"),
        ("max([a,b])-b", "1"),
        ("median([a,b,b])-b", "0"),
        ("mode([a,b,b])[1]-b", "0"),
        ("product([a])-b", "1"),
    ] {
        let source = format!("{{a:{m}*{m}, b:a-1, r:string({call})}}.r");
        let value = compile(&source).unwrap().evaluate_value().unwrap();
        assert!(
            matches!(value, Value::String(actual) if actual.as_ref() == expected),
            "{call}"
        );
    }
}

#[test]
fn singleton_sum_preserves_values_across_stored_exponent_extremes() {
    let q = format!("0.{}1", "0".repeat(37));
    let max = "9".repeat(38);
    for quantum in [
        "q*q",
        "q*q*10",
        "q",
        "1",
        "ceiling(1,-38)",
        "ceiling(1,-74)",
        "ceiling(1,-75)",
    ] {
        for coefficient in ["0", "1", "10", "m"] {
            for sign in ["", "-"] {
                let expr = format!(
                    "{{q:{q},m:{max}*{max},x:{sign}(({quantum})*{coefficient}),same:sum([x])=x}}.same"
                );
                let too_large = (coefficient == "m" && quantum.starts_with("ceiling"))
                    || (coefficient == "10" && quantum == "ceiling(1,-75)");
                if too_large {
                    assert!(
                        matches!(run(&expr, 19), EvaluationOutcome::NullWithError(d)
                        if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "*"),
                        "{expr}"
                    );
                } else {
                    assert_value(&expr, 19, "true");
                }
            }
        }
    }
}

#[test]
fn string_extrema_compare_long_prefixes_and_trailing_nuls() {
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
    let prefixes = prepare(&padding, "");
    let min = env
        .compile("min([x,y])")
        .unwrap()
        .evaluate_prepared_value(&prefixes)
        .unwrap();
    assert_eq!(min.as_str(), Some(""));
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
        "{{b:18446744073709551616,offset:2*b*b,step:{step},result:stddev(for i in 1..35 return (offset+(if i=1 then 2 else if i<=18 then 1 else 3))*step)}}.result",
    );
    assert_value(&source, 38, &step);
}

#[test]
fn numeric_aggregate_values_and_mode_result_memory_limit_work_in_public_evaluation() {
    for (source, expected) in [
        ("min([4,2,0])", "0"),
        ("max([4,2,0])", "4"),
        ("product([4,2])", "8"),
        ("mode([4,2,0])", "[0,2,4]"),
        ("stddev([4,2,0])", "2"),
    ] {
        assert_value(source, 38, expected);
    }
    assert_value("mode(4,2,0)", 38, "[0,2,4]");
    let env = Environment::new(["xs"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            memory_bytes: 700 << 10,
            ..Default::default()
        });
    let count = 20_000;
    let numbers = (0..count).map(Value::from).collect::<Vec<_>>();
    let input = env
        .prepare_input([("xs", Value::new_list(numbers).unwrap())])
        .unwrap();
    let result = env
        .compile("mode(xs)")
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    let values = result.as_list().unwrap();
    assert_eq!(values.len(), count as usize);
    for (expected, actual) in values.iter().enumerate() {
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.to_string().as_bytes()
        );
    }
    assert!(
        matches!(env.compile("concatenate(mode(xs),xs)").unwrap().evaluate_prepared(&input),Err(RuntimeFailure::Diagnostic(d)) if d.code=="RESOURCE_LIMIT" && d.operation.as_ref()=="concatenate")
    );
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
            value.as_number().unwrap().to_decimal_text().unwrap(),
            "2",
            "{source}",
        );
    }
}

#[test]
fn string_extrema_refuse_insufficient_throughput_before_returning_a_value() {
    let environment = Environment::new(["x", "y"])
        .unwrap()
        .with_evaluation_limits(feelite::EvaluationLimits {
            data_units: 1 << 16,
            ..Default::default()
        });
    let prefix = "é".repeat(25_000);
    let low = format!("{prefix}a");
    let high = format!("{prefix}b");
    let input = environment
        .prepare_input([
            ("x", Value::new_string(low.as_bytes()).unwrap()),
            ("y", Value::new_string(high.as_bytes()).unwrap()),
        ])
        .unwrap();

    for (operation, source) in [("min", "min(x,y)"), ("max", "max(x,y)")] {
        let program = environment.compile(source).unwrap();
        let expected = if operation == "min" {
            low.as_str()
        } else {
            high.as_str()
        };
        assert_eq!(
            program.evaluate_prepared_value(&input).unwrap().as_str(),
            Some(expected)
        );
        let repeated = format!("for i in 1..5000 return {source} instance of string");
        let result = environment
            .compile(&repeated)
            .unwrap()
            .evaluate_prepared(&input);
        assert!(
            matches!(&result, Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == operation),
            "{source}: {result:?}",
        );
    }
}
