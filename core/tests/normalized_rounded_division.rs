// SPDX-License-Identifier: Apache-2.0

#[test]
fn normalized_rounded_quotient_is_checked_at_the_producer() {
    let lower_scale =
        feelite::Environment::from_declarations_with_automatic_rounding_scale([], 16).unwrap();
    for (power, denominator) in [
        (60, 21),
        (60, 23),
        (60, 117),
        (60, 118),
        (61, 117),
        (61, 118),
        (61, 119),
        (61, 230),
        (61, 231),
        (61, 232),
        (62, 1120),
        (62, 1121),
        (62, 1122),
        (63, 2852),
        (63, 2853),
        (63, 2854),
    ] {
        let source = format!("divround(10**30 * 10**{}, {denominator}) * 0", power - 30);
        let feelite::ValueEvaluationError::Diagnostic(error) = feelite::compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap_err()
        else {
            panic!("expected a semantic error")
        };
        assert_eq!(error.code, "NUMBER_OVERFLOW", "{source}");
        assert_eq!(error.operation.as_ref(), "divround", "{source}");
        let value = lower_scale
            .compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(value.as_number().unwrap().to_decimal_text().unwrap(), "0");
    }
}
