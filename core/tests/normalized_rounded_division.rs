// Round half-even at scale 19 and strip trailing zeros before the 256-bit storage check.
// The denominators below straddle that threshold.
#[test]
fn exact_public_normalized_quotient_can_remain_intermediate() {
    // Independent integer arithmetic: round 10^(60+19)/d by quotient and
    // remainder; after stripping decimal zeros, the widths are 255 and 258.
    for (power, denominator, accepted) in [(30, 21, true), (30, 23, false)] {
        let term = format!("1{}", "0".repeat(power));
        let source = format!("divround({term} * {term}, {denominator}) * 0");
        let program = feelite::compile(&source).unwrap();
        if accepted {
            let value = program.evaluate_value().unwrap();
            assert_eq!(value.as_number().unwrap().to_decimal_text(4).unwrap(), "0");
        } else {
            assert_eq!(
                program.evaluate_value().unwrap_err().code,
                "NUMBER_OVERFLOW"
            );
        }
    }
    let a = format!("1{}", "0".repeat(30));
    let b = format!("1{}", "0".repeat(31));
    // Round 10^(61+19)/d in the same way: normalized widths 259, 256, 259.
    for (denominator, accepted) in [(117, false), (118, true), (119, false)] {
        let source = format!("divround({a} * {b}, {denominator}) * 0");
        let program = feelite::compile(&source).unwrap();
        if accepted {
            let value = program.evaluate_value().unwrap();
            assert_eq!(value.as_number().unwrap().to_decimal_text(4).unwrap(), "0");
        } else {
            assert_eq!(
                program.evaluate_value().unwrap_err().code,
                "NUMBER_OVERFLOW"
            );
        }
    }
}
