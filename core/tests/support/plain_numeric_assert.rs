// SPDX-License-Identifier: Apache-2.0
#![allow(dead_code)]

use feelite::Value;
pub fn exact_expression(text: &str) -> String {
    let (negative, mantissa) = text
        .strip_prefix('-')
        .map_or((false, text), |rest| (true, rest));
    let (integer, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let normalized = fraction.trim_end_matches('0');
    let padding = &fraction[normalized.len()..];
    let digits = format!("{integer}{normalized}");
    assert!(digits.bytes().all(|byte| byte.is_ascii_digit()));
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() {
        return "0".to_owned();
    }
    let mut expression = "0".to_owned();
    for chunk in digits.as_bytes().chunks(19) {
        let chunk = std::str::from_utf8(chunk).unwrap();
        let value: u64 = chunk.parse().unwrap();
        expression = format!(
            "({expression}) * {} + {value}",
            10u64.pow(chunk.len() as u32)
        );
    }
    let mut fractional = normalized.len();
    while fractional != 0 {
        let step = fractional.min(38);
        expression = format!("({expression}) * 0.{}1", "0".repeat(step - 1));
        fractional -= step;
    }
    for chunk in padding.as_bytes().chunks(37) {
        let zeros = std::str::from_utf8(chunk).unwrap();
        expression = format!("({expression}) * 1.{zeros}");
    }
    if negative {
        format!("-({expression})")
    } else {
        expression
    }
}

pub fn number_from_arithmetic(text: &str) -> Value {
    feelite::compile(&exact_expression(text))
        .unwrap_or_else(|err| panic!("exact expression for {text}: {err:?}"))
        .evaluate_value()
        .unwrap_or_else(|err| panic!("exact arithmetic for {text}: {err:?}"))
}
