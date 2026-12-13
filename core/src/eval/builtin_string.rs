// SPDX-License-Identifier: Apache-2.0
use super::{builtin_binding::IntegerSlots, builtin_collection::failure, *};
use crate::syntax::StringBuiltin as S;

struct Call<'a> {
    max_bytes: usize,
    name: &'a str,
    span: Span,
}

impl Call<'_> {
    fn resource(&self, detail: &str) -> EvaluationFailure {
        Diagnostic::new(self.span, "RESOURCE_LIMIT", detail)
            .at_operation(self.name)
            .into()
    }

    fn domain(&self, detail: &str) -> EvaluationFailure {
        failure(self.span, self.name, detail)
    }

    fn bounded(&self, bytes: usize, detail: &str) -> EvaluationResult<()> {
        (bytes <= self.max_bytes)
            .then_some(())
            .ok_or_else(|| self.resource(detail))
    }

    fn text<'a>(&self, value: &'a Value) -> EvaluationResult<&'a str> {
        match value {
            Value::String(text) => Ok(text),
            _ => Err(self.domain("a string value is required")),
        }
    }

    fn substring(&self, text: &str, integers: &IntegerSlots) -> EvaluationResult<Value> {
        let bytes = text.len();
        let (from_end, offset) =
            builtin_list::position_from_edge(self.span, self.name, integers.first, bytes)?;
        let length_error = || {
            self.domain(
                "the requested string length must fit from the start position and exceed zero",
            )
        };
        let length = if let Some(length) = integers.length {
            Some(
                length
                    .and_then(|n| usize::try_from(n).ok())
                    .filter(|&n| n != 0 && n <= bytes)
                    .ok_or_else(length_error)?,
            )
        } else {
            None
        };
        let outside = || self.domain("the requested substring is outside the input");
        let (first, end) = if from_end {
            let length = length.unwrap_or(offset + 1);
            let suffix = (offset + 1).checked_sub(length).ok_or_else(length_error)?;
            let mut chars = text.char_indices().rev();
            let end = if suffix == 0 {
                bytes
            } else {
                chars.nth(suffix - 1).ok_or_else(outside)?.0
            };
            let first = chars.nth(length - 1).ok_or_else(outside)?.0;
            (first, end)
        } else {
            let mut chars = text.char_indices();
            let (first, initial) = chars.nth(offset).ok_or_else(outside)?;
            let end = match length {
                None => bytes,
                Some(1) => first + initial.len_utf8(),
                Some(n) => {
                    let (last, ch) = chars.nth(n - 2).ok_or_else(outside)?;
                    last + ch.len_utf8()
                }
            };
            (first, end)
        };
        Ok(Value::String(text[first..end].into()))
    }

    fn casing(&self, text: &str, upper: bool) -> EvaluationResult<Value> {
        const DETAIL: &str = "Unicode case string bytes";
        let output = if upper {
            text.to_uppercase()
        } else {
            text.to_lowercase()
        };
        self.bounded(output.len(), DETAIL)?;
        Ok(Value::String(output.into()))
    }

    fn join(&self, args: &[Value]) -> EvaluationResult<Value> {
        let Value::List(list) = &args[0] else {
            return Err(builtin_collection::failure(
                self.span,
                self.name,
                "a list value is required",
            ));
        };
        let delimiter = match args.get(1) {
            Some(Value::String(text)) => text.as_ref(),
            _ => "",
        };
        let mut output = String::new();
        let mut prefix = "";
        for text in list.as_slice().iter().filter_map(Value::as_str) {
            let extra = prefix.len().saturating_add(text.len());
            self.bounded(output.len().saturating_add(extra), "joined string bytes")?;
            output.push_str(prefix);
            output.push_str(text);
            prefix = delimiter;
        }
        Ok(Value::String(output.into()))
    }
}

fn before(text: &str, pattern: &str) -> Value {
    Value::String(text[..text.find(pattern).unwrap_or(0)].into())
}

fn after(text: &str, pattern: &str) -> Value {
    Value::String(
        text.find(pattern)
            .map_or("", |at| &text[at + pattern.len()..])
            .into(),
    )
}

fn edge_matches(text: &str, pattern: &str, starts: bool) -> Value {
    Value::Boolean(if starts {
        text.starts_with(pattern)
    } else {
        text.ends_with(pattern)
    })
}

fn codepoint_count(text: &str) -> usize {
    text.as_bytes()
        .iter()
        .filter(|&&byte| byte & 0xc0 != 0x80)
        .count()
}

pub(super) fn evaluate(
    limits: ValueLimits,
    operation: S,
    name: &str,
    span: Span,
    args: &[Value],
    integers: &IntegerSlots,
) -> EvaluationResult<Value> {
    let call = Call {
        max_bytes: limits.max_string_bytes(),
        name,
        span,
    };
    let text = || call.text(&args[0]);
    let pattern = || call.text(&args[1]);
    match operation {
        S::Join => call.join(args),
        S::Length => {
            let text = text()?;

            Ok(Value::Number(
                Number::from_u64(codepoint_count(text) as u64),
            ))
        }
        S::Substring => call.substring(text()?, integers),
        S::UpperCase | S::LowerCase => {
            let text = text()?;

            call.casing(text, operation == S::UpperCase)
        }
        S::StartsWith | S::EndsWith => {
            let (text, pattern) = (text()?, pattern()?);

            Ok(edge_matches(text, pattern, operation == S::StartsWith))
        }
        S::Contains => Ok(Value::Boolean(text()?.contains(pattern()?))),
        S::Before => Ok(before(text()?, pattern()?)),
        S::After => Ok(after(text()?, pattern()?)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn casing_preserves_expanding_output() {
        for (input, expected, upper) in [
            ("ΐ".repeat(512), "Ι\u{0308}\u{0301}".repeat(512), true),
            (
                "AΣ\u{0300}".repeat(512),
                format!("{}aς\u{0300}", "aσ\u{0300}".repeat(511)),
                false,
            ),
        ] {
            let args = [Value::String(input.into())];
            let call = Call {
                max_bytes: expected.len(),
                name: if upper { "upper case" } else { "lower case" },
                span: Span {
                    start: 0,
                    end: 0,
                    line: 1,
                    column: 1,
                },
            };
            let rendered = call
                .casing(args[0].as_str().unwrap(), upper)
                .unwrap_or_else(|_| panic!("the mapped result fits the configured byte limit"));
            assert_eq!(rendered.as_str(), Some(expected.as_str()));
        }
    }

    // Case_Ignorable takes
    // precedence over Cased, including U+0345 on either side of Sigma.
    #[test]
    fn final_sigma_skips_a_scalar_with_both_context_properties() {
        let call = Call {
            max_bytes: 256,
            name: "lower case",
            span: Span {
                start: 0,
                end: 0,
                line: 1,
                column: 1,
            },
        };
        for (input, expected) in [
            ("AΣ\u{0345}", "aς\u{0345}"),
            ("AΣ\u{0345}B", "aσ\u{0345}b"),
            ("A\u{0345}Σ", "a\u{0345}ς"),
            ("\u{0345}Σ", "\u{0345}σ"),
        ] {
            let value = call
                .casing(input, false)
                .unwrap_or_else(|_| panic!("small output fits"));
            assert_eq!(value.as_str(), Some(expected), "{input}");
        }
    }

    // produced bytes include every inserted delimiter; there
    // is no partial result.
    #[test]
    fn join_checks_expanded_output_including_delimiters() {
        let input = Value::new_list(vec![
            Value::String("a".into()),
            Value::Null,
            Value::String("b".into()),
        ])
        .unwrap();
        let delimiter = "é".repeat(128);
        let args = [input, Value::String(delimiter.clone().into())];
        let expected = format!("a{delimiter}b");
        let span = Span {
            start: 0,
            end: 1,
            line: 1,
            column: 1,
        };
        let plan = |limit| {
            Call {
                max_bytes: limit,
                name: "string join",
                span,
            }
            .join(&args)
        };
        assert!(plan(128).is_err());
        let fitted = plan(400).unwrap_or_else(|_| panic!("correct byte cap"));
        assert_eq!(fitted.as_str(), Some(expected.as_str()));
    }

    #[test]
    fn utf8_scan_counts_scalars_across_multiple_kibibytes() {
        assert_eq!(codepoint_count(&"😀éa".repeat(2049)), 6147);
    }
}

#[cfg(test)]
#[test]
fn pure_string_operations_preserve_code_points_and_diagnostics() {
    use super::tests::FailureDiagnostic as _;
    let span = crate::compile("\"\"").unwrap().root.span;
    let call = Call {
        max_bytes: 80,
        name: "string test",
        span,
    };
    let output = |result: EvaluationResult<Value>| {
        result.unwrap_or_else(|e| panic!("{}", e.into_diagnostic()))
    };
    let text = |result: EvaluationResult<Value>| output(result).as_str().unwrap().to_owned();
    let source = "🦉é猫";
    assert_eq!(codepoint_count(source), 3);
    assert_eq!(
        text(call.substring(
            source,
            &IntegerSlots {
                first: Some(-2),
                length: Some(Some(1))
            }
        )),
        "é"
    );
    assert_eq!(text(call.casing("ΟΣ", false)), "ος");
    assert_eq!(text(call.casing("ß", true)), "SS");
    assert!(source.contains("é"));
    assert!(matches!(
        edge_matches(source, "🦉", true),
        Value::Boolean(true)
    ));
    assert!(matches!(
        edge_matches(source, "猫", false),
        Value::Boolean(true)
    ));
    assert_eq!(before(source, "é").as_str().unwrap(), "🦉");
    assert_eq!(after(source, "é").as_str().unwrap(), "猫");

    let args = [
        Value::new_list(vec![
            Value::String("🦉".into()),
            Value::Null,
            Value::String("猫".into()),
        ])
        .unwrap(),
        Value::String("|".into()),
    ];
    let joined = call
        .join(&args)
        .unwrap_or_else(|e| panic!("{}", e.into_diagnostic()));
    assert_eq!(joined.as_str(), Some("🦉|猫"));
    assert_eq!(
        call.substring(
            source,
            &IntegerSlots {
                first: Some(4),
                length: None
            }
        )
        .unwrap_err()
        .into_diagnostic()
        .code,
        "INVALID_ARGUMENT"
    );
    let capped = Call {
        max_bytes: 1,
        ..call
    };
    assert_eq!(
        capped
            .casing(&"ß".repeat(16), true)
            .unwrap_err()
            .into_diagnostic()
            .code,
        "RESOURCE_LIMIT"
    );
}
