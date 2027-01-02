// SPDX-License-Identifier: Apache-2.0
use super::{
    builtin_binding::IntegerSlots,
    builtin_collection::failure,
    casing_context::{CASE_IGNORABLE, CASED},
    *,
};
use crate::syntax::StringBuiltin as S;

fn next_is_cased(mut chars: impl Iterator<Item = char>) -> bool {
    chars
        .find(|&c| !in_char_ranges(CASE_IGNORABLE, c))
        .is_some_and(|c| in_char_ranges(CASED, c))
}

struct Call<'a> {
    name: &'a str,
    span: Span,
}

impl Call<'_> {
    fn domain(&self, detail: &str) -> EvaluationFailure {
        failure(self.span, self.name, detail)
    }

    fn bounded(&self, bytes: usize, max_bytes: usize) -> EvaluationResult<()> {
        (bytes <= max_bytes.min(isize::MAX as usize))
            .then_some(())
            .ok_or_else(|| state::memory_diagnostic(self.span, self.name).into())
    }

    fn substring<'a>(&self, text: &'a str, integers: &IntegerSlots) -> EvaluationResult<&'a str> {
        let (from_end, offset) =
            builtin_list::position_from_edge(self.span, self.name, integers.first, text.len())?;
        let start = if from_end {
            text.char_indices().rev().nth(offset)
        } else {
            text.char_indices().nth(offset)
        };
        let (first, _) =
            start.ok_or_else(|| builtin_list::position_outside(self.span, self.name))?;
        let rest = &text[first..];
        let end = match integers.length {
            None => rest.len(),
            Some(length) => length
                .and_then(|n| usize::try_from(n).ok())
                .and_then(|n| rest.char_indices().nth(n.checked_sub(1)?))
                .map(|(last, c)| last + c.len_utf8())
                .ok_or_else(|| {
                    self.domain(
                        "the requested string length must fit from the start position and exceed zero",
                    )
                })?,
        };
        Ok(&rest[..end])
    }

    fn push_mapped(&self, output: &mut String, c: char, max_bytes: usize) -> EvaluationResult<()> {
        self.bounded(output.len() + c.len_utf8(), max_bytes)?;
        super::reserve_string_append(output, c.len_utf8());
        output.push(c);
        Ok(())
    }

    fn upper_case(&self, text: &str, max_bytes: usize) -> EvaluationResult<String> {
        let mut output = String::new();
        for mapped in text.chars().flat_map(char::to_uppercase) {
            self.push_mapped(&mut output, mapped, max_bytes)?;
        }
        Ok(output)
    }

    fn lower_case(&self, text: &str, max_bytes: usize) -> EvaluationResult<String> {
        let mut output = String::new();
        for (i, c) in text.char_indices() {
            if c == 'Σ' {
                self.bounded(output.len() + 'σ'.len_utf8(), max_bytes)?;
                let final_sigma = next_is_cased(text[..i].chars().rev())
                    && !next_is_cased(text[i + c.len_utf8()..].chars());
                super::reserve_string_append(&mut output, 'σ'.len_utf8());
                output.push(if final_sigma { 'ς' } else { 'σ' });
            } else {
                for mapped in c.to_lowercase() {
                    self.push_mapped(&mut output, mapped, max_bytes)?;
                }
            }
        }
        Ok(output)
    }

    fn join(&self, args: &[Value], max_bytes: usize) -> EvaluationResult<Option<String>> {
        let Value::List(list) = &args[0] else {
            return Ok(None);
        };
        let delimiter = match args.get(1) {
            Some(Value::String(text)) => text.as_ref(),
            _ => "",
        };
        let mut output = String::new();
        let mut prefix = "";
        for text in list.as_slice().iter().filter_map(Value::as_str) {
            let extra = prefix.len().saturating_add(text.len());
            self.bounded(output.len().saturating_add(extra), max_bytes)?;
            super::reserve_string_append(&mut output, extra);
            output.push_str(prefix);
            output.push_str(text);
            prefix = delimiter;
        }
        Ok(Some(output))
    }
}

fn before<'a>(text: &'a str, pattern: &str) -> &'a str {
    &text[..text.find(pattern).unwrap_or(0)]
}

fn after<'a>(text: &'a str, pattern: &str) -> &'a str {
    text.find(pattern)
        .map_or("", |at| &text[at + pattern.len()..])
}

fn codepoint_count(text: &str) -> usize {
    text.as_bytes()
        .iter()
        .filter(|&&byte| byte & 0xc0 != 0x80)
        .count()
}

pub(super) fn evaluate(
    state: &mut Evaluation<'_>,
    operation: S,
    name: &str,
    span: Span,
    args: &[Value],
    integers: &IntegerSlots,
) -> EvaluationResult<Value> {
    let call = Call { name, span };
    let max_bytes = state.memory_remaining();
    use Value::{Number as Numeric, String as Text};
    match (operation, args) {
        (S::Join, _) => match call.join(args, max_bytes)? {
            Some(joined) => state.string(span, name, &joined),
            None => Ok(Value::Null),
        },
        (S::Length, [Text(text)]) => Ok(Value::Number(Number::from_u64(
            codepoint_count(text) as u64
        ))),
        (S::Substring, [Text(text), Numeric(_)] | [Text(text), Numeric(_), Numeric(_)]) => {
            state.string(span, name, call.substring(text, integers)?)
        }
        (S::UpperCase, [Text(text)]) => {
            state.string(span, name, &call.upper_case(text, max_bytes)?)
        }
        (S::LowerCase, [Text(text)]) => {
            state.string(span, name, &call.lower_case(text, max_bytes)?)
        }
        (S::StartsWith, [Text(text), Text(pattern)]) => {
            Ok(Value::Boolean(text.starts_with(pattern.as_ref())))
        }
        (S::EndsWith, [Text(text), Text(pattern)]) => {
            Ok(Value::Boolean(text.ends_with(pattern.as_ref())))
        }
        (S::Contains, [Text(text), Text(pattern)]) => {
            Ok(Value::Boolean(text.contains(pattern.as_ref())))
        }
        (S::Before, [Text(text), Text(pattern)]) => state.string(span, name, before(text, pattern)),
        (S::After, [Text(text), Text(pattern)]) => state.string(span, name, after(text, pattern)),
        _ => Ok(Value::Null),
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
                name: if upper { "upper case" } else { "lower case" },
                span: Span {
                    start: 0,
                    end: 0,
                    line: 1,
                    column: 1,
                },
            };
            let input = args[0].as_str().unwrap();
            let rendered = if upper {
                call.upper_case(input, usize::MAX)
            } else {
                call.lower_case(input, usize::MAX)
            }
            .unwrap_or_else(|_| panic!("the mapped result fits the string limit"));
            assert_eq!(rendered, expected);
        }
    }

    // Case_Ignorable takes
    // precedence over Cased, including U+0345 on either side of Sigma.
    #[test]
    fn final_sigma_skips_a_scalar_with_both_context_properties() {
        let call = Call {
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
                .lower_case(input, usize::MAX)
                .unwrap_or_else(|_| panic!("small output fits"));
            assert_eq!(value, expected, "{input}");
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
        let call = Call {
            name: "string join",
            span,
        };
        let fitted = call
            .join(&args, usize::MAX)
            .unwrap_or_else(|_| panic!("small output fits"));
        let words = Value::new_list(vec![Value::new_string(b"a").unwrap(); 4]).unwrap();
        let long_separator = Value::new_string("é".repeat(15_000).as_bytes()).unwrap();
        assert!(
            matches!(call.join(&[words,long_separator], 1024),Err(EvaluationFailure::Failure(d)) if d.code=="RESOURCE_LIMIT")
        );
        assert_eq!(fitted, Some(expected));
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
    let span = super::tests::source_span("\"\"");
    let call = Call {
        name: "string test",
        span,
    };
    let output = |result: EvaluationResult<Value>| {
        result.unwrap_or_else(|e| panic!("{}", e.into_diagnostic()))
    };
    let context = EvaluationContext::new();
    let mut state = Evaluation::with_context(
        None,
        feelite_decnum::DecimalScale::DEFAULT,
        &context,
        WideSlots::default(),
        crate::EvaluationLimits::default(),
    );
    let source = "🦉é猫";
    assert_eq!(codepoint_count(source), 3);
    assert_eq!(
        call.substring(
            source,
            &IntegerSlots {
                first: Some(-2),
                length: Some(Some(1))
            }
        )
        .unwrap_or_else(|e| panic!("{}", e.into_diagnostic())),
        "é"
    );
    assert_eq!(
        call.lower_case("ΟΣ", usize::MAX)
            .unwrap_or_else(|e| panic!("{}", e.into_diagnostic())),
        "ος"
    );
    assert_eq!(
        call.upper_case("ß", usize::MAX)
            .unwrap_or_else(|e| panic!("{}", e.into_diagnostic())),
        "SS"
    );
    assert!(source.contains("é"));
    for (op, name, pattern) in [
        (S::StartsWith, "starts with", "🦉"),
        (S::EndsWith, "ends with", "猫"),
    ] {
        let args = [Value::String(source.into()), Value::String(pattern.into())];
        let integers = IntegerSlots {
            first: None,
            length: None,
        };
        assert!(matches!(
            output(evaluate(&mut state, op, name, span, &args, &integers)),
            Value::Boolean(true)
        ));
    }
    assert_eq!(before(source, "é"), "🦉");
    assert_eq!(after(source, "é"), "猫");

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
        .join(&args, usize::MAX)
        .unwrap_or_else(|e| panic!("{}", e.into_diagnostic()));
    assert_eq!(joined.as_deref(), Some("🦉|猫"));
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
    assert_eq!(
        call.upper_case(&"ΐ".repeat(120), 128)
            .unwrap_err()
            .into_diagnostic()
            .code,
        "RESOURCE_LIMIT"
    );
}
