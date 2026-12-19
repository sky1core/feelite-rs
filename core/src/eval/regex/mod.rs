// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::syntax::RegexBuiltin as Operation;

mod front;
mod unicode_tables;
mod vm;

#[cfg(test)]
use crate::EvaluationContext;
use front::{Flags, RegexError, parse};
use vm::{Match, Vm};

enum OutputTransform {
    Replace(String),
    Split(SplitOutput),
}

#[derive(Debug, PartialEq, Eq)]
enum Replacement<'a> {
    Literal(&'a str),
    Group(usize),
}

// XPath F&O 2.0 §7.6.3: a decimal reference is shortened on the right
// until it is a capture number or a single digit. The removed digits are text.
fn parts(text: &str, groups: usize) -> Result<Vec<Replacement<'_>>, RegexError> {
    let bytes = text.as_bytes();
    let mut cursor = 0;
    let mut start = 0;
    let mut tokens = Vec::new();
    // Marker offsets and the endpoint are UTF-8 boundaries. Store only
    // borrowed spans: parsing never produces or relocates literal bytes.
    while let Some(&byte) = bytes.get(cursor) {
        if !matches!(byte, b'\\' | b'$') {
            cursor += 1;
            continue;
        }
        let end = cursor;
        cursor += 1;
        if byte == b'\\' {
            match bytes.get(cursor) {
                Some(b'\\' | b'$') => {
                    push_replacement_text(&mut tokens, &text[start..end]);
                    start = cursor;
                    cursor += 1;
                }
                None => {
                    return Err(RegexError::InvalidReplacement(
                        "trailing replacement backslash",
                    ));
                }
                _ => return Err(RegexError::InvalidReplacement("invalid replacement escape")),
            }
            continue;
        }

        let first = cursor;
        let mut prefix_end = first;
        let mut group = 0usize;
        while let Some(&digit @ b'0'..=b'9') = bytes.get(cursor) {
            if prefix_end == cursor {
                let next = group * 10 + usize::from(digit - b'0');
                if next <= groups.max(9) {
                    group = next;
                    prefix_end += 1;
                }
            }
            cursor += 1;
        }
        if cursor == first {
            return Err(RegexError::InvalidReplacement(
                "replacement dollar requires a digit",
            ));
        }
        push_replacement_text(&mut tokens, &text[start..end]);
        if group <= groups {
            tokens.push(Replacement::Group(group));
        }
        start = prefix_end;
    }
    push_replacement_text(&mut tokens, &text[start..cursor]);
    Ok(tokens)
}

fn push_replacement_text<'a>(tokens: &mut Vec<Replacement<'a>>, source: &'a str) {
    if !source.is_empty() {
        tokens.push(Replacement::Literal(source));
    }
}

struct Input<'a> {
    operation: Operation,
    input: &'a str,
    pattern: &'a str,
    replacement: &'a str,
    flags: &'a str,
}

struct InputScratch {
    runes: Vec<char>,
    byte_offsets: Vec<usize>,
}

enum ExecutionError {
    Regex(RegexError),
    Evaluation(Box<EvaluationFailure>),
}

impl From<RegexError> for ExecutionError {
    fn from(error: RegexError) -> Self {
        Self::Regex(error)
    }
}

pub(super) struct MatchBoundary<'state, 'a, 'expr> {
    state: &'state mut Evaluation<'a, 'expr>,
    span: Span,
    name: &'state str,
}

impl MatchBoundary<'_, '_, '_> {
    fn spend_data(&mut self, units: usize) -> Result<(), ExecutionError> {
        self.state
            .spend_data(self.span, self.name, units)
            .map_err(|error| ExecutionError::Evaluation(Box::new(error.into())))
    }

    fn find(
        &mut self,
        vm: &Vm<'_>,
        input: &[char],
        origin: usize,
    ) -> Result<Option<Match>, ExecutionError> {
        self.spend_data(1)?;
        let mut search = vm.search(input, origin);
        loop {
            if let vm::Progress::Complete(hit) = search.advance()? {
                return Ok(hit.map(|overall| search.matched(overall)));
            }
            self.spend_data(1)?;
        }
    }
}

fn prepare_input(input: &str, operation: Operation) -> InputScratch {
    let mut scratch = InputScratch {
        runes: Vec::with_capacity(input.len()),
        byte_offsets: if operation == Operation::Matches {
            Vec::new()
        } else {
            Vec::with_capacity(input.len() + 1)
        },
    };
    for (byte, ch) in input.char_indices() {
        scratch.runes.push(ch);
        if operation != Operation::Matches {
            scratch.byte_offsets.push(byte);
        }
    }
    if operation != Operation::Matches {
        scratch.byte_offsets.push(input.len());
    }
    scratch
}

fn replacement_fragment<'a>(
    token: &Replacement<'a>,
    hit: &Match,
    input: &'a str,
    byte_offsets: &[usize],
) -> Option<&'a str> {
    match token {
        Replacement::Literal(s) => Some(s),
        Replacement::Group(group) => hit
            .group(*group)
            .map(|(a, b)| &input[byte_offsets[a]..byte_offsets[b]]),
    }
}

struct ReplaceFragment<'a, 'm> {
    prefix: &'a str,
    input: &'a str,
    offsets: &'m [usize],
    matched: Option<(&'m Match, &'m [Replacement<'a>])>,
}

impl<'a> ReplaceFragment<'a, '_> {
    fn append(&self, output: &mut String) -> Result<(), RegexError> {
        let mut remaining = crate::limits::MAX_VALUE_STRING_BYTES
            .checked_sub(output.len())
            .and_then(|room| room.checked_sub(self.prefix.len()))
            .ok_or(RegexError::OutputLimit)?;
        output.push_str(self.prefix);
        if let Some((matched, tokens)) = self.matched {
            for token in tokens {
                if let Some(piece) = replacement_fragment(token, matched, self.input, self.offsets)
                {
                    if piece.len() > remaining {
                        return Err(RegexError::OutputLimit);
                    }
                    remaining -= piece.len();
                    output.push_str(piece);
                }
            }
        }
        Ok(())
    }
}

struct SplitOutput {
    parts: Vec<Value>,
    layout: ValueLayout,
}

impl SplitOutput {
    fn new() -> Self {
        Self {
            parts: Vec::new(),
            layout: ValueLayout::empty(),
        }
    }

    fn into_value(self) -> Value {
        Value::List(Collection::with_layout(self.parts, self.layout))
    }

    fn append(&mut self, text: &str) {
        let value = Value::String(text.into());
        self.layout.push(value.layout(), value.kind(), None);
        self.parts.push(value);
    }
}

impl MatchBoundary<'_, '_, '_> {
    fn run_prepared<'a>(
        &mut self,
        args: &Input<'a>,
        vm: &Vm<'_>,
        (input, tokens): (&InputScratch, &[Replacement<'a>]),
    ) -> Result<Value, ExecutionError> {
        let runes = &input.runes;
        let offsets = &input.byte_offsets;
        let mut transform = match args.operation {
            Operation::Matches => {
                let found = self.find(vm, runes, 0)?.is_some();
                return Ok(Value::Boolean(found));
            }
            Operation::Replace => OutputTransform::Replace(String::new()),
            Operation::Split => OutputTransform::Split(SplitOutput::new()),
        };
        let mut cursor = 0;
        let replacement_units = if args.operation == Operation::Replace {
            data_units(0, args.replacement.len())
        } else {
            0
        };
        loop {
            let hit = self.find(vm, runes, cursor)?;
            let (start, end) = hit
                .as_ref()
                .map_or((runes.len(), runes.len()), |m| m.overall);
            if hit.is_some() && start == end {
                return Err(RegexError::EmptyMatch("pattern produced a zero-length match").into());
            }
            let text = &args.input[offsets[cursor]..offsets[start]];
            match &mut transform {
                OutputTransform::Split(split) => split.append(text),
                OutputTransform::Replace(replacement) => {
                    if replacement_units != 0 && hit.is_some() {
                        self.spend_data(replacement_units)?;
                    }
                    let fragment = ReplaceFragment {
                        prefix: text,
                        input: args.input,
                        offsets,
                        matched: hit.as_ref().map(|matched| (matched, tokens)),
                    };
                    fragment.append(replacement)?;
                }
            }
            if hit.is_none() {
                break;
            }
            cursor = end;
        }
        Ok(match transform {
            OutputTransform::Replace(replacement) => Value::String(replacement.into()),
            OutputTransform::Split(split) => split.into_value(),
        })
    }
}

impl MatchBoundary<'_, '_, '_> {
    pub(in crate::eval) fn evaluate(
        state: &mut Evaluation<'_, '_>,
        operation: Operation,
        name: &str,
        span: Span,
        args: &[Value],
    ) -> EvaluationResult<Value> {
        use Operation::{Matches, Replace, Split};
        use Value::String as Text;
        let (input, pattern, replacement, flags): (&str, &str, &str, &str) = match (operation, args)
        {
            (Matches | Split, [Text(input), Text(pattern)]) => (input, pattern, "", ""),
            (Matches, [Text(input), Text(pattern), Text(flags)]) => (input, pattern, "", flags),
            (Replace, [Text(input), Text(pattern), Text(replacement)]) => {
                (input, pattern, replacement, "")
            }
            (Replace, [Text(input), Text(pattern), Text(replacement), Text(flags)]) => {
                (input, pattern, replacement, flags)
            }
            // Collection binding has already checked the shape; only null can remain.
            _ => {
                return Err(semantic_stop(
                    Diagnostic::new(
                        span,
                        "INVALID_ARGUMENT",
                        "regex operations require nonnull arguments",
                    )
                    .at_operation(name)
                    .with_cause("DMN1.6/Table75"),
                ));
            }
        };
        let args = Input {
            operation,
            input,
            pattern,
            replacement,
            flags,
        };
        let resource = |message| -> EvaluationFailure {
            Diagnostic::new(span, "RESOURCE_LIMIT", message)
                .at_operation(name)
                .into()
        };
        let regex_failure = |error| {
            let semantic = |message, cause| {
                semantic_stop(
                    Diagnostic::new(span, "INVALID_ARGUMENT", message)
                        .at_operation(name)
                        .with_cause(cause),
                )
            };
            match error {
                RegexError::InvalidFlag(message) => semantic(message, "XPath2.0/FORX0001"),
                RegexError::InvalidPattern(message) => semantic(message, "XPath2.0/FORX0002"),
                RegexError::EmptyMatch(message) => semantic(message, "XPath2.0/FORX0003"),
                RegexError::InvalidReplacement(message) => semantic(message, "XPath2.0/FORX0004"),
                RegexError::PatternLimit(message) => resource(message),
                RegexError::OutputLimit | RegexError::StackLimit => resource("regular expression"),
            }
        };
        let failure = |error| match error {
            ExecutionError::Regex(error) => regex_failure(error),
            ExecutionError::Evaluation(error) => *error,
        };
        let mut boundary = MatchBoundary { state, span, name };
        let flags = Flags::from_bytes(args.flags.as_bytes()).map_err(regex_failure)?;
        let pattern = parse(args.pattern, flags).map_err(regex_failure)?;
        let vm = Vm::new(&pattern);
        let matches_empty = operation != Operation::Matches
            && boundary.find(&vm, &[], 0).map_err(failure)?.is_some();
        if matches_empty {
            return Err(regex_failure(RegexError::EmptyMatch(
                "pattern matches the zero-length string",
            )));
        }
        if operation == Operation::Split && args.input.is_empty() {
            return Ok(SplitOutput::new().into_value());
        }
        let tokens = if operation == Operation::Replace {
            parts(args.replacement, pattern.groups).map_err(regex_failure)?
        } else {
            Vec::new()
        };
        let input = prepare_input(args.input, operation);
        boundary
            .run_prepared(&args, &vm, (&input, &tokens))
            .map_err(failure)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pure_match_search_preserves_scalar_spans_and_reports_bad_pattern() {
        let input = prepare_input("한a🐎", Operation::Matches);
        let pattern = parse("a", Flags::default()).unwrap();
        let vm = Vm::new(&pattern);
        let mut search = vm.search(&input.runes, 0);
        let found = loop {
            if let vm::Progress::Complete(found) = search.advance().unwrap() {
                break found;
            }
        };
        assert_eq!(found, Some((1, 2)));
        assert!(input.byte_offsets.is_empty());
        assert!(matches!(
            parse("[", Flags::default()),
            Err(RegexError::InvalidPattern(_))
        ));
    }

    #[test]
    fn pure_replacement_preserves_utf8() {
        let args = Input {
            operation: Operation::Replace,
            input: "앞🐎",
            pattern: "(🐎)",
            replacement: "<$1>",
            flags: "",
        };
        let tokens = parts(args.replacement, 1).unwrap();
        let input = prepare_input(args.input, args.operation);
        let pattern = parse(args.pattern, Flags::default()).unwrap();
        let vm = Vm::new(&pattern);
        let mut search = vm.search(&input.runes, 0);
        let found = loop {
            if let vm::Progress::Complete(found) = search.advance().unwrap() {
                break search.matched(found.unwrap());
            }
        };
        let fragment = ReplaceFragment {
            prefix: "앞",
            input: args.input,
            offsets: &input.byte_offsets,
            matched: Some((&found, &tokens)),
        };
        let mut discarded = "seed".repeat(16_383);
        assert!(matches!(
            fragment.append(&mut discarded),
            Err(RegexError::OutputLimit)
        ));
        let mut result = String::new();
        fragment.append(&mut result).unwrap();
        assert_eq!(result, "앞<🐎>");
        assert!(matches!(
            parts("$", 1),
            Err(RegexError::InvalidReplacement(_))
        ));
    }

    #[test]
    fn replace_refuses_oversized_output_without_publishing_a_prefix() {
        use crate::{EvaluationOutcome, RuntimeFailure};

        let program = crate::compile(r#"replace("abc",".","xy")"#).unwrap();
        assert!(matches!(
            program.evaluate(),
            Ok(EvaluationOutcome::Value(Value::String(text))) if text.as_ref() == "xyxyxy"
        ));
        let source = format!(r#"replace("abc",".","{}")"#, "x".repeat(22_000));
        assert!(matches!(
            crate::compile(&source).unwrap().evaluate(),
            Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "replace"
        ));
    }

    #[test]
    fn pure_split_materializes_empty_parts() {
        let mut split = SplitOutput::new();
        for text in ["é", ""] {
            split.append(text);
        }
        let list = split.into_value();
        let parts = list.as_list().unwrap();
        assert_eq!(parts.len(), 2);
        assert_eq!(parts[0].as_str(), Some("é"));
        assert_eq!(parts[1].as_str(), Some(""));
    }

    #[test]
    fn replacement_preserves_unicode_around_ascii_references() {
        let program = crate::compile(r#"replace("x","(x)","é$1한\\$🐎")"#).unwrap();
        let rendered = program.evaluate_value().unwrap();
        assert_eq!(rendered.as_str(), Some("éx한$🐎"));
    }

    #[test]
    fn regex_pattern_syntax_and_limits_fail_independently() {
        let valid = crate::compile(r#"matches("a","\\p{L}\\p{L}\\p{L}\\p{L}")"#).unwrap();
        assert!(matches!(
            valid.evaluate(),
            Ok(crate::EvaluationOutcome::Value(Value::Boolean(false)))
        ));

        let malformed = crate::compile(r#"matches("a","[")"#).unwrap();
        assert!(
            matches!(malformed.evaluate(), Ok(crate::EvaluationOutcome::NullWithError(d))
            if d.code == "INVALID_ARGUMENT" && d.cause.as_ref() == "XPath2.0/FORX0002")
        );
    }

    #[test]
    fn regex_uses_string_size_limit_without_a_separate_pattern_limit() {
        let extended = format!("{}a", " ".repeat(16_384));
        let class = format!("[{}]", "a".repeat(16_384));
        for (source, expected) in [
            (format!(r#"matches("a","{extended}","x")"#), "true"),
            (format!(r#"replace("a","{extended}","z","x")"#), r#""z""#),
            (format!(r#"split("baq","{class}")"#), r#"["b","q"]"#),
        ] {
            let value = crate::compile(&source).unwrap().evaluate_value().unwrap();
            assert_eq!(value.to_json().unwrap(), expected.as_bytes());
        }
    }

    #[test]
    fn regex_fixed_pattern_limits_are_resource_errors() {
        use crate::RuntimeFailure;

        let nested = format!("{}a{}", "(".repeat(64), ")".repeat(64));
        let captures = format!("{}a", "()".repeat(129));
        let class = format!("[{}]", "a".repeat(32_769));
        for pattern in [
            nested.as_str(),
            captures.as_str(),
            "a{1048577}",
            class.as_str(),
        ] {
            let source = format!(r#"matches("a","{pattern}")"#);
            assert!(matches!(
                crate::compile(&source).unwrap().evaluate(),
                Err(RuntimeFailure::Diagnostic(d))
                    if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "matches"
            ));
        }
    }

    #[test]
    fn replacement_tokens_borrow_only_retained_spans() {
        let source = "앞$19끝$9뒷\\$말";
        assert_eq!(
            parts(source, 1).unwrap(),
            [
                Replacement::Literal("앞"),
                Replacement::Group(1),
                Replacement::Literal("9끝"),
                Replacement::Literal("뒷"),
                Replacement::Literal("$말"),
            ]
        );
        let invalid = "값$문자";
        // XPath F&O 2.0 §7.6.3, FORX0004: an unescaped dollar must precede digits.
        assert!(matches!(
            parts(invalid, 1),
            Err(RegexError::InvalidReplacement(_))
        ));
    }

    #[test]
    fn explicit_carriage_return_matches_alongside_default_dot() {
        use crate::Environment;

        let env = Environment::new(std::iter::empty::<&str>()).unwrap();
        let replacement = "x".repeat(256);
        let ordinary = env
            .compile(&format!(r#"replace("\ta", ".|\\r", "{replacement}")"#))
            .unwrap();
        let with_cr = env
            .compile(&format!(r#"replace("\ra", ".|\\r", "{replacement}")"#))
            .unwrap();
        let expected = replacement.repeat(2);
        for program in [&ordinary, &with_cr] {
            assert_eq!(
                program.evaluate_value().unwrap().as_str(),
                Some(expected.as_str())
            );
        }
    }

    #[test]
    fn replacement_keeps_prefixes_and_places_one_fragment_at_each_hit() {
        let replacement = "z".repeat(1024);
        for (input, expected) in [
            ("bb", "bb".to_owned()),
            ("ab", format!("{replacement}b")),
            ("aa", replacement.repeat(2)),
        ] {
            let source = format!(r#"replace("{input}", "a", "{replacement}")"#);
            let value = crate::compile(&source).unwrap().evaluate_value().unwrap();
            assert_eq!(value.as_str(), Some(expected.as_str()));
        }
    }

    // XPath F&O 7.6.2/7.6.3: an unmatched capture from an unsuccessful origin
    // may not appear in the replacement at a later successful origin.
    #[test]
    fn replacement_does_not_read_captures_from_a_failed_origin() {
        for (source, result) in [
            (r#"replace("acb", "(a)?b", "$0:$1")"#, "acb:"),
            (r#"replace("ab-b", "(a)?b", "$0:$1")"#, "ab:a-b:"),
        ] {
            let result_value = crate::compile(source).unwrap().evaluate_value().unwrap();
            assert_eq!(result_value.as_str(), Some(result));
        }
    }

    #[test]
    fn accepted_match_keeps_the_whole_span_with_an_unmatched_optional_capture() {
        // XPath F&O 7.6.2: group zero means the entire match, while an
        // unmatched optional capture contributes the empty string.
        let value = crate::compile(r#"replace("b", "(a)?b", "$0:$1")"#)
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(value.as_str(), Some("b:"));
    }

    #[test]
    fn anchored_regex_recovers_near_cap_values() {
        let env = crate::Environment::new(["x"]).unwrap();
        let input = "a".repeat((64 << 10) - 1);
        let prepared = env
            .prepare_input([("x", Value::new_string(input.as_bytes()).unwrap())])
            .unwrap();
        let run = |src: &str| {
            env.compile(src)
                .unwrap()
                .evaluate_prepared(&prepared)
                .unwrap()
        };
        assert!(matches!(
            run(r#"matches(x, "^a")"#),
            crate::EvaluationOutcome::Value(Value::Boolean(true))
        ));
        let crate::EvaluationOutcome::Value(Value::String(replaced)) =
            run(r#"replace(x, "^a", "A")"#)
        else {
            panic!("expected replacement text");
        };
        assert_eq!(replaced.len(), input.len());
        assert_eq!(replaced.as_bytes()[0], b'A');
        assert_eq!(&replaced[1..], &input[1..]);
    }

    // caller deadlines stop an in-progress regex at each batch.
    #[test]
    fn caller_deadline_stops_regex_evaluation() {
        use crate::{EvaluationStop, RuntimeFailure};
        use std::time::{Duration, Instant};

        // Each repeated atom offers two identical alternatives. A trailing mismatch
        // forces the VM to explore both without building a deep choice stack.
        let source = r#"matches("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "^(a|a)*b$")"#;
        let program = crate::compile(source).unwrap();
        let context =
            EvaluationContext::new().with_deadline(Instant::now() + Duration::from_millis(50));
        assert!(context.check().is_ok());
        assert!(matches!(
            program.evaluate_with_context(None, &context),
            Err(RuntimeFailure::Stopped(EvaluationStop::DeadlineExceeded))
        ));
    }

    #[test]
    fn extended_unicode_property_matches_letters_only() {
        for (source, expected) in [
            (r#"matches("한", "\\p { L }", "x")"#, true),
            (r#"matches("7", "\\p { L }", "x")"#, false),
        ] {
            let result = crate::compile(source).unwrap().evaluate_value().unwrap();
            assert_eq!(result.as_bool(), Some(expected));
        }
    }

    // a rejected flag does not start pattern preparation.
    #[test]
    fn invalid_flags_keep_their_diagnostic_with_long_patterns() {
        let env = crate::Environment::new(["p", "f"]).unwrap();
        let program = env.compile(r#"matches("a", p, f)"#).unwrap();
        let run = |pattern: &str| {
            let input = env
                .prepare_input([
                    ("p", Value::String(pattern.into())),
                    ("f", Value::String("?".into())),
                ])
                .unwrap();
            let result = program.evaluate_prepared(&input).unwrap();
            assert!(matches!(result, crate::EvaluationOutcome::NullWithError(d)
                if d.code == "INVALID_ARGUMENT" && d.cause.as_ref() == "XPath2.0/FORX0001"));
        };
        run("a");
        run(&"a".repeat(8_192));
    }

    // caller cancellation stops before running the matching batch.
    #[test]
    fn matching_boundary_rejects_cancelled_work() {
        let pattern = parse("a", Flags::default()).unwrap();
        let vm = Vm::new(&pattern);
        let (context, cancel) = EvaluationContext::cancellable();
        let mut state =
            Evaluation::with_context(None, feelite_decnum::DecimalScale::DEFAULT, &context);
        let mut boundary = MatchBoundary {
            state: &mut state,
            span: Span {
                start: 0,
                end: 0,
                line: 1,
                column: 1,
            },
            name: "matches",
        };
        cancel.cancel();
        assert!(matches!(
            boundary.find(&vm, &['a'], 0),
            Err(ExecutionError::Evaluation(error))
                if matches!(*error, EvaluationFailure::Runtime(RuntimeFailure::Stopped(_)))
        ));
    }
}

#[cfg(test)]
#[test]
fn default_dot_excludes_cr_when_selecting_capture_groups() {
    let source = |replacement: &str| format!(r#"replace("a\rb", "(a.b)|(a\rb)", "{replacement}")"#);
    for (replacement, expected) in [("X", "X"), ("$1$2", "a\rb"), ("$1", ""), ("$2", "a\rb")] {
        let result = crate::compile(&source(replacement))
            .unwrap()
            .evaluate_value();
        assert!(matches!(result, Ok(Value::String(actual)) if actual.as_ref() == expected));
    }
}

#[cfg(test)]
#[path = "spec_tests.rs"]
mod spec_tests;
