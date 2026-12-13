// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::syntax::RegexBuiltin as Operation;

mod front;
mod unicode_tables;
mod vm;

#[cfg(test)]
use crate::EvaluationContext;
use front::{Flags, RegexError, SourceText, parse};
use vm::{Match, Vm};

enum OutputTransform {
    Replace,
    Split,
}

enum Output {
    Boolean(bool),
    String(String),
    List(SplitOutput),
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
    contains_cr: bool,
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
        excludes_cr: bool,
    ) -> Result<Option<Match>, ExecutionError> {
        self.spend_data(1)?;
        let mut search = vm.search(input, origin, excludes_cr);
        loop {
            if let vm::Progress::Complete(hit) = search.advance()? {
                return Ok(hit.map(|overall| search.matched(overall)));
            }
            self.spend_data(1)?;
        }
    }
}

#[derive(Clone, Copy)]
struct OutputLimits {
    string_bytes: usize,
    split_rows: usize,
}

fn prepare_input(input: &str, operation: Operation) -> InputScratch {
    let mut scratch = InputScratch {
        contains_cr: false,
        runes: Vec::with_capacity(input.len()),
        byte_offsets: if operation == Operation::Matches {
            Vec::new()
        } else {
            Vec::with_capacity(input.len() + 1)
        },
    };
    for (byte, ch) in input.char_indices() {
        scratch.contains_cr |= ch == '\r';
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
    fn append(&self, output: &mut String, limit: usize) -> Result<(), RegexError> {
        let mut remaining = limit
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

    fn append(&mut self, text: &str, max_rows: usize) -> Result<(), RegexError> {
        if self.parts.len() >= max_rows {
            return Err(RegexError::OutputLimit);
        }
        let value = Value::String(text.into());
        self.layout.push(value.layout(), value.kind(), None);
        self.parts.push(value);
        Ok(())
    }
}

impl MatchBoundary<'_, '_, '_> {
    fn run_prepared<'a>(
        &mut self,
        args: &Input<'a>,
        dot_excludes_cr: bool,
        vm: &Vm<'_>,
        (input, tokens): (&InputScratch, &[Replacement<'a>]),
        limits: OutputLimits,
    ) -> Result<Output, ExecutionError> {
        let runes = &input.runes;
        let offsets = &input.byte_offsets;
        let transform = match args.operation {
            Operation::Matches => {
                let found = self.find(vm, runes, 0, dot_excludes_cr)?.is_some();
                return Ok(Output::Boolean(found));
            }
            Operation::Replace => OutputTransform::Replace,
            Operation::Split => OutputTransform::Split,
        };
        let mut replacement = String::new();
        let mut split = SplitOutput::new();
        let mut cursor = 0;
        let replacement_units = if args.operation == Operation::Replace {
            data_units(0, args.replacement.len())
        } else {
            0
        };
        loop {
            let hit = self.find(vm, runes, cursor, dot_excludes_cr)?;
            let (start, end) = hit
                .as_ref()
                .map_or((runes.len(), runes.len()), |m| m.overall);
            if hit.is_some() && start == end {
                return Err(RegexError::EmptyMatch("pattern produced a zero-length match").into());
            }
            let text = &args.input[offsets[cursor]..offsets[start]];
            match transform {
                OutputTransform::Split => split.append(text, limits.split_rows)?,
                OutputTransform::Replace => {
                    if replacement_units != 0 && hit.is_some() {
                        self.spend_data(replacement_units)?;
                    }
                    let fragment = ReplaceFragment {
                        prefix: text,
                        input: args.input,
                        offsets,
                        matched: hit.as_ref().map(|matched| (matched, tokens)),
                    };
                    fragment.append(&mut replacement, limits.string_bytes)?;
                }
            }
            if hit.is_none() {
                break;
            }
            cursor = end;
        }
        Ok(match transform {
            OutputTransform::Replace => Output::String(replacement),
            OutputTransform::Split => Output::List(split),
        })
    }
}

fn compare_shadow(
    primary: &Output,
    alternate: Result<Output, ExecutionError>,
) -> Result<bool, ExecutionError> {
    match (primary, alternate) {
        (Output::Boolean(a), Ok(Output::Boolean(b))) => Ok(*a == b),
        (Output::String(a), Ok(Output::String(b))) => Ok(*a == b),
        (Output::List(a), Ok(Output::List(b))) => Ok(a
            .parts
            .iter()
            .map(Value::as_str)
            .eq(b.parts.iter().map(Value::as_str))),
        (
            _,
            Err(
                error @ (ExecutionError::Evaluation(_)
                | ExecutionError::Regex(RegexError::OutputLimit)),
            ),
        ) => Err(error),
        _ => Ok(false),
    }
}

fn publish(output: Output) -> Value {
    match output {
        Output::Boolean(value) => Value::Boolean(value),
        Output::String(value) => Value::String(value.into()),
        Output::List(split) => Value::List(Collection::with_layout(split.parts, split.layout)),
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
        let primary_failure = |error| {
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
                RegexError::SubsetRestriction(message) => EvaluationFailure::SubsetStop(
                    Diagnostic::new(span, "SUBSET_UNSUPPORTED", message).at_operation(name),
                ),
                RegexError::OutputLimit | RegexError::StackLimit => resource("regular expression"),
            }
        };
        let failure = |error| match error {
            ExecutionError::Regex(error) => primary_failure(error),
            ExecutionError::Evaluation(error) => *error,
        };
        let value_limits = state.value_limits();
        let limits = OutputLimits {
            string_bytes: value_limits.max_string_bytes(),
            split_rows: value_limits.max_generated_items().saturating_sub(1),
        };
        let mut boundary = MatchBoundary { state, span, name };
        let pattern = SourceText::new(args.pattern).map_err(primary_failure)?;
        let flags = Flags::from_bytes(args.flags.as_bytes()).map_err(primary_failure)?;
        let pattern = parse(pattern, flags).map_err(primary_failure)?;
        let vm = Vm::new(&pattern);
        let matches_empty = operation != Operation::Matches
            && boundary
                .find(&vm, &[], 0, false)
                .map_err(failure)?
                .is_some();
        if matches_empty {
            return Err(primary_failure(RegexError::EmptyMatch(
                "pattern matches the zero-length string",
            )));
        }
        if operation == Operation::Split && args.input.is_empty() {
            return Ok(publish(Output::List(SplitOutput::new())));
        }
        let tokens = if operation == Operation::Replace {
            parts(args.replacement, pattern.groups).map_err(primary_failure)?
        } else {
            Vec::new()
        };
        let input = prepare_input(args.input, operation);
        let prepared = (&input, tokens.as_slice());
        let value = boundary
            .run_prepared(&args, false, &vm, prepared, limits)
            .map_err(failure)?;
        if pattern.default_dot && input.contains_cr {
            let comparison = boundary.run_prepared(&args, true, &vm, prepared, limits);
            if !compare_shadow(&value, comparison).map_err(failure)? {
                return Err(EvaluationFailure::SubsetStop(
                    Diagnostic::new(
                        span,
                        "SUBSET_UNSUPPORTED",
                        "default-mode dot carriage-return equivalence could not be established",
                    )
                    .at_operation(name),
                ));
            }
        }
        Ok(publish(value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pure_match_search_preserves_scalar_spans_and_reports_bad_pattern() {
        let input = prepare_input("한a🐎", Operation::Matches);
        let pattern = parse(SourceText::new("a").unwrap(), Flags::default()).unwrap();
        let vm = Vm::new(&pattern);
        let mut search = vm.search(&input.runes, 0, false);
        let found = loop {
            if let vm::Progress::Complete(found) = search.advance().unwrap() {
                break found;
            }
        };
        assert_eq!(found, Some((1, 2)));
        assert!(input.byte_offsets.is_empty());
        assert!(matches!(
            parse(SourceText::new("[").unwrap(), Flags::default()),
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
        let pattern = parse(SourceText::new(args.pattern).unwrap(), Flags::default()).unwrap();
        let vm = Vm::new(&pattern);
        let mut search = vm.search(&input.runes, 0, false);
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
        let mut discarded = String::from("seed");
        let cap_after_prefix_before_capture = 9;
        assert!(matches!(
            fragment.append(&mut discarded, cap_after_prefix_before_capture),
            Err(RegexError::OutputLimit)
        ));
        let mut result = String::new();
        fragment.append(&mut result, 30).unwrap();
        assert_eq!(publish(Output::String(result)).as_str(), Some("앞<🐎>"));
        assert!(matches!(
            parts("$", 1),
            Err(RegexError::InvalidReplacement(_))
        ));
    }

    #[test]
    fn replace_refuses_oversized_output_without_publishing_a_prefix() {
        use crate::{EvaluationOptions, EvaluationOutcome, RuntimeFailure};

        let program = crate::compile(r#"replace("abc",".","xy")"#).unwrap();
        assert!(matches!(
            program.evaluate(),
            Ok(EvaluationOutcome::Value(Value::String(text))) if text.as_ref() == "xyxyxy"
        ));
        let options = EvaluationOptions {
            max_string_bytes: 4,
            ..EvaluationOptions::default()
        };
        assert!(matches!(
            program.evaluate_with_options(None, &EvaluationContext::new(), options),
            Err(RuntimeFailure::Diagnostic(d))
                if d.code == "RESOURCE_LIMIT" && d.operation.as_ref() == "replace"
        ));
    }

    #[test]
    fn pure_split_materializes_empty_parts_and_rejects_item_overflow() {
        let mut split = SplitOutput::new();
        for text in ["é", ""] {
            split.append(text, 16).unwrap();
        }
        let mut no_rows = SplitOutput::new();
        assert!(matches!(
            no_rows.append("é", 0),
            Err(RegexError::OutputLimit)
        ));
        assert!(publish(Output::List(no_rows)).as_list().unwrap().is_empty());
        let list = publish(Output::List(split));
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
    fn required_comparison_preserves_the_public_replacement() {
        use crate::Environment;

        let env = Environment::new(std::iter::empty::<&str>()).unwrap();
        let replacement = "x".repeat(256);
        let ordinary = env
            .compile(&format!(r#"replace("\ta", ".|\\r", "{replacement}")"#))
            .unwrap();
        let compared = env
            .compile(&format!(r#"replace("\ra", ".|\\r", "{replacement}")"#))
            .unwrap();
        let expected = replacement.repeat(2);
        for program in [&ordinary, &compared] {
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
        use crate::{EvaluationOptions, EvaluationStop, RuntimeFailure};
        use std::time::{Duration, Instant};

        // Each repeated atom offers two identical alternatives. A trailing mismatch
        // forces the VM to explore both without building a deep choice stack.
        let source = r#"matches("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "^(a|a)*b$")"#;
        let program = crate::compile(source).unwrap();
        let context =
            EvaluationContext::new().with_deadline(Instant::now() + Duration::from_millis(50));
        assert!(context.check().is_ok());
        assert!(matches!(
            program.evaluate_with_options(None, &context, EvaluationOptions::default()),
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

    // An alternate engine stack limit prevents equivalence. Public limits propagate.
    #[test]
    fn shadow_engine_bounds_are_distinct_from_public_limits() {
        let primary = Output::Boolean(true);
        assert!(matches!(
            compare_shadow(&primary, Err(RegexError::StackLimit.into())),
            Ok(false)
        ));
        assert!(matches!(
            compare_shadow(&primary, Err(RegexError::OutputLimit.into())),
            Err(ExecutionError::Regex(RegexError::OutputLimit))
        ));
        assert!(matches!(
            compare_shadow(&primary, Ok(Output::Boolean(false))),
            Ok(false)
        ));
        assert!(matches!(
            compare_shadow(&primary, Ok(Output::Boolean(true))),
            Ok(true)
        ));
    }

    // caller cancellation stops before running the matching batch.
    #[test]
    fn matching_boundary_rejects_cancelled_work() {
        let pattern = parse(SourceText::new("a").unwrap(), Flags::default()).unwrap();
        let vm = Vm::new(&pattern);
        let (context, cancel) = EvaluationContext::cancellable();
        let mut state = Evaluation::with_context(
            None,
            feelite_decnum::DecimalScale::DEFAULT,
            EvaluationLimits::DEFAULT,
            &context,
        );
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
            boundary.find(&vm, &['a'], 0, false),
            Err(ExecutionError::Evaluation(error))
                if matches!(*error, EvaluationFailure::Runtime(RuntimeFailure::Stopped(_)))
        ));
    }
}

// Comparing the two interpretations of dot requires equal final replacement text.
#[cfg(test)]
#[test]
fn captured_replacements_require_output_equivalence_not_just_span_equivalence() {
    let source = |replacement: &str| format!(r#"replace("a\rb", "(a.b)|(a\rb)", "{replacement}")"#);
    for (replacement, expected) in [("X", "X"), ("$1$2", "a\rb")] {
        let result = crate::compile(&source(replacement))
            .unwrap()
            .evaluate_value();
        assert!(matches!(result, Ok(Value::String(actual)) if actual.as_ref() == expected));
    }
    let result = crate::compile(&source("$1")).unwrap().evaluate();
    assert!(matches!(
        result,
        Ok(crate::EvaluationOutcome::Invalid { error, .. }) if error.code == "SUBSET_UNSUPPORTED"
    ));
}

#[cfg(test)]
#[path = "spec_tests.rs"]
mod spec_tests;
