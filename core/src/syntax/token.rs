// SPDX-License-Identifier: Apache-2.0
use super::ast::Op;
use crate::{
    Diagnostic, Number, Span,
    number::literal::{self, DecimalDigits, TextStyle},
};

pub(super) fn space(ch: char) -> bool {
    ch.is_whitespace() || matches!(ch, '\u{180e}' | '\u{200b}' | '\u{feff}')
}

pub(super) fn name_part(ch: char) -> bool {
    matches!(ch,
        '?' | '_' | 'A'..='Z' | 'a'..='z' | '0'..='9'
        | '\u{b7}' | '\u{c0}'..='\u{d6}' | '\u{d8}'..='\u{f6}' | '\u{f8}'..='\u{36f}'
        | '\u{370}'..='\u{37d}' | '\u{37f}'..='\u{1fff}' | '\u{200c}'..='\u{200d}'
        | '\u{203f}'..='\u{2040}' | '\u{2070}'..='\u{218f}' | '\u{2c00}'..='\u{2fef}'
        | '\u{3001}'..='\u{d7ff}' | '\u{f900}'..='\u{fdcf}' | '\u{fdf0}'..='\u{fffd}'
        | '\u{10000}'..='\u{effff}')
}

pub(super) fn name_starter(ch: char) -> bool {
    name_part(ch)
        && !matches!(ch, '0'..='9' | '\u{b7}' | '\u{300}'..='\u{36f}' | '\u{203f}'..='\u{2040}')
}

// A successful scan owns the complete token stream, including EOF.
pub(crate) struct CompileTokens<'a> {
    tokens: Vec<Token<'a>>,
    // Preflight owns only temporary decoded text. The parser moves each
    // used payload into the AST after validation, without decoding it again.
    // The source byte cap bounds both entry count and payload bytes.
    text: Vec<String>,
    decimals: Vec<DecimalDigits>,
}

#[derive(Default)]
struct LiteralBuffers {
    text: Vec<String>,
    decimals: Vec<DecimalDigits>,
}

impl<'a> CompileTokens<'a> {
    pub(crate) fn scan(source: &'a str) -> Result<Self, Diagnostic> {
        let mut lexer = Lexer {
            source,
            offset: 0,
            line: 1,
            column: 1,
        };
        let mut tokens = Vec::new();
        let mut literals = LiteralBuffers::default();
        loop {
            let token = lexer.next(Some(&mut literals), &tokens)?;
            tokens.push(token);
            if matches!(token.kind, TokenKind::Eof) {
                return Ok(Self {
                    tokens,
                    text: literals.text,
                    decimals: literals.decimals,
                });
            }
        }
    }

    pub(super) fn tail(&self, index: usize) -> &[Token<'a>] {
        // The parser cursor advances only for non-EOF tokens.
        &self.tokens[index..]
    }

    pub(super) fn take_decoded_text(&mut self, index: usize) -> String {
        std::mem::take(&mut self.text[index])
    }

    pub(super) fn number(&self, index: usize) -> Number {
        self.decimals[index].into_number()
    }

    pub(super) fn read(&self, index: usize) -> Token<'a> {
        *self
            .tokens
            .get(index)
            .unwrap_or_else(|| self.tokens.last().expect("a completed scan contains EOF"))
    }
}

pub(super) struct MultiwordName {
    pub(super) span: Span,
    pub(super) entry: super::names::ReferenceName,
    pub(super) words: usize,
}

pub(super) fn multiword_name(tokens: &[Token<'_>]) -> Option<MultiwordName> {
    let (first, tail) = tokens.split_first()?;
    let TokenKind::Word(leading) = first.kind else {
        return None;
    };
    super::names::reference_names()
        .filter_map(|(spelling, entry)| {
            let (head, rest) = spelling.split_once(' ')?;
            if head != leading {
                return None;
            }
            let mut last = first.span;
            let mut words = 1;
            let mut tokens = tail.iter();
            for word in rest.split(' ') {
                let token = tokens.next()?;
                if !matches!(token.kind, TokenKind::Word(raw) if raw == word) {
                    return None;
                }
                last = token.span;
                words += 1;
            }
            Some(MultiwordName {
                span: first.span.join(last),
                entry,
                words,
            })
        })
        .max_by_key(|candidate| candidate.words)
}

pub(super) fn definition_name_part(token: TokenKind<'_>) -> bool {
    matches!(
        token,
        TokenKind::Word(_)
            | TokenKind::DigitLeadingName(_)
            | TokenKind::Number(_)
            | TokenKind::Dot
            | TokenKind::DotDot
            | TokenKind::DotDotDot
            | TokenKind::DefinitionApostrophe
            | TokenKind::Operator(Op::Plus | Op::Minus | Op::Multiply | Op::Divide | Op::Power)
    )
}

#[derive(Clone, Copy)]
pub(super) enum TokenKind<'a> {
    Number(usize),
    Text(usize),
    Word(&'a str),
    DigitLeadingName(&'a str),
    OpenList,
    CloseList,
    OpenContext,
    At,
    CloseContext,
    Comma,
    Colon,
    Dot,
    DotDot,
    DotDotDot,
    Operator(Op),
    Open,
    Close,
    DefinitionApostrophe,
    Eof,
}

#[derive(Clone, Copy)]
pub(super) struct Token<'a> {
    pub(super) kind: TokenKind<'a>,
    pub(super) span: Span,
}

pub(super) struct QuotedError {
    end: usize,
    pub(super) code: &'static str,
    pub(super) message: &'static str,
}

/// Decode the payload of a token beginning with a double quote.
///
/// The borrowed UTF-8 suffix determines the error byte frontier.
fn decode_quoted(raw: &str) -> Result<(usize, String), QuotedError> {
    const ESCAPES: &[(char, char)] = &[
        ('"', '"'),
        ('\'', '\''),
        ('\\', '\\'),
        ('n', '\n'),
        ('r', '\r'),
        ('t', '\t'),
    ];

    fn rune(chars: &mut std::str::Chars<'_>, width: usize) -> Option<u32> {
        (0..width).try_fold(0, |bits, _| {
            let digit = chars.next()?.to_digit(16)?;
            Some((bits << 4) | digit)
        })
    }

    enum UnicodeFault {
        Digits,
        Scalar,
    }

    fn unicode(chars: &mut std::str::Chars<'_>, width: usize) -> Result<char, UnicodeFault> {
        let bits = rune(chars, width).ok_or(UnicodeFault::Digits)?;
        let scalar = if width == 4
            && (0xd800..0xdc00).contains(&bits)
            && let Some(suffix) = chars.as_str().strip_prefix(r"\u")
        {
            *chars = suffix.chars();
            let next = rune(chars, 4).ok_or(UnicodeFault::Digits)?;
            char::decode_utf16([bits as u16, next as u16])
                .next()
                .and_then(Result::ok)
        } else {
            char::from_u32(bits)
        };
        scalar.ok_or(UnicodeFault::Scalar)
    }

    let frontier = |chars: &std::str::Chars<'_>| raw.len() - chars.as_str().len();
    let fail = |chars: &std::str::Chars<'_>, message| QuotedError {
        end: frontier(chars),
        code: "SYNTAX_ERROR",
        message,
    };
    let mut chars = raw[1..].chars();
    let mut value = String::new();
    let mut escaping = false;
    while let Some(ch) = chars.next() {
        if ('\n'..='\r').contains(&ch) {
            return Err(fail(
                &chars,
                "string literals cannot contain an unescaped line break",
            ));
        }
        if std::mem::take(&mut escaping) {
            if let Some((_, decoded)) = ESCAPES.iter().find(|pair| pair.0 == ch) {
                value.push(*decoded);
            } else if ch == 'u' || ch == 'U' {
                let width = if ch == 'u' { 4 } else { 6 };
                let decoded = unicode(&mut chars, width).map_err(|fault| match fault {
                    UnicodeFault::Digits => fail(&chars, "invalid Unicode escape"),
                    UnicodeFault::Scalar => QuotedError {
                        end: frontier(&chars),
                        code: "SUBSET_UNSUPPORTED",
                        message: "invalid code point escape",
                    },
                })?;
                value.push(decoded);
            } else {
                value.push('\\');
                value.push(ch);
            }
        } else if ch == '\\' {
            escaping = true;
        } else if ch == '"' {
            return Ok((frontier(&chars), value));
        } else {
            value.push(ch);
        }
    }

    let message = if escaping {
        "the string escape is incomplete"
    } else {
        "unterminated string"
    };
    Err(fail(&chars, message))
}

enum NumericHead {
    Decimal(usize),
    DigitLeadingName(usize),
    ForbiddenExponent(usize),
}

/// Measure the decimal prefix, then arbitrate with a longer name.
/// The exponent is recognized only to diagnose it as forbidden, not parsed.
fn numeric_head(source: &str) -> Option<NumericHead> {
    fn digit_width(bytes: &[u8]) -> usize {
        bytes
            .iter()
            .position(|byte| !byte.is_ascii_digit())
            .unwrap_or(bytes.len())
    }

    fn exponent_width(bytes: &[u8]) -> usize {
        let Some((b'e' | b'E', payload)) = bytes.split_first() else {
            return 0;
        };
        let sign = usize::from(matches!(payload.first(), Some(b'+' | b'-')));
        let digits = digit_width(&payload[sign..]);
        if digits == 0 { 0 } else { 1 + sign + digits }
    }

    let bytes = source.as_bytes();
    let whole = digit_width(bytes);
    let fraction = bytes[whole..].strip_prefix(b".").map_or(0, digit_width);
    let decimal = whole + fraction + usize::from(fraction != 0);
    if decimal == 0 {
        return None;
    }

    let exponent = exponent_width(&bytes[decimal..]);
    if whole != 0 {
        let tail = &source[whole..];
        let valid_name_suffix = tail
            .find(|ch| !(name_part(ch) || ch == '\u{2019}') || space(ch))
            .unwrap_or(tail.len());
        let name = whole + valid_name_suffix;
        if name > decimal + exponent {
            return Some(NumericHead::DigitLeadingName(name));
        }
    }

    Some(if exponent == 0 {
        NumericHead::Decimal(decimal)
    } else {
        NumericHead::ForbiddenExponent(decimal + exponent)
    })
}

// For an operand, a minus is unary at the beginning of a source or
// after a delimiter, infix operator, or keyword that opens an operand.
// An adjacent binary minus (e.g. 0-1e2) is not part of the numeric text.
fn numeric_input_span(previous: &[Token<'_>], span: Span) -> Span {
    adjacent_numeric_minus(previous, span.start).map_or(span, |minus| minus.join(span))
}

fn adjacent_numeric_minus(previous: &[Token<'_>], numeric_start: usize) -> Option<Span> {
    let (minus, before) = previous.split_last()?;
    if !matches!(minus.kind, TokenKind::Operator(Op::Minus)) || minus.span.end != numeric_start {
        return None;
    }
    match before.last().map(|token| token.kind) {
        None
        | Some(
            TokenKind::Open
            | TokenKind::OpenList
            | TokenKind::Colon
            | TokenKind::Comma
            | TokenKind::DotDot
            | TokenKind::Operator(_)
            | TokenKind::Word("if" | "then" | "else" | "in" | "return" | "satisfies" | "and" | "or"),
        ) => Some(minus.span),
        Some(TokenKind::Close) if closes_function_header(before) => Some(minus.span),
        _ => None,
    }
}

// A function's parameter delimiter opens the body, unlike closing
// parentheses after a group or a call. Supported formals contain no
// nested parentheses. Search back only through that delimiter's contents,
// once for a numeric token after the header; do not rescan a function body.
fn closes_function_header(previous: &[Token<'_>]) -> bool {
    let mut header = previous[..previous.len() - 1].iter().rev();
    match header.find(|token| matches!(token.kind, TokenKind::Open | TokenKind::Close)) {
        Some(token) if matches!(token.kind, TokenKind::Open) => {
            matches!(
                header.next().map(|token| token.kind),
                Some(TokenKind::Word("function"))
            )
        }
        _ => false,
    }
}

pub(super) struct Lexer<'a> {
    pub(super) source: &'a str,
    pub(super) offset: usize,
    pub(super) line: usize,
    pub(super) column: usize,
}

pub(super) fn syntax(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(span, "SYNTAX_ERROR", message)
}

pub(super) fn limit(span: Span, message: &'static str) -> Diagnostic {
    Diagnostic::new(span, "COMPILE_LIMIT", message)
}

pub(super) fn unsupported(span: Span, message: &'static str) -> Diagnostic {
    Diagnostic::new(span, "SUBSET_UNSUPPORTED", message)
}

pub(super) fn excluded_range(open: Span) -> Diagnostic {
    Diagnostic::new(
        open,
        "SUBSET_UNSUPPORTED",
        "range values are outside the FEEL subset",
    )
}

impl<'a> Lexer<'a> {
    pub(super) fn span(&self, bytes: usize) -> Span {
        Span {
            start: self.offset,
            end: self.offset + bytes,
            line: self.line,
            column: self.column,
        }
    }

    pub(super) fn skip(&mut self, bytes: usize) {
        let start = self.offset;
        let text = &self.source[start..start + bytes];
        for (i, ch) in text.char_indices() {
            if ch == '\r'
                || ch == '\n'
                    && self.source.as_bytes().get((start + i).wrapping_sub(1)) != Some(&b'\r')
            {
                self.line += 1;
                self.column = 1;
            } else if ch != '\n' {
                self.column += 1;
            }
        }
        self.offset += bytes;
    }

    fn skip_trivia(&mut self) -> Result<(), Diagnostic> {
        loop {
            let rest = &self.source[self.offset..];
            if let Some(ch) = rest.chars().next().filter(|ch| space(*ch)) {
                self.skip(ch.len_utf8());
            } else if let Some(content) = rest.strip_prefix("//") {
                self.skip(2 + content.find(['\n', '\r']).unwrap_or(content.len()));
            } else if let Some(content) = rest.strip_prefix("/*") {
                self.skip(
                    2 + content.find("*/").map(|n| n + 2).ok_or_else(|| {
                        syntax(
                            self.span(rest.len()),
                            "the comment has no closing delimiter",
                        )
                    })?,
                );
            } else {
                break;
            }
        }

        Ok(())
    }

    fn forbidden_exponent(&self, width: usize, previous: &[Token<'a>]) -> Diagnostic {
        let token = self.span(width);
        let input = numeric_input_span(previous, token);
        let text = &self.source[input.start..input.end];
        match literal::check_input_width(text) {
            Err(failure) => failure.diagnostic(input, &self.source[token.start..token.end]),
            Ok(()) => syntax(
                token,
                "numeric literals use decimal digits without an exponent suffix",
            ),
        }
    }

    // Binding names never accept a quoted token. Reject it without decoding
    // a payload the caller cannot use.
    pub(super) fn next_binding(&mut self) -> Result<Token<'a>, Diagnostic> {
        self.next(None, &[])
    }

    fn next(
        &mut self,
        literals: Option<&mut LiteralBuffers>,
        previous: &[Token<'a>],
    ) -> Result<Token<'a>, Diagnostic> {
        self.skip_trivia()?;

        let start = self.offset;
        let rest = &self.source[start..];
        let Some(ch) = rest.chars().next() else {
            return Ok(Token {
                kind: TokenKind::Eof,
                span: self.span(0),
            });
        };
        let continuation = |c| name_part(c) || c == '\u{2019}';
        let mut n = ch.len_utf8();
        let kind = if ch == '"' {
            let Some(literals) = literals else {
                return Err(syntax(
                    self.span(n),
                    "a binding name cannot contain a quoted literal",
                ));
            };
            let (end, value) = decode_quoted(rest)
                .map_err(|e| Diagnostic::new(self.span(e.end), e.code, e.message))?;
            n = end;
            let index = literals.text.len();
            literals.text.push(value);
            TokenKind::Text(index)
        } else if let Some(head) = numeric_head(rest) {
            match head {
                NumericHead::Decimal(width) => {
                    n = width;
                    let raw = &rest[..n];
                    if let Some(literals) = literals {
                        let input = numeric_input_span(previous, self.span(n));
                        let digits = literal::digits(
                            &self.source[input.start..input.end],
                            TextStyle::SourceToken,
                        )
                        .map_err(|failure| failure.diagnostic(input, raw))?;
                        let index = literals.decimals.len();
                        literals.decimals.push(digits);
                        TokenKind::Number(index)
                    } else {
                        // In a binding selector this is source spelling, not a
                        // numeric AST operand; keeping the token borrowed is enough.
                        TokenKind::DigitLeadingName(raw)
                    }
                }
                NumericHead::DigitLeadingName(width) => {
                    n = width;
                    TokenKind::DigitLeadingName(&rest[..n])
                }
                NumericHead::ForbiddenExponent(width) => {
                    return Err(self.forbidden_exponent(width, previous));
                }
            }
        } else if let Some((_, op)) = [("!=", Op::Ne), ("<=", Op::Le), (">=", Op::Ge)]
            .into_iter()
            .find(|(token, _)| rest.starts_with(token))
        {
            n = 2;
            TokenKind::Operator(op)
        } else {
            match ch {
                '(' => TokenKind::Open,
                '[' => TokenKind::OpenList,
                ']' => TokenKind::CloseList,
                '{' => TokenKind::OpenContext,
                '}' => TokenKind::CloseContext,
                ',' => TokenKind::Comma,
                ':' => TokenKind::Colon,
                '.' if rest.starts_with("...") => {
                    n = 3;
                    TokenKind::DotDotDot
                }
                '.' if rest.starts_with("..") => {
                    n = 2;
                    TokenKind::DotDot
                }
                '.' => TokenKind::Dot,
                ')' => TokenKind::Close,
                '+' => TokenKind::Operator(Op::Plus),
                '-' => TokenKind::Operator(Op::Minus),
                '*' if rest.starts_with("**") => {
                    n = 2;
                    TokenKind::Operator(Op::Power)
                }
                '*' => TokenKind::Operator(Op::Multiply),
                '/' => TokenKind::Operator(Op::Divide),
                '=' => TokenKind::Operator(Op::Eq),
                '<' => TokenKind::Operator(Op::Lt),
                '>' => TokenKind::Operator(Op::Gt),
                c if name_part(c) => {
                    n = rest
                        .char_indices()
                        .take_while(|(_, c)| continuation(*c) && !space(*c))
                        .map(|(i, c)| i + c.len_utf8())
                        .last()
                        .unwrap_or(n);
                    TokenKind::Word(&rest[..n])
                }
                '\u{2019}' => TokenKind::DefinitionApostrophe,
                '@' => TokenKind::At,
                // No parser production can consume this character. A
                // failed lexical token must not survive to shape planning.
                _ => {
                    return Err(syntax(
                        self.span(n),
                        format!("the parser cannot accept token {ch}"),
                    ));
                }
            }
        };

        let span = self.span(n);
        self.skip(n);
        Ok(Token { kind, span })
    }
}

#[cfg(test)]
mod quote_tests {
    use super::*;

    #[test]
    fn quote_decodes_scalars_and_preserves_non_escapes() {
        let source = r#""한\u0041\U01f600\ud83d\ude00\d\'\n\r\t\"\\" else"#;
        let (end, text) = decode_quoted(source).unwrap_or_else(|err| panic!("{}", err.message));
        assert_eq!(&source[end..], " else");
        assert_eq!(text, "한A😀😀\\d'\n\r\t\"\\");
    }

    // malformed string escapes are syntax
    // errors; well-formed but unsupported scalar spellings are excluded.
    #[test]
    fn quote_error_frontiers_distinguish_syntax_from_unsupported_scalars() {
        let malformed = r#""한\u0é""#;
        let high_then_nonlow = r#""\uD800\u0041""#;
        let high_then_bad_digit = r#""\uD800\u0é""#;
        let high_then_long = r#""\uD800\U000041""#;
        let isolated_low = r#""\uDC00""#;
        let outside_unicode = r#""\U110000""#;
        for (source, end, code, message) in [
            (
                malformed,
                malformed.len() - 1,
                "SYNTAX_ERROR",
                "invalid Unicode escape",
            ),
            (
                high_then_bad_digit,
                high_then_bad_digit.len() - 1,
                "SYNTAX_ERROR",
                "invalid Unicode escape",
            ),
            (
                high_then_nonlow,
                high_then_nonlow.len() - 1,
                "SUBSET_UNSUPPORTED",
                "invalid code point escape",
            ),
            (
                high_then_long,
                7,
                "SUBSET_UNSUPPORTED",
                "invalid code point escape",
            ),
            (
                isolated_low,
                isolated_low.len() - 1,
                "SUBSET_UNSUPPORTED",
                "invalid code point escape",
            ),
            (
                outside_unicode,
                outside_unicode.len() - 1,
                "SUBSET_UNSUPPORTED",
                "invalid code point escape",
            ),
            (
                "\"x\\",
                3,
                "SYNTAX_ERROR",
                "the string escape is incomplete",
            ),
            (
                "\"x\\\r",
                4,
                "SYNTAX_ERROR",
                "string literals cannot contain an unescaped line break",
            ),
            ("\"x", 2, "SYNTAX_ERROR", "unterminated string"),
        ] {
            let Err(error) = decode_quoted(source) else {
                panic!("expected rejection for {source:?}");
            };
            assert_eq!((error.end, error.code, error.message), (end, code, message));
        }
    }
}

#[cfg(test)]
mod numeric_head_tests {
    use super::*;

    #[test]
    fn fractional_and_exponent_widths_and_longer_names_are_distinct() {
        fn classify(input: &str) -> Option<(u8, &str)> {
            match numeric_head(input)? {
                NumericHead::Decimal(n) => Some((0, &input[..n])),
                NumericHead::DigitLeadingName(n) => Some((1, &input[..n])),
                NumericHead::ForbiddenExponent(n) => Some((2, &input[..n])),
            }
        }

        for (input, expected) in [
            (".5＋", Some((0, ".5"))),
            ("1.25α", Some((0, "1.25"))),
            ("6..7", Some((0, "6"))),
            ("1e2", Some((2, "1e2"))),
            ("1e2alpha", Some((1, "1e2alpha"))),
            ("1e2’alpha", Some((1, "1e2’alpha"))),
            ("1E-2alpha", Some((2, "1E-2"))),
            ("1e+", Some((1, "1e"))),
            (".1e+2α", Some((2, ".1e+2"))),
            ("...", None),
        ] {
            assert_eq!(classify(input), expected, "{input:?}");
        }
    }
}
