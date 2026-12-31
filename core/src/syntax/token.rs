// SPDX-License-Identifier: Apache-2.0
mod stream;

pub(super) use stream::{EndMarker, StreamingLexer};

use super::{ast::Op, names};
use crate::{Diagnostic, Span, number::literal};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

fn printable_ascii(b: u8) -> bool {
    (b' '..=b'~').contains(&b)
}

fn forbidden_in_source_text(ch: char) -> bool {
    if ch.is_ascii() {
        return !printable_ascii(ch as u8) && !matches!(ch, '\t' | '\n' | '\r');
    }
    names::excluded_non_ascii(ch)
}

#[inline(always)]
fn exponent_width(s: &str) -> Option<usize> {
    let tail = s.strip_prefix(['e', 'E'])?;
    let unsigned = tail.strip_prefix(['+', '-']).unwrap_or(tail);
    let digits = unsigned.bytes().take_while(u8::is_ascii_digit).count();
    if digits == 0 {
        None
    } else {
        Some(s.len() - unsigned.len() + digits)
    }
}

// A successful scan owns the complete token stream, including EOF.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct CompileTokens<'a> {
    tokens: Vec<Token<'a>>,
    // Preflight owns only temporary decoded text. The parser moves each
    // used payload into the AST after validation, without decoding it again.
    // The source byte cap bounds both entry count and payload bytes.
    text: Vec<String>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> CompileTokens<'a> {
        pub(super) closed spec fn token_view(&self) -> Seq<Token<'a>> { self.tokens@ }
    }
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
        let mut text = Vec::new();
        loop {
            let token = lexer.next(&mut text)?;
            tokens.push(token);
            if matches!(token.kind, TokenKind::Eof) {
                return Ok(Self { tokens, text });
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

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires 0 < self.token_view().len(),
        ensures result == self.token_view()[
            if index < self.token_view().len() { index as int } else { self.token_view().len() - 1 }
        ],
    ))]
    #[cfg_attr(verus_keep_ghost, allow(verus_impl_method_marker))]
    pub(super) fn read(&self, index: usize) -> Token<'a> {
        *self.tokens.get(index).unwrap_or_else(
            #[cfg_attr(verus_keep_ghost, verus_spec(result: (&Token<'a>) =>
                    requires 0 < self.token_view().len(),
                    ensures *result == self.token_view().last(),
                ))]
            || self.tokens.last().expect("a completed scan contains EOF"),
        )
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
            | TokenKind::NameFragment
            | TokenKind::Number(_)
            | TokenKind::Dot
            | TokenKind::DotDot
            | TokenKind::DotDotDot
            | TokenKind::Operator(Op::Plus | Op::Minus | Op::Multiply | Op::Divide | Op::Power)
    )
}

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum TokenKind<'a> {
    Number(&'a str),
    Text(usize),
    Word(&'a str),
    NameFragment,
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
    Eof,
}

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Token<'a> {
    pub(super) kind: TokenKind<'a>,
    pub(super) span: Span,
}

struct QuotedError {
    start: usize,
    end: usize,
    code: &'static str,
    message: &'static str,
}

/// Decode the payload of a token beginning with a double quote.
///
/// The borrowed UTF-8 suffix determines the error byte frontier.
#[inline(always)]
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
    let excluded = |end: usize, ch: char| QuotedError {
        start: end - ch.len_utf8(),
        end,
        code: "SUBSET_UNSUPPORTED",
        message: "this source character must be written as a code point escape",
    };
    let fail = |chars: &std::str::Chars<'_>, message| QuotedError {
        start: 0,
        end: frontier(chars),
        code: "SYNTAX_ERROR",
        message,
    };
    let mut chars = raw[1..].chars();
    let mut value = String::new();
    let mut escaping = false;
    loop {
        if !escaping {
            let tail = chars.as_str();
            let len = tail
                .bytes()
                .take_while(|&b| printable_ascii(b) && !matches!(b, b'\\' | b'"'))
                .count();
            if len != 0 {
                value.push_str(&tail[..len]);
                chars = tail[len..].chars();
            }
        }
        let Some(ch) = chars.next() else { break };
        if ('\n'..='\r').contains(&ch) {
            return Err(fail(
                &chars,
                "string literals cannot contain an unescaped line break",
            ));
        }
        if forbidden_in_source_text(ch) {
            return Err(excluded(frontier(&chars), ch));
        }
        if std::mem::take(&mut escaping) {
            if let Some((_, decoded)) = ESCAPES.iter().find(|pair| pair.0 == ch) {
                value.push(*decoded);
            } else if ch == 'u' || ch == 'U' {
                let width = if ch == 'u' { 4 } else { 6 };
                let decoded = unicode(&mut chars, width).map_err(|fault| match fault {
                    UnicodeFault::Digits => {
                        let end = frontier(&chars);
                        match raw[..end].chars().next_back() {
                            Some(ch)
                                if !('\n'..='\r').contains(&ch) && forbidden_in_source_text(ch) =>
                            {
                                excluded(end, ch)
                            }
                            _ => fail(&chars, "invalid Unicode escape"),
                        }
                    }
                    UnicodeFault::Scalar => QuotedError {
                        start: 0,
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

fn numeric_width(bytes: &[u8]) -> usize {
    let digits = |s: &[u8]| s.iter().take_while(|b| b.is_ascii_digit()).count();
    let whole = digits(bytes);
    match &bytes[whole..] {
        [b'.', first, more @ ..] if first.is_ascii_digit() => whole + 2 + digits(more),
        _ => whole,
    }
}

struct Lexer<'a> {
    source: &'a str,
    offset: usize,
    line: usize,
    column: usize,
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

    fn advance(&mut self, ch: char) {
        if ch == '\r' || ch == '\n' && !self.source[..self.offset].ends_with('\r') {
            self.line += 1;
            self.column = 1;
        } else if ch != '\n' {
            self.column += 1;
        }
        self.offset += ch.len_utf8();
    }

    #[inline(always)]
    fn skip_trivia(&mut self) -> Result<(), Diagnostic> {
        loop {
            let rest = &self.source[self.offset..];
            if let Some(&b @ (b'\t'..=b'\r' | b' ')) = rest.as_bytes().first() {
                self.advance(char::from(b));
                continue;
            }
            if self.offset == 0 && rest.starts_with('\u{feff}') {
                self.advance('\u{feff}');
                continue;
            }
            let block = rest.starts_with("/*");
            if !block && !rest.starts_with("//") {
                return Ok(());
            }
            let span = self.span(rest.len());
            self.offset += 2;
            self.column += 2;
            loop {
                let text = &self.source[self.offset..];
                let len = text
                    .as_bytes()
                    .windows(2)
                    .take_while(|pair| printable_ascii(pair[0]) && *pair != b"*/")
                    .count();
                self.offset += len;
                self.column += len;
                let tail = &text[len..];
                if block && tail.starts_with("*/") {
                    self.offset += 2;
                    self.column += 2;
                    break;
                }
                let Some(ch) = tail.chars().next() else {
                    if block {
                        return Err(syntax(span, "the comment has no closing delimiter"));
                    }
                    return Ok(());
                };
                if !block && matches!(ch, '\n' | '\r') {
                    break;
                }
                if forbidden_in_source_text(ch) {
                    return Err(unsupported(
                        self.span(ch.len_utf8()),
                        "this character cannot occur in a comment",
                    ));
                }
                self.advance(ch);
            }
        }
    }

    #[inline(always)]
    fn next(&mut self, text: &mut Vec<String>) -> Result<Token<'a>, Diagnostic> {
        self.skip_trivia()?;

        let start = self.offset;
        let rest = &self.source[start..];
        let width = names::name_prefix_len(rest, true);
        if width != 0 {
            let span = self.span(width);
            let name = &rest[..width];
            if !names::nfc(name) {
                return Err(unsupported(span, "an identifier must be in NFC"));
            }
            self.offset += width;
            self.column += name.chars().count();
            return Ok(Token {
                kind: TokenKind::Word(name),
                span,
            });
        }
        let Some(ch) = rest.chars().next() else {
            return Ok(Token {
                kind: TokenKind::Eof,
                span: self.span(0),
            });
        };
        if ch == '?' || !ch.is_ascii() {
            return Err(unsupported(
                self.span(ch.len_utf8()),
                "this character cannot occur outside a string or comment",
            ));
        }
        let mut n = ch.len_utf8();
        let kind = if ch == '"' {
            let (end, value) = decode_quoted(rest).map_err(|e| {
                let mut span = self.span(e.end);
                span.start += e.start;
                span.column += rest[..e.start].chars().count();
                Diagnostic::new(span, e.code, e.message)
            })?;
            n = end;
            let index = text.len();
            text.push(value);
            TokenKind::Text(index)
        } else if let width @ 1.. = numeric_width(rest.as_bytes()) {
            n = width;
            let tail = &rest[n..];
            if let Some(width) = exponent_width(tail) {
                let end = n + width;
                let name = names::name_prefix_len(rest, false);
                if name <= end {
                    let raw = &rest[..end];
                    let span = self.span(end);
                    return Err(match literal::check_input_width(raw) {
                        Ok(()) => syntax(span, "exponent notation is not supported"),
                        Err(failure) => failure.diagnostic(span),
                    });
                }
                n = name;
                TokenKind::NameFragment
            } else {
                let suffix = names::name_prefix_len(tail, false);
                if suffix != 0 {
                    n += suffix;
                    TokenKind::NameFragment
                } else {
                    TokenKind::Number(&rest[..n])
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
        self.offset += n;
        self.column += rest[..n].chars().count();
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
    fn unsigned_decimals_stop_before_a_range_or_a_non_digit() {
        for (input, expected) in [
            (".5＋", ".5"),
            ("1.25α", "1.25"),
            ("6..7", "6"),
            ("1e2", "1"),
            ("1e2alpha", "1"),
            ("1e2’alpha", "1"),
            ("1E-2alpha", "1"),
            ("1e+", "1"),
            (".1e+2α", ".1"),
            ("...", ""),
            ("-1", ""),
        ] {
            assert_eq!(
                &input[..numeric_width(input.as_bytes())],
                expected,
                "{input:?}"
            );
        }
    }
}
