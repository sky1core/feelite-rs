// SPDX-License-Identifier: Apache-2.0
use super::{CompileTokens, Lexer, Token, TokenKind};
use crate::{Diagnostic, Span, compile_options::MAX_SOURCE_BYTES};

#[cfg(test)]
mod tests;

const GUARD: usize = 8;

pub(in crate::syntax) enum EndMarker {
    SourceEnd,
    Rejected(Diagnostic),
    Unread,
}

pub(in crate::syntax) struct StreamingLexer<'a> {
    lexer: Lexer<'a>,
    marker: EndMarker,
}

impl<'a> StreamingLexer<'a> {
    pub(in crate::syntax) fn start(source: &'a str) -> (Self, CompileTokens<'a>) {
        let mut stream = Self {
            lexer: Lexer {
                source,
                offset: 0,
                line: 1,
                column: 1,
            },
            marker: EndMarker::Unread,
        };
        let mut buffer = CompileTokens {
            tokens: Vec::new(),
            text: Vec::new(),
        };
        if stream.append_next(&mut buffer) {
            stream.append_unread(&mut buffer);
        }
        (stream, buffer)
    }

    pub(in crate::syntax) fn source(&self) -> &'a str {
        self.lexer.source
    }

    pub(in crate::syntax) fn marker(&self) -> &EndMarker {
        &self.marker
    }

    fn append_next(&mut self, buffer: &mut CompileTokens<'a>) -> bool {
        match self.lexer.next(&mut buffer.text) {
            Ok(token) => {
                buffer.tokens.push(token);
                if matches!(token.kind, TokenKind::Eof) {
                    self.marker = EndMarker::SourceEnd;
                    false
                } else {
                    true
                }
            }
            Err(error) => {
                buffer.tokens.push(Token {
                    kind: TokenKind::Eof,
                    span: Span {
                        end: error.span.start,
                        ..error.span
                    },
                });
                self.marker = EndMarker::Rejected(error);
                false
            }
        }
    }

    fn append_unread(&self, buffer: &mut CompileTokens<'a>) {
        buffer.tokens.push(Token {
            kind: TokenKind::Eof,
            span: self.lexer.span(0),
        });
    }

    pub(in crate::syntax) fn cover(&mut self, buffer: &mut CompileTokens<'a>, cursor: &mut usize) {
        if !matches!(self.marker, EndMarker::Unread) {
            return;
        }
        let frontier = buffer.tokens[*cursor]
            .span
            .start
            .saturating_add(MAX_SOURCE_BYTES);
        if covered(&buffer.tokens[..buffer.marker_index()], frontier) {
            return;
        }
        buffer.tokens.pop();
        if *cursor >= buffer.tokens.len() - *cursor {
            buffer.discard_consumed(*cursor);
            *cursor = 0;
        }

        while self.append_next(buffer) {
            if covered(&buffer.tokens, frontier) {
                self.append_unread(buffer);
                return;
            }
        }
    }
}

fn covered(tokens: &[Token<'_>], frontier: usize) -> bool {
    tokens
        .len()
        .checked_sub(GUARD + 1)
        .is_some_and(|index| tokens[index].span.start > frontier)
}

impl CompileTokens<'_> {
    fn discard_consumed(&mut self, cursor: usize) {
        if cursor == 0 {
            return;
        }
        self.tokens.drain(..cursor);
        let mut first_text = None;
        for token in &mut self.tokens {
            if let TokenKind::Text(index) = &mut token.kind {
                *index -= *first_text.get_or_insert(*index);
            }
        }
        self.text.drain(..first_text.unwrap_or(self.text.len()));
    }

    pub(in crate::syntax) fn marker_index(&self) -> usize {
        self.tokens.len() - 1
    }
}
