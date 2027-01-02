// SPDX-License-Identifier: Apache-2.0
use super::{ParseExtent, ParsedTree, Parser};
use crate::{
    Diagnostic, Environment,
    compile_options::MAX_SOURCE_BYTES,
    syntax::token::{CompileTokens, EndMarker, StreamingLexer, limit},
};

pub(crate) struct PrefixReader<'a> {
    lexer: StreamingLexer<'a>,
    tokens: CompileTokens<'a>,
    cursor: usize,
}

impl<'a> PrefixReader<'a> {
    pub(crate) fn new(source: &'a str) -> Self {
        let (lexer, tokens) = StreamingLexer::start(source);
        Self {
            lexer,
            tokens,
            cursor: 0,
        }
    }

    pub(crate) fn at_end(&self) -> bool {
        matches!(self.lexer.marker(), EndMarker::SourceEnd)
            && self.cursor == self.tokens.marker_index()
    }

    pub(crate) fn expression(
        mut self,
        environment: &'a Environment,
    ) -> Result<(ParsedTree, Self), Diagnostic> {
        self.lexer.cover(&mut self.tokens, &mut self.cursor);
        let start_cursor = self.cursor;
        let first = self.tokens.read(start_cursor).span;
        let (tokens, result, cursor) =
            parse_prefix(self.lexer.source(), self.tokens, start_cursor, environment);
        if cursor > start_cursor
            && tokens.read(cursor - 1).span.end - first.start > MAX_SOURCE_BYTES
        {
            return Err(limit(first, "expression text exceeds the byte limit"));
        }
        let root = match result {
            Ok(root) => root,
            Err(error) => {
                if let EndMarker::Rejected(rejected) = self.lexer.marker()
                    && (cursor == tokens.marker_index() || error.span.start >= rejected.span.start)
                {
                    return Err(rejected.clone());
                }
                return Err(error);
            }
        };
        self.tokens = tokens;
        self.cursor = cursor;
        Ok((root, self))
    }
}

pub(in crate::syntax) fn parse_prefix<'a>(
    source: &'a str,
    tokens: CompileTokens<'a>,
    cursor: usize,
    environment: &'a Environment,
) -> (CompileTokens<'a>, Result<ParsedTree, Diagnostic>, usize) {
    let mut parser = Parser {
        source,
        tokens,
        cursor,
        scopes: Vec::new(),
        functions: Vec::new(),
        top_context: None,
        leading_groups: true,
        expression_stop: None,
        membership_group: None,
        first_top_function: None,
        declarations: &environment.names,
        shapes: &environment.shapes,
        callbacks: &environment.callbacks,
        brackets: Vec::new(),
        open_brackets: Vec::new(),
        extent: ParseExtent::Prefix,
    };
    let result = parser.expression().map(|root| ParsedTree {
        root,
        brackets: parser.brackets,
    });
    (parser.tokens, result, parser.cursor)
}
