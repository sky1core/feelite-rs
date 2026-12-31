// SPDX-License-Identifier: Apache-2.0
use crate::{
    Diagnostic, Environment, ParsedExpression, program::SourceRecord, syntax::PrefixReader,
};
use std::sync::Arc;

pub struct ExpressionParser<'a> {
    environment: &'a Environment,
    source: Arc<SourceRecord>,
    reader: PrefixReader<'a>,
}

impl Environment {
    pub fn expression_parser<'a>(&'a self, source: &'a str) -> ExpressionParser<'a> {
        ExpressionParser {
            environment: self,
            source: SourceRecord::new(source.into(), None),
            reader: PrefixReader::new(source),
        }
    }
}

impl<'a> ExpressionParser<'a> {
    pub fn at_end(&self) -> bool {
        self.reader.at_end()
    }

    pub fn expression(mut self) -> Result<(ParsedExpression, ExpressionParser<'a>), Diagnostic> {
        let (root, reader) = self.reader.expression(self.environment)?;
        self.reader = reader;
        let parsed =
            ParsedExpression::from_reader(root, self.environment, Arc::clone(&self.source));
        Ok((parsed, self))
    }
}
