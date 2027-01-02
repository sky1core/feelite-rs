// SPDX-License-Identifier: Apache-2.0
mod ast;
mod forms;
mod names;
mod parser;
mod token;

pub(crate) use ast::{
    Arguments, Bracket, CalleeKind, ContextEntry, Conversion, Expr, ExprKind, FilterMode,
    IterationKind, NameFallback, NamedArguments, Op, ParsedTree, RowName, ScalarConversion,
    SourceType,
};
pub(crate) use forms::{Element, Form, Formal, NamedForms, collection_forms};
pub(crate) use names::{
    Aggregate, BooleanListBuiltin, Builtin, BulkListBuiltin, CollectionBuiltin, CollectionRelation,
    ContextBuiltin, Extremum, ListBuiltin, NumericAggregate, RegexBuiltin, RegularBuiltin,
    RelationBuiltin, ScalarBuiltin, StringBuiltin, TranscendentalBuiltin, identifier, name_char,
    reserved_definition, valid_declaration_name, valid_raw_identifier,
};
pub(crate) use parser::{PrefixReader, parse_declared};
pub(crate) use token::CompileTokens;

/// Returns whether `text` has the form of an identifier: a nonempty name in
/// Unicode NFC, beginning with a name-start character and followed only by name
/// characters. In ASCII, a name starts with a letter or `_` and continues with
/// letters, digits or `_`.
///
/// Keywords such as `if` and builtin names also return `true`.
/// [`crate::Value::new_context`] and JSON conversion accept these names as
/// keys of a context value.
///
/// This checks only the form of a name, not duplicate names or size limits.
pub fn is_identifier(text: &str) -> bool {
    identifier(text)
}

/// Returns whether `text` is an identifier and not a keyword. Builtin names
/// such as `sum` and the name `item` also return `true`.
/// [`crate::Shape::context`] accepts these names as field names.
///
/// This checks only the form of a name, not duplicate names or size limits.
pub fn is_field_name(text: &str) -> bool {
    valid_raw_identifier(text)
}

/// Returns whether `text` is an identifier and not a reserved name (a keyword,
/// `partial`, a builtin name, `div` or `divround`).
/// [`crate::Environment::new`] and [`crate::Environment::from_declarations`]
/// accept these names for declared inputs, and
/// [`crate::Environment::with_host_functions`] accepts them for host functions
/// and their parameters.
///
/// This checks only the form of a name, not duplicate names or size limits.
pub fn is_declarable_name(text: &str) -> bool {
    valid_declaration_name(text)
}

#[cfg(test)]
mod tests;
