// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod comparison;
mod compile_options;
mod diagnostic;
mod environment;
mod eval;
mod evaluation_context;
mod expression;
mod expression_parser;
mod host_callbacks;
mod host_shapes;
mod iteration;
mod json_interchange;
mod json_wire;
mod limits;
mod logic_truth;
mod number;
mod outcome;
mod program;
mod slot_map;
mod syntax;
mod value;

#[cfg(test)]
extern crate self as feelite;
#[cfg(test)]
#[path = "../tests/internal/mod.rs"]
#[allow(clippy::duplicate_mod)]
mod internal_numeric_tests;

#[cfg(test)]
#[path = "../tests/internal/plain_decimal_expectations.rs"]
mod plain_decimal_expectations;

#[cfg(test)]
#[path = "../tests/internal/host_callback_integration_tests.rs"]
mod host_callback_integration_tests;

pub use compile_options::CompileOptions;
pub use diagnostic::{Diagnostic, Span};
pub use environment::{BindingError, DivisionMode, Environment, EvaluationLimits, PreparedInput};
pub use evaluation_context::{CancellationSignal, ContextKey, EvaluationContext};
pub use expression::{
    Argument, BinaryOperator, Call, CalledFunction, ContextLiteral, ContextLiteralEntry,
    Expression, ExpressionKind, IterationKind, ListLiteral,
};
pub use expression_parser::ExpressionParser;
pub use host_callbacks::{
    HostCallReport, HostCallback, HostFunction, HostIssue, HostRegistrationError,
};
pub use host_shapes::{Declaration, Shape};
pub use json_interchange::JsonError;
pub use number::{Number, NumberFormatError};
pub use outcome::{EvaluationOutcome, RuntimeFailure, ValueEvaluationError};
pub use program::{Evaluator, ParsedExpression, Program, SourceRef, compile, compile_with_options};
pub use syntax::{is_declarable_name, is_field_name, is_identifier};
pub use value::{Collection, Entry, FunctionValue, Value, ValueBuildError, ValueKind};

pub(crate) use environment::PreparedInputData;
