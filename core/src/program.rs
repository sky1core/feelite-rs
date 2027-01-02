// SPDX-License-Identifier: Apache-2.0
use crate::number::WideSlots;
use crate::{
    CompileOptions, Diagnostic, Environment, EvaluationContext, EvaluationOutcome, Expression,
    PreparedInput, RuntimeFailure, Span, Value, ValueEvaluationError, compile_options, eval,
    syntax,
};
use std::sync::Arc;
#[derive(Clone, Debug, Default)]
pub struct SourceRef(pub(crate) Option<Arc<SourceRecord>>);

#[derive(Debug)]
pub(crate) struct SourceRecord {
    pub(crate) text: Arc<str>,
    pub(crate) source_id: Option<Arc<str>>,
}

impl SourceRecord {
    pub(crate) fn new(text: Arc<str>, source_id: Option<Arc<str>>) -> Arc<Self> {
        Arc::new(Self { text, source_id })
    }
}

impl SourceRef {
    pub fn source_id(&self) -> &str {
        self.0
            .as_ref()
            .and_then(|record| record.source_id.as_deref())
            .unwrap_or("")
    }

    pub fn text(&self) -> &str {
        self.0.as_ref().map_or("", |record| record.text.as_ref())
    }

    pub fn span(&self) -> Span {
        Span {
            start: 0,
            end: 0,
            line: 0,
            column: 0,
        }
    }
}

impl PartialEq for SourceRef {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        }
    }
}

impl Eq for SourceRef {}

pub struct Program {
    program: eval::LinearProgram,
    pub(crate) environment: Option<Environment>,
    pub(crate) source: Arc<SourceRecord>,
}

pub struct ParsedExpression {
    tree: syntax::ParsedTree,
    environment: Option<Environment>,
    source: Arc<SourceRecord>,
}

impl ParsedExpression {
    pub(crate) fn from_reader(
        tree: syntax::ParsedTree,
        environment: &Environment,
        source: Arc<SourceRecord>,
    ) -> Self {
        Self {
            tree,
            environment: Some(environment.clone()),
            source,
        }
    }

    pub fn expression(&self) -> Expression<'_> {
        let callbacks = match &self.environment {
            Some(env) => env.callbacks.as_ref(),
            None => &[],
        };
        Expression::new(&self.tree, callbacks)
    }

    pub fn compile(self) -> Program {
        Program {
            program: eval::LinearProgram::lower(&self.tree),
            environment: self.environment,
            source: self.source,
        }
    }
}

pub fn compile(source: &str) -> Result<Program, Diagnostic> {
    compile_with_options(source.as_bytes(), CompileOptions::default())
}

pub fn compile_with_options(
    source: &[u8],
    options: CompileOptions<'_>,
) -> Result<Program, Diagnostic> {
    Ok(parse_input(None, source, options)?.compile())
}

pub(crate) fn parse_input(
    environment: Option<&Environment>,
    source: &[u8],
    options: CompileOptions<'_>,
) -> Result<ParsedExpression, Diagnostic> {
    let (source, source_id) = compile_options::check_source_options(source, options)?;
    let tokens = syntax::CompileTokens::scan(source)
        .map_err(|err| err.at_source(&source_id.map(Arc::<str>::from)))?;
    let (names, shapes, callbacks) = environment.map_or((&[][..], &[][..], &[][..]), |env| {
        (
            env.names.as_ref(),
            env.shapes.as_ref(),
            env.callbacks.as_ref(),
        )
    });
    let source_id = source_id.map(Arc::<str>::from);
    let tree = syntax::parse_declared(source, tokens, names, shapes, callbacks)
        .map_err(|err| err.at_source(&source_id))?;
    Ok(ParsedExpression {
        tree,
        environment: environment.cloned(),
        source: SourceRecord::new(source.into(), source_id),
    })
}

impl Program {
    pub fn source(&self) -> &str {
        &self.source.text
    }

    pub fn source_ref(&self) -> SourceRef {
        SourceRef(Some(Arc::clone(&self.source)))
    }

    pub fn evaluate(&self) -> Result<EvaluationOutcome, RuntimeFailure> {
        self.evaluate_with_context(None, &EvaluationContext::new())
    }

    pub fn evaluate_prepared(
        &self,
        input: &PreparedInput,
    ) -> Result<EvaluationOutcome, RuntimeFailure> {
        self.evaluate_with_context(Some(input), &EvaluationContext::new())
    }

    pub fn evaluate_value(&self) -> Result<Value, ValueEvaluationError> {
        self.evaluate()
            .map_err(ValueEvaluationError::Runtime)?
            .into_value_result()
            .map_err(ValueEvaluationError::Diagnostic)
    }

    pub fn evaluate_prepared_value(
        &self,
        input: &PreparedInput,
    ) -> Result<Value, ValueEvaluationError> {
        self.evaluate_prepared(input)
            .map_err(ValueEvaluationError::Runtime)?
            .into_value_result()
            .map_err(ValueEvaluationError::Diagnostic)
    }

    pub fn evaluate_with_context(
        &self,
        input: Option<&PreparedInput>,
        context: &EvaluationContext,
    ) -> Result<EvaluationOutcome, RuntimeFailure> {
        self.run(input, context, &mut Evaluator::new())
    }

    fn run(
        &self,
        input: Option<&PreparedInput>,
        context: &EvaluationContext,
        evaluator: &mut Evaluator,
    ) -> Result<EvaluationOutcome, RuntimeFailure> {
        if let Some(input) = input
            && !self
                .environment
                .as_ref()
                .is_some_and(|env| Arc::ptr_eq(&env.identity, &input.backing.environment.identity))
        {
            return Err(RuntimeFailure::EnvironmentMismatch);
        }
        let stamp = |d: Diagnostic| d.at_source(&self.source.source_id);
        match eval::evaluate_host_aware(
            &self.program,
            input.map(|v| &v.backing),
            self.environment.as_ref(),
            context,
            &mut evaluator.registers,
            &mut evaluator.wide_slots,
        ) {
            Ok(EvaluationOutcome::NullWithError(d)) => {
                Ok(EvaluationOutcome::NullWithError(stamp(d)))
            }
            Ok(EvaluationOutcome::WithWarnings {
                value,
                warnings,
                error,
            }) => Ok(EvaluationOutcome::WithWarnings {
                value,
                warnings: warnings.into_iter().map(stamp).collect(),
                error: error.map(stamp),
            }),
            Ok(EvaluationOutcome::Invalid { warnings, error }) => Ok(EvaluationOutcome::Invalid {
                warnings: warnings.into_iter().map(stamp).collect(),
                error: stamp(error),
            }),
            Err(RuntimeFailure::Diagnostic(d)) => Err(RuntimeFailure::Diagnostic(stamp(d))),
            Err(failure) => Err(failure),
            Ok(outcome) => Ok(outcome),
        }
    }
}

/// Evaluates programs with the same outcome as [`Program::evaluate_with_context`].
/// Between evaluations it keeps the empty register vector and the reusable slots for wide numbers.
#[derive(Default)]
pub struct Evaluator {
    registers: Vec<Value>,
    wide_slots: WideSlots,
}

impl Evaluator {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn evaluate(
        &mut self,
        program: &Program,
        input: Option<&PreparedInput>,
        context: &EvaluationContext,
    ) -> Result<EvaluationOutcome, RuntimeFailure> {
        program.run(input, context, self)
    }
}
