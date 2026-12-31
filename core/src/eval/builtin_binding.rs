// SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::syntax::{
    CollectionBuiltin as C, Element, Form, Formal, ListBuiltin as L, RegularBuiltin,
    StringBuiltin as Str, collection_forms,
};
use crate::value::{Kinds, ValueKind};

impl Element {
    fn kind(self) -> Option<ValueKind> {
        match self {
            Self::String => Some(ValueKind::String),
            Self::Context => Some(ValueKind::Context),
            Self::Any => None,
        }
    }
}

fn conforms(value: &Value, formal: Formal) -> bool {
    if matches!(value, Value::Null) {
        return true;
    }
    match formal {
        Formal::Any => true,
        Formal::Number => matches!(value, Value::Number(_)),
        Formal::String => matches!(value, Value::String(_)),
        Formal::Context => matches!(value, Value::Context(_)),
        Formal::List(element) => match value {
            Value::List(list) => element
                .kind()
                .is_none_or(|kind| list.layout().child_kinds.fits(Kinds::nullable(kind))),
            _ => false,
        },
    }
}

/// Whether the list of this one value conforms.
fn conforms_in_list(value: &Value, formal: Formal) -> bool {
    match formal {
        Formal::List(element) => element.kind().is_none_or(|kind| value.kind() == kind),
        _ => false,
    }
}

enum ArgumentMatch {
    Arity,
    Type,
    /// A value conforms only as a list of one item.
    Wrapped,
    /// A list of one item conforms only as that item.
    Unwrapped,
    Accepted,
}

fn match_candidates(
    values: &[Value],
    candidates: impl Iterator<Item = &'static [Formal]>,
) -> ArgumentMatch {
    // Signature tables and fixed prefixes are bounded. All variable-length
    // kind judgments use the already collected argument or value summary.
    let mut matching_arity = false;
    let mut conversion = None;
    'signature: for signature in candidates {
        if signature.len() != values.len() {
            continue;
        }
        matching_arity = true;
        let mut converted = None;
        for (formal, value) in signature.iter().copied().zip(values) {
            if conforms(value, formal) {
                continue;
            }
            converted = Some(
                if let Some([item]) = value.as_list()
                    && conforms(item, formal)
                {
                    ArgumentMatch::Unwrapped
                } else if conforms_in_list(value, formal) {
                    ArgumentMatch::Wrapped
                } else {
                    continue 'signature;
                },
            );
        }
        if converted.is_none() {
            // A direct signature takes priority over any singleton conversion.
            return ArgumentMatch::Accepted;
        }
        conversion = converted;
    }
    match conversion {
        Some(conversion) => conversion,
        None if matching_arity => ArgumentMatch::Type,
        None => ArgumentMatch::Arity,
    }
}

pub(super) struct IntegerSlots {
    pub first: Option<i64>,
    pub length: Option<Option<i64>>,
}

impl IntegerSlots {
    pub(super) fn bind(
        span: Span,
        builtin: RegularBuiltin,
        operation: &str,
        args: &[Value],
    ) -> EvaluationResult<Self> {
        let (first, length) = match (builtin, args) {
            (RegularBuiltin::Collection(C::List(L::Remove)), [_, first]) => (Some(first), None),
            (RegularBuiltin::Collection(C::List(L::InsertBefore | L::Replace)), [_, first, _]) => {
                (Some(first), None)
            }
            (
                RegularBuiltin::Collection(C::List(L::Sublist) | C::String(Str::Substring)),
                [_, first, rest @ ..],
            ) if rest.len() <= 1 => (Some(first), rest.first()),
            _ => (None, None),
        };
        let project = |value| match value {
            Some(value) => numeric::integer_argument(span, operation, value),
            None => Ok(None),
        };
        Ok(Self {
            first: project(first)?,
            length: length
                .map(|value| numeric::integer_argument(span, operation, value))
                .transpose()?,
        })
    }
}

pub(super) fn validate_call(
    span: Span,
    builtin: RegularBuiltin,
    operation: &str,
    args: BuiltinArguments<'_>,
) -> EvaluationResult<()> {
    if let RegularBuiltin::Collection(collection) = builtin {
        check_collection_arguments(span, collection, operation, args)?;
    }
    Ok(())
}

/// The items of a function that takes one list or its items as separate arguments.
#[derive(Clone, Copy)]
pub(super) enum ItemDomain {
    Boolean,
    Number,
    Comparable,
}

impl ItemDomain {
    /// Whether items of these kinds, apart from null, belong to the domain.
    fn takes(self, kinds: Kinds) -> bool {
        let only = |kind| kinds.fits(Kinds::nullable(kind));
        match self {
            Self::Boolean => only(ValueKind::Boolean),
            Self::Number => only(ValueKind::Number),
            Self::Comparable => only(ValueKind::Number) || only(ValueKind::String),
        }
    }
}

/// The items of a list or variadic call and their kinds.
pub(super) fn call_items<'a>(
    span: Span,
    name: &str,
    args: BuiltinArguments<'a>,
    domain: ItemDomain,
) -> EvaluationResult<(&'a [Value], Kinds)> {
    match args.values {
        [] => Err(arity_error(span, name)),
        [Value::Null] => Err(builtin_collection::failure(
            span,
            name,
            "a list value is required",
        )),
        [Value::List(list)] => Ok((list.as_slice(), list.layout().child_kinds)),
        _ if args.form.is_some() => Err(if domain.takes(args.kinds) {
            list_required(span, name)
        } else {
            kinds_mismatch(span, name)
        }),
        values => Ok((values, args.kinds)),
    }
}

/// The error for a call whose items the function does not take.
pub(super) fn refused_items(
    span: Span,
    name: &str,
    args: BuiltinArguments<'_>,
    kinds: Kinds,
    domain: ItemDomain,
) -> EvaluationFailure {
    if domain.takes(kinds) {
        builtin_collection::failure(span, name, "the function does not take a null item")
    } else if domain.takes(unwrapped_kinds(args.values)) {
        unwrap_refused(span, name)
    } else {
        kinds_mismatch(span, name)
    }
}

fn kinds_mismatch(span: Span, name: &str) -> EvaluationFailure {
    type_error(span, name, "argument types do not match this function")
}

/// The kinds of the items if every argument that is a list of one item stood for that item.
fn unwrapped_kinds(args: &[Value]) -> Kinds {
    if let [Value::List(list)] = args {
        return match list.as_slice() {
            [Value::List(inner)] => inner.layout().child_kinds,
            _ => list.layout().child_kinds,
        };
    }
    let mut kinds = Kinds::EMPTY;
    for arg in args {
        let item = match arg.as_list() {
            Some([item]) => item,
            _ => arg,
        };
        kinds = kinds.union(Kinds::of(item.kind()));
    }
    kinds
}

pub(super) fn bind_boolean<'a>(
    span: Span,
    name: &str,
    args: BuiltinArguments<'a>,
) -> EvaluationResult<&'a [Value]> {
    let (items, kinds) = call_items(span, name, args, ItemDomain::Boolean)?;
    if kinds.fits(Kinds::nullable(ValueKind::Boolean)) {
        Ok(items)
    } else {
        Err(refused_items(span, name, args, kinds, ItemDomain::Boolean))
    }
}

enum CollectionContract {
    Forms(&'static [Form]),
    Append,
    Bulk(crate::syntax::BulkListBuiltin),
}

fn collection_contract(operation: C) -> CollectionContract {
    match (collection_forms(operation), operation) {
        (Some(forms), _) => CollectionContract::Forms(forms),
        (None, C::BulkList(operation)) => CollectionContract::Bulk(operation),
        (None, _) => CollectionContract::Append,
    }
}

fn check_collection_arguments(
    span: Span,
    operation: C,
    name: &str,
    args: BuiltinArguments<'_>,
) -> EvaluationResult<()> {
    let matched = match collection_contract(operation) {
        // A named call is judged by the form it selected. A positional
        // call may match any form.
        CollectionContract::Forms(forms) => match args.form {
            Some(form) => match_candidates(args.values, forms[form].signatures.iter().copied()),
            None => match_candidates(
                args.values,
                forms.iter().flat_map(|form| form.signatures).copied(),
            ),
        },
        CollectionContract::Append => match args.values {
            [] => ArgumentMatch::Arity,
            [Value::List(_) | Value::Null, ..] => ArgumentMatch::Accepted,
            _ => ArgumentMatch::Wrapped,
        },
        CollectionContract::Bulk(operation) => {
            use crate::syntax::BulkListBuiltin;
            if matches!(operation, BulkListBuiltin::Distinct) && args.values.len() != 1 {
                ArgumentMatch::Arity
            } else if !args.kinds.fits(Kinds::nullable(ValueKind::List)) {
                ArgumentMatch::Wrapped
            } else if args.kinds.contains(ValueKind::Null) {
                return Err(builtin_collection::failure(
                    span,
                    name,
                    "a list value is required",
                ));
            } else {
                ArgumentMatch::Accepted
            }
        }
    };
    check_match(span, name, matched)
}

pub(super) enum NumericArity {
    One,
    Two,
    OneOrTwo,
}

pub(super) fn check_numeric_arguments(
    span: Span,
    name: &str,
    arity: NumericArity,
    values: &[Value],
) -> EvaluationResult<()> {
    use Formal::Number;
    let signatures: &[&[Formal]] = match arity {
        NumericArity::One => &[&[Number]],
        NumericArity::Two => &[&[Number, Number]],
        NumericArity::OneOrTwo => &[&[Number], &[Number, Number]],
    };
    check_match(
        span,
        name,
        match_candidates(values, signatures.iter().copied()),
    )
}

/// The refusal for a value where the list of that one value would be the argument.
pub(super) fn list_required(span: Span, name: &str) -> EvaluationFailure {
    EvaluationFailure::SubsetStop(
        Diagnostic::new(span, "SUBSET_UNSUPPORTED", "list argument must be a list")
            .at_operation(name),
    )
}

/// The refusal for a list of one item where that item would be the argument.
pub(super) fn unwrap_refused(span: Span, name: &str) -> EvaluationFailure {
    EvaluationFailure::SubsetStop(
        Diagnostic::new(
            span,
            "SUBSET_UNSUPPORTED",
            "this subset does not unwrap a list argument for this call",
        )
        .at_operation(name),
    )
}

fn check_match(span: Span, name: &str, matched: ArgumentMatch) -> EvaluationResult<()> {
    match matched {
        ArgumentMatch::Accepted => Ok(()),
        ArgumentMatch::Unwrapped => Err(unwrap_refused(span, name)),
        ArgumentMatch::Wrapped => Err(list_required(span, name)),
        ArgumentMatch::Arity => Err(arity_error(span, name)),
        ArgumentMatch::Type => Err(kinds_mismatch(span, name)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CALL: Span = Span {
        start: 0,
        end: 6,
        line: 1,
        column: 1,
    };

    #[test]
    fn unary_calls_return_their_operand_results() {
        for (source, expected) in [
            ("abs(-1)", &b"1"[..]),
            ("number(\"1\")", &b"1"[..]),
            ("count([])", &b"0"[..]),
        ] {
            let value = crate::compile(source).unwrap().evaluate_value().unwrap();
            assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{source}");
        }
    }

    #[test]
    fn append_and_boolean_calls_preserve_input_contracts() {
        for (source, expected) in [
            ("append([1])", &b"[1]"[..]),
            ("append([1],[2],null)", &b"[1,[2],null]"[..]),
            ("all([])", &b"true"[..]),
            ("any([])", &b"false"[..]),
        ] {
            let value = crate::compile(source).unwrap().evaluate_value().unwrap();
            assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{source}");
        }
        for (source, expected) in [
            ("append()", "INVALID_ARITY"),
            ("append(null,1)", "INVALID_ARGUMENT"),
            ("append(1,2)", "SUBSET_UNSUPPORTED"),
            ("all()", "INVALID_ARITY"),
            ("all(null)", "INVALID_ARGUMENT"),
            ("any()", "INVALID_ARITY"),
            ("any(null)", "INVALID_ARGUMENT"),
        ] {
            let crate::ValueEvaluationError::Diagnostic(diagnostic) = crate::compile(source)
                .unwrap()
                .evaluate_value()
                .unwrap_err()
            else {
                panic!("expected a semantic error")
            };
            assert_eq!(diagnostic.code, expected, "{source}");
        }
    }

    #[test]
    fn context_put_distinguishes_key_and_key_list_overloads() {
        // A string key and a list of string keys are distinct forms.
        for (source, expected) in [
            (r#"context put({}, "a", 7)"#, &br#"{"a":7}"#[..]),
            (
                r#"context put({a:{}}, ["a","b"], 7)"#,
                &br#"{"a":{"b":7}}"#[..],
            ),
        ] {
            let value = crate::compile(source).unwrap().evaluate_value().unwrap();
            assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{source}");
        }
        // A number has the scalar shape but is not a valid key in either form.
        let source = "context put({}, 7, true)";
        let crate::ValueEvaluationError::Diagnostic(diagnostic) = crate::compile(source)
            .unwrap()
            .evaluate_value()
            .unwrap_err()
        else {
            panic!("expected a semantic error")
        };
        assert_eq!(diagnostic.code, "TYPE_MISMATCH", "{source}");
        assert_eq!(diagnostic.operation.as_ref(), "context put", "{source}");
    }

    // null is allowed in a Boolean list, but a number cannot
    // satisfy that list signature.
    #[test]
    fn all_signature_checks_validate_the_tail_and_preserve_type_diagnostics() {
        let mut values = vec![Value::Boolean(true); 99_999];
        values[99_998] = Value::Null;
        let accepted = Value::new_list(values.clone()).unwrap();
        assert!(bind_boolean(CALL, "all", crate::eval::tests::builtin_args(&[accepted])).is_ok());
        values[99_998] = Value::from(1_i64);
        let rejected = Value::new_list(values).unwrap();
        let Err(EvaluationFailure::SemanticStop(d)) =
            bind_boolean(CALL, "all", crate::eval::tests::builtin_args(&[rejected]))
        else {
            panic!("expected a type diagnostic for the last value");
        };
        assert_eq!(d.code, "TYPE_MISMATCH");
        assert_eq!(d.operation.as_ref(), "all");
        assert_eq!(d.span, CALL);
    }
}
