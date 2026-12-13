// SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::syntax::{
    CollectionBuiltin as C, CollectionRelation as CR, ContextBuiltin as CT, ListBuiltin as L,
    RegexBuiltin as R, RegularBuiltin, RelationBuiltin as Rel, StringBuiltin as Str,
};

#[derive(Clone, Copy)]
enum Formal {
    Number,
    String,
    Context,
    Any,
    List(Element),
}

#[derive(Clone, Copy)]
enum Element {
    String,
    Boolean,
    Context,
    Any,
}

impl Element {
    fn kind(self) -> Option<crate::ValueKind> {
        use crate::ValueKind;
        match self {
            Self::String => Some(ValueKind::String),
            Self::Boolean => Some(ValueKind::Boolean),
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
            Value::List(list) => element.kind().is_none_or(|kind| {
                list.layout()
                    .child_kinds
                    .fits(crate::value::Kinds::nullable(kind))
            }),
            _ => false,
        },
    }
}

enum ArgumentMatch {
    Arity,
    Shape,
    Type,
    Unwrapped,
    Accepted,
}

fn match_candidates(values: &[Value], candidates: &[&[Formal]]) -> ArgumentMatch {
    // Signature tables and fixed prefixes are bounded. All variable-length
    // kind judgments use the already collected argument or value summary.
    let mut matching_arity = false;
    let mut matching_shape = false;
    let mut unwrapped = false;
    'signature: for signature in candidates {
        if signature.len() != values.len() {
            continue;
        }
        matching_arity = true;
        if !signature.iter().zip(values).all(|(formal, arg)| {
            !matches!(formal, Formal::List(_)) || matches!(arg, Value::Null | Value::List(_))
        }) {
            continue;
        }
        matching_shape = true;
        let mut converted = false;
        for (formal, value) in signature.iter().copied().zip(values) {
            if conforms(value, formal) {
                continue;
            }
            if let Some([item]) = value.as_list()
                && conforms(item, formal)
            {
                converted = true;
            } else {
                continue 'signature;
            }
        }
        if !converted {
            // A direct signature takes priority over any singleton fallback.
            return ArgumentMatch::Accepted;
        }
        unwrapped = true;
    }
    if unwrapped {
        ArgumentMatch::Unwrapped
    } else if matching_shape {
        ArgumentMatch::Type
    } else if matching_arity {
        ArgumentMatch::Shape
    } else {
        ArgumentMatch::Arity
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
        use crate::syntax::ScalarBuiltin as S;
        let (first, length) = match (builtin, args) {
            (
                RegularBuiltin::Scalar(
                    S::Decimal
                    | S::Floor
                    | S::Ceiling
                    | S::RoundUp
                    | S::RoundDown
                    | S::RoundHalfUp
                    | S::RoundHalfDown,
                )
                | RegularBuiltin::Collection(C::List(L::Remove)),
                [_, first],
            ) => (Some(first), None),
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
                .filter(|v| !matches!(v, Value::Null))
                .map(|value| numeric::integer_argument(span, operation, value))
                .transpose()?,
        })
    }
}

pub(super) fn validate_call(
    span: Span,
    builtin: RegularBuiltin,
    operation: &Arc<str>,
    args: BuiltinArguments<'_>,
) -> EvaluationResult<()> {
    if let RegularBuiltin::Collection(collection) = builtin {
        check_collection_arguments(span, collection, operation, args)?;
    }
    Ok(())
}

pub(super) fn bind_boolean<'a>(
    span: Span,
    name: &str,
    args: BuiltinArguments<'a>,
) -> EvaluationResult<&'a [Value]> {
    let formal = Formal::List(Element::Boolean);
    let fits = crate::value::Kinds::nullable(crate::ValueKind::Boolean);
    match args.values {
        [] => Err(builtin_collection::failure(
            span,
            name,
            "a boolean input list or argument is required",
        )),
        [Value::Null] => Err(builtin_collection::failure(
            span,
            name,
            "a list value is required",
        )),
        [Value::List(rows)] if rows.layout().child_kinds.fits(fits) => Ok(rows.as_slice()),
        [Value::List(rows)] if matches!(rows.as_slice(), [item] if conforms(item, formal)) => {
            Err(EvaluationFailure::SubsetStop(
                Diagnostic::new(
                    span,
                    "SUBSET_UNSUPPORTED",
                    "this subset does not unwrap a list argument for this call",
                )
                .at_operation(name),
            ))
        }
        _ if args.kinds.fits(fits) => Ok(args.values),
        _ => Err(type_error(
            span,
            name,
            "argument types do not match this function",
        )),
    }
}

enum CollectionContract {
    Signatures(&'static [&'static [Formal]]),
    Append,
    Bulk(crate::syntax::BulkListBuiltin),
}

fn collection_contract(operation: C) -> CollectionContract {
    use Formal::{Any, Context, List, Number, String};
    const ITEMS: Formal = List(Element::Any);
    CollectionContract::Signatures(match operation {
        C::BulkList(operation) => return CollectionContract::Bulk(operation),
        C::CollectionRelation(CR::Contains) => &[&[ITEMS, Any]],
        C::CollectionRelation(CR::IndexOf) => &[&[ITEMS, Any]],
        C::List(L::Count) => &[&[ITEMS]],
        C::List(L::Reverse) => &[&[ITEMS]],
        C::List(L::Flatten) => &[&[ITEMS]],
        C::List(L::Sublist) => &[&[ITEMS, Number], &[ITEMS, Number, Number]],
        C::List(L::Append) => return CollectionContract::Append,
        C::List(L::InsertBefore) => &[&[ITEMS, Number, Any]],
        C::List(L::Replace) => &[&[ITEMS, Number, Any]],
        C::List(L::Remove) => &[&[ITEMS, Number]],
        C::Context(CT::GetValue) => &[&[Context, String]],
        C::Context(CT::GetEntries) => &[&[Context]],
        C::Context(CT::FromEntries) => &[&[List(Element::Context)]],
        C::Context(CT::Merge) => &[&[List(Element::Context)]],
        C::Context(CT::Put) => &[
            &[Context, String, Any],
            &[Context, List(Element::String), Any],
        ],
        C::String(Str::Substring) => &[&[String, Number], &[String, Number, Number]],
        C::String(Str::Length) | C::String(Str::UpperCase) | C::String(Str::LowerCase) => {
            &[&[String]]
        }
        C::String(Str::Join) => &[&[List(Element::String)], &[List(Element::String), String]],
        C::String(Str::Before)
        | C::String(Str::After)
        | C::String(Str::Contains)
        | C::String(Str::StartsWith)
        | C::String(Str::EndsWith) => &[&[String, String]],
        C::Regex(R::Matches) => &[&[String, String], &[String, String, String]],
        C::Regex(R::Replace) => &[&[String, String, String], &[String, String, String, String]],
        C::Regex(R::Split) => &[&[String, String]],
        C::CollectionRelation(CR::Is) => &[&[Any, Any]],
        C::Relation(Rel::Before) | C::Relation(Rel::After) | C::Relation(Rel::Coincides) => {
            &[&[Number, Number], &[String, String]]
        }
    })
}

fn check_collection_arguments(
    span: Span,
    operation: C,
    name: &Arc<str>,
    args: BuiltinArguments<'_>,
) -> EvaluationResult<()> {
    let matched = match collection_contract(operation) {
        CollectionContract::Signatures(signatures) => match_candidates(args.values, signatures),
        CollectionContract::Append => match args.values {
            [] => ArgumentMatch::Arity,
            [Value::List(_) | Value::Null, ..] => ArgumentMatch::Accepted,
            _ => ArgumentMatch::Shape,
        },
        CollectionContract::Bulk(operation) => {
            use crate::{ValueKind, syntax::BulkListBuiltin, value::Kinds};
            if matches!(operation, BulkListBuiltin::Distinct) && args.values.len() != 1 {
                ArgumentMatch::Arity
            } else if !args.kinds.fits(Kinds::nullable(ValueKind::List)) {
                ArgumentMatch::Shape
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
    check_match(span, name, match_candidates(values, signatures))
}

fn check_match(span: Span, name: &str, matched: ArgumentMatch) -> EvaluationResult<()> {
    let subset = |message| {
        EvaluationFailure::SubsetStop(
            Diagnostic::new(span, "SUBSET_UNSUPPORTED", message).at_operation(name),
        )
    };
    match matched {
        ArgumentMatch::Accepted => Ok(()),
        ArgumentMatch::Unwrapped => Err(subset(
            "this subset does not unwrap a list argument for this call",
        )),
        ArgumentMatch::Shape => Err(subset("list argument must be a list")),
        ArgumentMatch::Arity => Err(semantic_stop(
            Diagnostic::new(
                span,
                "INVALID_ARITY",
                "the call has an unsupported number of arguments",
            )
            .at_operation(name),
        )),
        ArgumentMatch::Type => Err(type_error(
            span,
            name,
            "argument types do not match this function",
        )),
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
            assert_eq!(value.to_json().unwrap(), expected, "{source}");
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
            assert_eq!(value.to_json().unwrap(), expected, "{source}");
        }
        for (source, expected) in [
            ("append()", "INVALID_ARITY"),
            ("append(null,1)", "INVALID_ARGUMENT"),
            ("append(1,2)", "SUBSET_UNSUPPORTED"),
            ("all()", "INVALID_ARGUMENT"),
            ("all(null)", "INVALID_ARGUMENT"),
            ("any()", "INVALID_ARGUMENT"),
            ("any(null)", "INVALID_ARGUMENT"),
        ] {
            let diagnostic = crate::compile(source)
                .unwrap()
                .evaluate_value()
                .unwrap_err();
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
            assert_eq!(value.to_json().unwrap(), expected, "{source}");
        }
        // A number has the scalar shape but is not a valid key in either form.
        let source = "context put({}, 7, true)";
        let diagnostic = crate::compile(source)
            .unwrap()
            .evaluate_value()
            .unwrap_err();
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
