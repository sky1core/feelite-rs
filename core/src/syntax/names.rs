// SPDX-License-Identifier: Apache-2.0
use super::{
    ast::{Conversion, Op, ScalarConversion},
    token::{Lexer, TokenKind, name_starter},
};

pub(crate) fn ascii_identifier(s: &str) -> bool {
    s.as_bytes().split_first().is_some_and(|(&first, tail)| {
        (first.is_ascii_alphabetic() || first == b'_')
            && tail.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_')
    })
}

pub(crate) fn valid_raw_identifier(s: &str) -> bool {
    ascii_identifier(s) && !keyword(s)
}

pub(crate) fn valid_declaration_name(s: &str) -> bool {
    valid_raw_identifier(s) && !reserved_definition(s)
}

pub(crate) fn binding_word(source: &str) -> Option<&str> {
    if valid_raw_identifier(source) {
        return Some(source);
    }
    let mut lexer = Lexer {
        source,
        offset: 0,
        line: 1,
        column: 1,
    };
    match lexer.next_binding().ok()?.kind {
        TokenKind::Word(word)
            if valid_raw_identifier(word)
                && matches!(lexer.next_binding().ok()?.kind, TokenKind::Eof) =>
        {
            Some(word)
        }
        _ => None,
    }
}

pub(crate) fn binding_name_key(source: &str) -> Option<std::borrow::Cow<'_, str>> {
    use std::borrow::Cow;
    let mut lexer = Lexer {
        source,
        offset: 0,
        line: 1,
        column: 1,
    };
    let first = lexer.next_binding().ok()?;
    let TokenKind::Word(raw) = first.kind else {
        return None;
    };
    if keyword(raw) || !raw.chars().next().is_some_and(name_starter) {
        return None;
    }

    // None of the accepted name tokens can contain NUL. A leading NUL
    // therefore also distinguishes a token sequence from a single name.
    // Encode tokens on the same lexer pass, without formatting/allocating
    // numeric length prefixes or re-lexing the first token.
    let mut parts = None::<String>;
    loop {
        let token = lexer.next_binding().ok()?;
        let next = match token.kind {
            TokenKind::Eof => break,
            TokenKind::Word(raw) | TokenKind::DigitLeadingName(raw) => raw,
            TokenKind::Dot
            | TokenKind::Operator(Op::Plus | Op::Minus | Op::Divide | Op::Multiply) => {
                &source[token.span.start..token.span.end]
            }
            _ => return None,
        };
        let key = parts.get_or_insert_with(|| {
            let mut key = String::new();
            key.push('\0');
            key.push_str(raw);
            key
        });
        key.push('\0');
        key.push_str(next);
    }
    Some(match parts {
        Some(parts) => Cow::Owned(parts),
        None => Cow::Borrowed(raw),
    })
}

pub(super) fn keyword(s: &str) -> bool {
    matches!(
        s,
        "and"
            | "or"
            | "if"
            | "then"
            | "else"
            | "for"
            | "in"
            | "return"
            | "some"
            | "every"
            | "satisfies"
            | "instance"
            | "of"
            | "function"
            | "external"
            | "between"
            | "true"
            | "false"
            | "null"
    )
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Extremum {
    Minimum,
    Maximum,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NumericAggregate {
    Sum,
    Mean,
    Product,
    Median,
    Stddev,
    Mode,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Aggregate {
    Extremum(Extremum),
    Numeric(NumericAggregate),
}

macro_rules! aggregate_names {
    ($($name:literal => $kind:ident($variant:path)),+ $(,)?) => {
        impl Aggregate {
            const NAMES: &'static [(&'static str, ReferenceName)] = &[
                $(($name, ReferenceName::Builtin(Builtin::Regular(RegularBuiltin::Aggregate(Self::$kind($variant))))),)+
            ];
        }
    };
}

aggregate_names! {
    "min" => Extremum(Extremum::Minimum),
    "max" => Extremum(Extremum::Maximum),
    "sum" => Numeric(NumericAggregate::Sum),
    "mean" => Numeric(NumericAggregate::Mean),
    "product" => Numeric(NumericAggregate::Product),
    "median" => Numeric(NumericAggregate::Median),
    "stddev" => Numeric(NumericAggregate::Stddev),
    "mode" => Numeric(NumericAggregate::Mode),
}

macro_rules! registry_builtin {
    ($variant:path, Scalar) => {
        Builtin::Regular(RegularBuiltin::Scalar($variant))
    };
    ($variant:path, Transcendental) => {
        Builtin::Regular(RegularBuiltin::Transcendental($variant))
    };
    ($variant:path, BooleanList) => {
        Builtin::BooleanList($variant)
    };
    ($variant:path, $lane:ident) => {
        Builtin::Regular(RegularBuiltin::Collection(CollectionBuiltin::$lane(
            $variant,
        )))
    };
}

macro_rules! named_builtin {
    ($type:ident, $lane:ident { $($variant:ident => $name:literal),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub(crate) enum $type {
            $($variant,)+
        }

        impl $type {
            const NAMES: &'static [(&'static str, ReferenceName)] = &[
                $(($name, ReferenceName::Builtin(registry_builtin!(Self::$variant, $lane))),)+
            ];
        }
    };
}

named_builtin!(ScalarBuiltin, Scalar {
    Decimal => "decimal",
    Floor => "floor",
    Ceiling => "ceiling",
    RoundUp => "round up",
    RoundDown => "round down",
    RoundHalfUp => "round half up",
    RoundHalfDown => "round half down",
    Abs => "abs",
    Odd => "odd",
    Even => "even",
    Modulo => "modulo",
    Div => "div",
    Divround => "divround",
});

named_builtin!(TranscendentalBuiltin, Transcendental {
    Sqrt => "sqrt",
    Log => "log",
    Exp => "exp",
});

named_builtin!(ListBuiltin, List {
    Count => "count",
    Sublist => "sublist",
    Append => "append",
    InsertBefore => "insert before",
    Remove => "remove",
    Replace => "list replace",
    Reverse => "reverse",
    Flatten => "flatten",
});

named_builtin!(BooleanListBuiltin, BooleanList {
    All => "all",
    Any => "any",
});

named_builtin!(ContextBuiltin, Context {
    GetValue => "get value",
    GetEntries => "get entries",
    FromEntries => "context",
    Put => "context put",
    Merge => "context merge",
});

named_builtin!(StringBuiltin, String {
    Substring => "substring",
    Length => "string length",
    UpperCase => "upper case",
    LowerCase => "lower case",
    Join => "string join",
    Before => "substring before",
    After => "substring after",
    Contains => "contains",
    StartsWith => "starts with",
    EndsWith => "ends with",
});

named_builtin!(RegexBuiltin, Regex {
    Matches => "matches",
    Replace => "replace",
    Split => "split",
});

named_builtin!(RelationBuiltin, Relation {
    Before => "before",
    After => "after",
    Coincides => "coincides",
});

named_builtin!(CollectionRelation, CollectionRelation {
    Contains => "list contains",
    IndexOf => "index of",
    Is => "is",
});

named_builtin!(BulkListBuiltin, BulkList {
    Concatenate => "concatenate",
    Distinct => "distinct values",
    Union => "union",
});

#[derive(Clone, Copy)]
pub(crate) enum CollectionBuiltin {
    List(ListBuiltin),
    BulkList(BulkListBuiltin),
    String(StringBuiltin),
    Context(ContextBuiltin),
    Regex(RegexBuiltin),
    Relation(RelationBuiltin),
    CollectionRelation(CollectionRelation),
}

#[derive(Clone, Copy)]
pub(crate) enum Builtin {
    BooleanList(BooleanListBuiltin),
    Regular(RegularBuiltin),
}

#[derive(Clone, Copy)]
pub(crate) enum RegularBuiltin {
    Scalar(ScalarBuiltin),
    Transcendental(TranscendentalBuiltin),
    Aggregate(Aggregate),
    Collection(CollectionBuiltin),
}

#[derive(Clone, Copy)]
pub(super) enum BareReferenceRestriction {
    Temporal,
    RangeBuiltin,
    RangeConstructor,
    Sort,
    HiddenSpecial,
    RequiresDefinition,
    RequiresCall,
}

impl BareReferenceRestriction {
    pub(super) fn diagnostic(self, span: crate::Span) -> crate::Diagnostic {
        let message = match self {
            Self::Temporal => {
                "temporal constructor and clock references are outside the FEEL subset"
            }
            Self::RangeBuiltin => "range-only builtin is outside the FEEL subset",
            Self::RangeConstructor => "range constructor references are outside the FEEL subset",
            Self::Sort => "sort is outside the FEEL subset",
            Self::HiddenSpecial => "this subset does not expose implicit special references",
            Self::RequiresDefinition => "bare names require a visible definition",
            Self::RequiresCall => "a function name can be used only as a call target",
        };
        crate::Diagnostic::new(span, "SUBSET_UNSUPPORTED", message)
    }
}

#[derive(Clone, Copy)]
pub(super) enum ReferenceName {
    Builtin(Builtin),
    Conversion(Conversion),
    Excluded(BareReferenceRestriction),
    ExcludedMultiword(Option<BareReferenceRestriction>),
}

const SPECIAL_NAMES: &[(&str, ReferenceName)] = {
    use BareReferenceRestriction::*;
    use ReferenceName::{Excluded, ExcludedMultiword};
    &[
        (
            "number",
            ReferenceName::Conversion(Conversion::Scalar(ScalarConversion::Number)),
        ),
        ("string", ReferenceName::Conversion(Conversion::String)),
        (
            "not",
            ReferenceName::Conversion(Conversion::Scalar(ScalarConversion::Not)),
        ),
        ("item", Excluded(RequiresDefinition)),
        ("partial", Excluded(HiddenSpecial)),
        ("?", Excluded(HiddenSpecial)),
        ("date", Excluded(Temporal)),
        ("duration", Excluded(Temporal)),
        ("now", Excluded(Temporal)),
        ("time", Excluded(Temporal)),
        ("today", Excluded(Temporal)),
        ("during", Excluded(RangeBuiltin)),
        ("finishes", Excluded(RangeBuiltin)),
        ("includes", Excluded(RangeBuiltin)),
        ("meets", Excluded(RangeBuiltin)),
        ("overlaps", Excluded(RangeBuiltin)),
        ("starts", Excluded(RangeBuiltin)),
        ("range", Excluded(RangeConstructor)),
        ("sort", Excluded(Sort)),
        ("date and time", ExcludedMultiword(Some(Temporal))),
        ("day of week", ExcludedMultiword(None)),
        ("day of year", ExcludedMultiword(None)),
        ("finished by", ExcludedMultiword(Some(RangeBuiltin))),
        ("met by", ExcludedMultiword(Some(RangeBuiltin))),
        ("month of year", ExcludedMultiword(None)),
        ("overlaps after", ExcludedMultiword(Some(RangeBuiltin))),
        ("overlaps before", ExcludedMultiword(Some(RangeBuiltin))),
        ("started by", ExcludedMultiword(Some(RangeBuiltin))),
        ("week of year", ExcludedMultiword(None)),
        ("years and months duration", ExcludedMultiword(None)),
    ]
};

pub(super) fn reference_names() -> impl Iterator<Item = (&'static str, ReferenceName)> {
    [
        SPECIAL_NAMES,
        Aggregate::NAMES,
        ScalarBuiltin::NAMES,
        TranscendentalBuiltin::NAMES,
        ListBuiltin::NAMES,
        BooleanListBuiltin::NAMES,
        ContextBuiltin::NAMES,
        StringBuiltin::NAMES,
        RegexBuiltin::NAMES,
        RelationBuiltin::NAMES,
        CollectionRelation::NAMES,
        BulkListBuiltin::NAMES,
    ]
    .into_iter()
    .flatten()
    .copied()
}

pub(super) fn reference_name(name: &str) -> Option<ReferenceName> {
    reference_names()
        .find(|&(spelling, _)| spelling == name)
        .map(|(_, entry)| entry)
}

pub(crate) fn reserved_definition(name: &str) -> bool {
    !name.contains([' ', '?']) && reference_name(name).is_some()
}
