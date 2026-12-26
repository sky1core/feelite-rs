// SPDX-License-Identifier: Apache-2.0
use super::ast::{Conversion, ScalarConversion};

fn ascii_name_char(b: u8, initial: bool) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || (!initial && b.is_ascii_digit())
}

pub(super) fn excluded_non_ascii(ch: char) -> bool {
    let n = u32::from(ch);
    matches!(n, 0x80..=0xa0)
        || matches!(n, 0xad | 0x34f | 0x61c | 0x6dd | 0x70f | 0x8e2)
        || matches!(n, 0x600..=0x605)
        || matches!(n, 0x890..=0x891)
        || matches!(n, 0x115f..=0x1160)
        || n == 0x1680
        || matches!(n, 0x17b4..=0x17b5)
        || matches!(n, 0x180b..=0x180f)
        || matches!(n, 0x2000..=0x200f)
        || matches!(n, 0x2028..=0x202f)
        || matches!(n, 0x205f..=0x206f)
        || matches!(n, 0x3000 | 0x3164 | 0xfeff | 0xffa0 | 0x110bd | 0x110cd)
        || matches!(n, 0xfe00..=0xfe0f)
        || matches!(n, 0xfff0..=0xfffb)
        || matches!(n, 0x13430..=0x1343f)
        || matches!(n, 0x1bca0..=0x1bca3)
        || matches!(n, 0x1d173..=0x1d17a)
        || matches!(n, 0xe0000..=0xe0fff)
}

fn non_ascii_name_char(c: char, initial: bool) -> bool {
    let xid = if initial {
        unicode_ident::is_xid_start(c)
    } else {
        unicode_ident::is_xid_continue(c)
    };
    xid && !matches!(
        u32::from(c),
        0xaa | 0xb5 | 0xba | 0x2054 | 0x13441 | 0x13442 | 0x16fe4
    ) && !excluded_non_ascii(c)
}

pub(crate) fn name_char(c: char, initial: bool) -> bool {
    if c.is_ascii() {
        ascii_name_char(c as u8, initial)
    } else {
        non_ascii_name_char(c, initial)
    }
}

pub(super) fn nfc(s: &str) -> bool {
    s.is_ascii() || unicode_normalization::is_nfc(s)
}

pub(super) fn name_prefix_len(s: &str, initial: bool) -> usize {
    let mut n = 0;
    while let Some(&b) = s.as_bytes().get(n) {
        let first = initial && n == 0;
        if b.is_ascii() {
            if !ascii_name_char(b, first) {
                break;
            }
            n += 1;
        } else {
            let Some(c) = s[n..].chars().next() else {
                break;
            };
            if !non_ascii_name_char(c, first) {
                break;
            }
            n += c.len_utf8();
        }
    }
    n
}

pub(crate) fn identifier(s: &str) -> bool {
    !s.is_empty() && name_prefix_len(s, true) == s.len() && nfc(s)
}

pub(crate) fn valid_raw_identifier(s: &str) -> bool {
    identifier(s) && !keyword(s)
}

pub(crate) fn valid_declaration_name(s: &str) -> bool {
    identifier(s) && !reserved_definition(s)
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

            fn text(self) -> &'static str {
                match self {
                    $(Self::$kind($variant) => $name,)+
                }
            }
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

            fn text(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)+
                }
            }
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

impl CollectionBuiltin {
    fn text(self) -> &'static str {
        match self {
            Self::List(builtin) => builtin.text(),
            Self::BulkList(builtin) => builtin.text(),
            Self::String(builtin) => builtin.text(),
            Self::Context(builtin) => builtin.text(),
            Self::Regex(builtin) => builtin.text(),
            Self::Relation(builtin) => builtin.text(),
            Self::CollectionRelation(builtin) => builtin.text(),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Builtin {
    BooleanList(BooleanListBuiltin),
    Regular(RegularBuiltin),
}

impl Builtin {
    pub(crate) fn text(self) -> &'static str {
        match self {
            Self::BooleanList(builtin) => builtin.text(),
            Self::Regular(builtin) => builtin.text(),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum RegularBuiltin {
    Scalar(ScalarBuiltin),
    Transcendental(TranscendentalBuiltin),
    Aggregate(Aggregate),
    Collection(CollectionBuiltin),
}

impl RegularBuiltin {
    fn text(self) -> &'static str {
        match self {
            Self::Scalar(builtin) => builtin.text(),
            Self::Transcendental(builtin) => builtin.text(),
            Self::Aggregate(builtin) => builtin.text(),
            Self::Collection(builtin) => builtin.text(),
        }
    }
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
    keyword(name) || reference_name(name).is_some()
}

#[test]
fn identifier_classification_counts_for_unicode_17() {
    assert_eq!(unicode_ident::UNICODE_VERSION, (17, 0, 0));
    assert_eq!(unicode_normalization::UNICODE_VERSION, (17, 0, 0));
    let mut starts = 0;
    let mut continuations = 0;
    for c in (0..=0x10ffff).filter_map(char::from_u32) {
        let mut bytes = [0; 4];
        let s = c.encode_utf8(&mut bytes);
        let start = name_prefix_len(s, true) == s.len();
        let continuation = name_prefix_len(s, false) == s.len();
        assert!(!start || continuation, "U+{:04X}", c as u32);
        starts += usize::from(start);
        continuations += usize::from(continuation);
    }
    assert_eq!((starts, continuations), (145_885, 148_945));
}
