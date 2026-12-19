// SPDX-License-Identifier: Apache-2.0
use super::{
    ast::{Conversion, ScalarConversion},
    names::{
        Builtin, BulkListBuiltin, CollectionBuiltin as C, CollectionRelation as CR,
        ContextBuiltin as CT, ListBuiltin as L, RegexBuiltin as R, RegularBuiltin,
        RelationBuiltin as Rel, ScalarBuiltin as S, StringBuiltin as Str,
    },
};

#[derive(Clone, Copy)]
pub(crate) enum Formal {
    Number,
    String,
    Context,
    Any,
    List(Element),
}

#[derive(Clone, Copy)]
pub(crate) enum Element {
    String,
    Boolean,
    Context,
    Any,
}

/// One form of a builtin: its parameter names and the argument signatures
/// that the binder accepts for those parameters.
pub(crate) struct Form {
    pub(crate) names: &'static [&'static str],
    pub(crate) signatures: &'static [&'static [Formal]],
}

/// The forms of a collection builtin whose arguments are checked against
/// signatures. `append` and the bulk list builtins have their own checks.
pub(crate) fn collection_forms(operation: C) -> Option<&'static [Form]> {
    use Formal::{Any, Context, List, Number, String};
    const ITEMS: Formal = List(Element::Any);
    const STRINGS: Formal = List(Element::String);
    const CONTEXTS: Formal = List(Element::Context);
    const TEXT: &[Form] = &[Form {
        names: &["string"],
        signatures: &[&[String]],
    }];
    const TEXT_MATCH: &[Form] = &[Form {
        names: &["string", "match"],
        signatures: &[&[String, String]],
    }];
    const LIST: &[Form] = &[Form {
        names: &["list"],
        signatures: &[&[ITEMS]],
    }];
    const LIST_POSITION_ITEM: &[Form] = &[Form {
        names: &["list", "position", "newItem"],
        signatures: &[&[ITEMS, Number, Any]],
    }];
    const POINTS: &[Form] = &[Form {
        names: &["point1", "point2"],
        signatures: &[&[Number, Number], &[String, String]],
    }];
    Some(match operation {
        C::BulkList(_) | C::List(L::Append) => return None,
        C::CollectionRelation(CR::Contains) => &[Form {
            names: &["list", "element"],
            signatures: &[&[ITEMS, Any]],
        }],
        C::CollectionRelation(CR::IndexOf) => &[Form {
            names: &["list", "match"],
            signatures: &[&[ITEMS, Any]],
        }],
        C::CollectionRelation(CR::Is) => &[Form {
            names: &["value1", "value2"],
            signatures: &[&[Any, Any]],
        }],
        C::List(L::Count | L::Reverse | L::Flatten) => LIST,
        C::List(L::Sublist) => &[
            Form {
                names: &["list", "start position"],
                signatures: &[&[ITEMS, Number]],
            },
            Form {
                names: &["list", "start position", "length"],
                signatures: &[&[ITEMS, Number, Number]],
            },
        ],
        C::List(L::InsertBefore | L::Replace) => LIST_POSITION_ITEM,
        C::List(L::Remove) => &[Form {
            names: &["list", "position"],
            signatures: &[&[ITEMS, Number]],
        }],
        C::Context(CT::GetValue) => &[Form {
            names: &["m", "key"],
            signatures: &[&[Context, String]],
        }],
        C::Context(CT::GetEntries) => &[Form {
            names: &["m"],
            signatures: &[&[Context]],
        }],
        C::Context(CT::FromEntries) => &[Form {
            names: &["entries"],
            signatures: &[&[CONTEXTS]],
        }],
        C::Context(CT::Merge) => &[Form {
            names: &["contexts"],
            signatures: &[&[CONTEXTS]],
        }],
        C::Context(CT::Put) => &[
            Form {
                names: &["context", "key", "value"],
                signatures: &[&[Context, String, Any]],
            },
            Form {
                names: &["context", "keys", "value"],
                signatures: &[&[Context, STRINGS, Any]],
            },
        ],
        C::String(Str::Substring) => &[
            Form {
                names: &["string", "start position"],
                signatures: &[&[String, Number]],
            },
            Form {
                names: &["string", "start position", "length"],
                signatures: &[&[String, Number, Number]],
            },
        ],
        C::String(Str::Length | Str::UpperCase | Str::LowerCase) => TEXT,
        C::String(Str::Join) => &[
            Form {
                names: &["list"],
                signatures: &[&[STRINGS]],
            },
            Form {
                names: &["list", "delimiter"],
                signatures: &[&[STRINGS, String]],
            },
        ],
        C::String(Str::Before | Str::After | Str::Contains | Str::StartsWith | Str::EndsWith) => {
            TEXT_MATCH
        }
        C::Regex(R::Matches) => &[
            Form {
                names: &["input", "pattern"],
                signatures: &[&[String, String]],
            },
            Form {
                names: &["input", "pattern", "flags"],
                signatures: &[&[String, String, String]],
            },
        ],
        C::Regex(R::Replace) => &[
            Form {
                names: &["input", "pattern", "replacement"],
                signatures: &[&[String, String, String]],
            },
            Form {
                names: &["input", "pattern", "replacement", "flags"],
                signatures: &[&[String, String, String, String]],
            },
        ],
        C::Regex(R::Split) => &[Form {
            names: &["string", "delimiter"],
            signatures: &[&[String, String]],
        }],
        C::Relation(Rel::Before | Rel::After | Rel::Coincides) => POINTS,
    })
}

/// The forms a named call can select. Variadic forms have no parameter
/// names, and neither do `div` and `divround`.
#[derive(Clone, Copy)]
pub(super) enum NamedForms {
    Checked(&'static [Form]),
    Names(&'static [&'static [&'static str]]),
}

impl NamedForms {
    pub(super) fn count(self) -> usize {
        match self {
            Self::Checked(forms) => forms.len(),
            Self::Names(forms) => forms.len(),
        }
    }

    pub(super) fn names(self, form: usize) -> &'static [&'static str] {
        match self {
            Self::Checked(forms) => forms[form].names,
            Self::Names(forms) => forms[form],
        }
    }

    pub(super) fn of_builtin(builtin: Builtin) -> Self {
        const N: &[&str] = &["n"];
        const N_SCALE: &[&str] = &["n", "scale"];
        const NUMBER: &[&str] = &["number"];
        const LIST: &[&str] = &["list"];
        let regular = match builtin {
            Builtin::BooleanList(_) => return Self::Names(&[LIST]),
            Builtin::Regular(regular) => regular,
        };
        Self::Names(match regular {
            RegularBuiltin::Collection(collection) => match collection_forms(collection) {
                Some(forms) => return Self::Checked(forms),
                None if matches!(collection, C::BulkList(BulkListBuiltin::Distinct)) => &[LIST],
                None => &[],
            },
            RegularBuiltin::Aggregate(_) => &[LIST],
            RegularBuiltin::Transcendental(_) => &[NUMBER],
            RegularBuiltin::Scalar(S::Decimal) => &[N_SCALE],
            RegularBuiltin::Scalar(
                S::Floor
                | S::Ceiling
                | S::RoundUp
                | S::RoundDown
                | S::RoundHalfUp
                | S::RoundHalfDown,
            ) => &[N, N_SCALE],
            RegularBuiltin::Scalar(S::Abs) => &[N],
            RegularBuiltin::Scalar(S::Odd | S::Even) => &[NUMBER],
            RegularBuiltin::Scalar(S::Modulo) => &[&["dividend", "divisor"]],
            RegularBuiltin::Scalar(S::Div | S::Divround) => &[],
        })
    }

    pub(super) fn of_conversion(conversion: Conversion) -> Self {
        const FROM: &[&str] = &["from"];
        Self::Names(match conversion {
            Conversion::String => &[FROM],
            Conversion::Scalar(ScalarConversion::Number) => {
                &[FROM, &["from", "grouping separator", "decimal separator"]]
            }
            Conversion::Scalar(ScalarConversion::Not) => &[&["negand"]],
        })
    }
}
