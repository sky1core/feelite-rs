// SPDX-License-Identifier: Apache-2.0

use crate::{
    Collection, Value,
    logic_truth::{LogicalOp, Truth},
};

pub(crate) struct ListCursor {
    values: Collection<Value>,
    index: usize,
}

impl ListCursor {
    fn new(values: Collection<Value>) -> Self {
        Self { values, index: 0 }
    }

    pub(crate) fn next(&mut self) -> Option<&Value> {
        let item = self.values.as_slice().get(self.index)?;
        self.index += 1;
        Some(item)
    }
}

pub(crate) enum Cursor {
    List(ListCursor),
    Inclusive { next: i128, upper: i128 },
}

impl Cursor {
    pub(crate) fn list(values: Collection<Value>) -> Self {
        Self::List(ListCursor::new(values))
    }

    pub(crate) fn inclusive(start: i128, upper: i128) -> Self {
        Self::Inclusive { next: start, upper }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Quantifier {
    Some,
    Every,
}

impl Quantifier {
    pub(crate) fn identity(self) -> Truth {
        match self {
            Self::Some => Truth::False,
            Self::Every => Truth::True,
        }
    }

    pub(crate) fn combine(self, result: Truth, next: Truth) -> (Truth, bool) {
        let op = match self {
            Self::Some => LogicalOp::Or,
            Self::Every => LogicalOp::And,
        };
        let result = op.combine(result, next);
        (result, op.short_circuit(result).is_some())
    }
}

pub(crate) mod iteration_output {
    pub(crate) use crate::value::SizeLimit;
    use crate::{
        Value, ValueKind,
        value::{LayoutKey, ValueLayout, ValueLimits},
    };

    #[derive(Clone, Copy)]
    pub(crate) struct Size {
        limits: ValueLimits,
        layout: ValueLayout,
    }

    impl Size {
        pub(crate) fn new(limits: ValueLimits) -> Self {
            Self {
                limits,
                layout: ValueLayout::empty(),
            }
        }

        pub(crate) fn check_value(&mut self, value: &Value) -> Result<(), SizeLimit> {
            self.check_child_layout(value.layout(), value.kind())
        }

        pub(crate) fn check_child_layout(
            &mut self,
            layout: ValueLayout,
            kind: ValueKind,
        ) -> Result<(), SizeLimit> {
            self.layout.push_checked(self.limits, layout, kind, None)
        }

        pub(crate) fn check_complete_list(&self, layout: &ValueLayout) -> Result<(), SizeLimit> {
            self.limits.check(*layout)
        }

        pub(crate) fn collection_layout(&self) -> ValueLayout {
            self.layout
        }

        pub(crate) fn push_entry(
            &mut self,
            name: &str,
            value: &Value,
            identifiers_valid: bool,
        ) -> Result<(), SizeLimit> {
            self.layout.push_checked(
                self.limits,
                value.layout(),
                value.kind(),
                Some(LayoutKey::Classified {
                    name,
                    identifiers_valid,
                }),
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ListCursor, Quantifier};
    use crate::{Value, logic_truth::Truth};

    #[test]
    fn list_cursor_keeps_source_order_and_exhaustion() {
        let Value::List(values) =
            Value::new_list(vec![Value::from(2_i64), Value::from(-1_i64)]).unwrap()
        else {
            unreachable!()
        };
        let mut cursor = ListCursor::new(values);
        for expected in [Some("2"), Some("-1"), None, None] {
            let next = cursor
                .next()
                .map(|value| value.as_number().unwrap().to_decimal_text(40).unwrap());
            assert_eq!(next.as_deref(), expected);
        }
    }

    #[test]
    fn quantifiers_keep_the_empty_identities_and_the_ternary_fold() {
        use Truth::{False, True, Unknown};
        let some = Quantifier::Some;
        let every = Quantifier::Every;
        assert_eq!(some.identity(), False);
        assert_eq!(every.identity(), True);
        assert_eq!(some.combine(False, Unknown), (Unknown, false));
        assert_eq!(some.combine(Unknown, False), (Unknown, false));
        assert_eq!(some.combine(Unknown, True), (True, true));
        assert_eq!(every.combine(True, Unknown), (Unknown, false));
        assert_eq!(every.combine(Unknown, True), (Unknown, false));
        assert_eq!(every.combine(Unknown, False), (False, true));
    }
}
