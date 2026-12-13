// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Truth {
    False,
    True,
    Unknown,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LogicalOp {
    And,
    Or,
}

impl LogicalOp {
    pub(crate) fn short_circuit(self, left: Truth) -> Option<Truth> {
        match (self, left) {
            (Self::And, Truth::False) | (Self::Or, Truth::True) => Some(left),
            _ => None,
        }
    }

    pub(crate) fn combine(self, left: Truth, right: Truth) -> Truth {
        use Truth::{False, True, Unknown};
        match (self, left, right) {
            (Self::And, False, _) | (Self::And, _, False) => False,
            (Self::Or, True, _) | (Self::Or, _, True) => True,
            (Self::And, True, True) => True,
            (Self::Or, False, False) => False,
            _ => Unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{LogicalOp, Truth};

    #[test]
    fn truth_tables_and_left_short_circuit() {
        use Truth::{False as F, True as T, Unknown as U};

        let states = [F, T, U];
        for (op, short, table) in [
            (
                LogicalOp::And,
                [Some(F), None, None],
                [[F, F, F], [F, T, U], [F, U, U]],
            ),
            (
                LogicalOp::Or,
                [None, Some(T), None],
                [[F, T, U], [T, T, T], [U, T, U]],
            ),
        ] {
            for (i, left) in states.into_iter().enumerate() {
                assert_eq!(op.short_circuit(left), short[i], "{op:?} {left:?}");
                for (j, right) in states.into_iter().enumerate() {
                    assert_eq!(
                        op.combine(left, right),
                        table[i][j],
                        "{op:?} {left:?} {right:?}"
                    );
                }
            }
        }
    }
}
