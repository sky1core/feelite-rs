// SPDX-License-Identifier: Apache-2.0
use feelite::{Expression, ExpressionKind};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Tree {
    range: (usize, usize),
    kind: String,
    children: Vec<Tree>,
}

pub(super) fn tree(expression: Expression<'_>, origin: usize) -> Tree {
    use ExpressionKind::*;

    let child = |expression| tree(expression, origin);
    let (kind, children) = match expression.kind() {
        Null => ("Null".into(), vec![]),
        Boolean(value) => (format!("Boolean {value}"), vec![]),
        Number(value) => (value.to_decimal_text().unwrap(), vec![]),
        String(value) => (format!("String {value:?}"), vec![]),
        Input(name) => (format!("Input {name}"), vec![]),
        Local => ("Local".into(), vec![]),
        RowName { name, outer } => (
            format!("RowName {name}"),
            outer.into_iter().map(child).collect(),
        ),
        Member { target, name } => (format!("Member {name}"), vec![child(target)]),
        Index { target, index } => ("Index".into(), vec![child(target), child(index)]),
        Filter { target, condition } => ("Filter".into(), vec![child(target), child(condition)]),
        Binary {
            operator,
            left,
            right,
        } => (format!("{operator:?}"), vec![child(left), child(right)]),
        Negate(value) => ("Negate".into(), vec![child(value)]),
        InstanceOf { value, type_name } => (format!("InstanceOf {type_name}"), vec![child(value)]),
        If {
            condition,
            then_branch,
            else_branch,
        } => (
            "If".into(),
            vec![child(condition), child(then_branch), child(else_branch)],
        ),
        Iteration {
            kind,
            source,
            range_end,
            body,
        } => (
            format!("{kind:?}"),
            std::iter::once(source)
                .chain(range_end)
                .chain([body])
                .map(child)
                .collect(),
        ),
        List(list) => ("List".into(), list.items().map(child).collect()),
        Context(context) => (
            format!(
                "Context {:?}",
                context
                    .entries()
                    .map(|entry| entry.name)
                    .collect::<Vec<_>>()
            ),
            context.entries().map(|entry| child(entry.value)).collect(),
        ),
        Function { body } => ("Function".into(), vec![child(body)]),
        Call(call) => (
            format!(
                "{:?} {:?}",
                call.function(),
                call.arguments()
                    .map(|arg| (arg.name, arg.position))
                    .collect::<Vec<_>>()
            ),
            call.arguments().map(|arg| child(arg.value)).collect(),
        ),
        #[allow(unreachable_patterns)]
        _ => panic!("unexpected expression kind"),
    };
    let span = expression.span();
    Tree {
        range: (span.start - origin, span.end - origin),
        kind,
        children,
    }
}
