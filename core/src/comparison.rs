// SPDX-License-Identifier: Apache-2.0
use crate::Value;
use std::cmp::Ordering;

pub(crate) fn convert_singleton_pair<'a, 'b>(
    left: &'a Value,
    right: &'b Value,
    domain: impl Fn(&Value, &Value) -> bool,
) -> (&'a Value, &'b Value, bool) {
    if domain(left, right) {
        return (left, right, true);
    }
    let a = singleton_item(left);
    let b = singleton_item(right);
    if a.is_some() || b.is_some() {
        let a = a.unwrap_or(left);
        let b = b.unwrap_or(right);
        if domain(a, b) {
            return (a, b, true);
        }
    }
    (left, right, false)
}

fn singleton_item(value: &Value) -> Option<&Value> {
    if let Value::List(items) = value
        && let [item] = items.as_slice()
    {
        return Some(item);
    }
    None
}

pub(crate) fn without_trailing_nuls(text: &str) -> &str {
    text.trim_end_matches('\0')
}

pub(crate) fn compare_strings(left: &str, right: &str) -> Ordering {
    without_trailing_nuls(left).cmp(without_trailing_nuls(right))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn string_order_ignores_trailing_nuls() {
        let padded = "\0".repeat(4096);
        assert_eq!(compare_strings("", &padded), Ordering::Equal);
        assert_eq!(
            compare_strings("b", &format!("a{padded}")),
            Ordering::Greater
        );
    }
}
