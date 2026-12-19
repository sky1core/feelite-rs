// SPDX-License-Identifier: Apache-2.0
use std::cmp::Ordering;

pub(crate) fn compare_strings(left: &str, right: &str) -> Ordering {
    left.cmp(right)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn string_order_compares_all_code_points() {
        let padded = "\0".repeat(4096);
        assert_eq!(compare_strings("", &padded), Ordering::Less);
        assert_eq!(compare_strings("\u{e000}", "😀"), Ordering::Less);
        assert_eq!(
            compare_strings("b", &format!("a{padded}")),
            Ordering::Greater
        );
    }
}
