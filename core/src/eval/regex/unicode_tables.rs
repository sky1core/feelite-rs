// SPDX-License-Identifier: Apache-2.0
// Lookups over the official UCD tables emitted by tools/unicode/generate.py.

include!("unicode_tables_data.rs");

pub(super) fn property(name: &[char]) -> Option<&'static [(u32, u32)]> {
    let compare = |key: &str| key.chars().cmp(name.iter().copied());
    let index = PROPERTIES.partition_point(|entry| compare(entry.0).is_lt());
    let &(key, first, end) = PROPERTIES.get(index)?;
    (compare(key).is_eq()).then_some(&RANGES[first..end])
}

pub(super) fn shorthand(name: char) -> Option<&'static [(u32, u32)]> {
    let name = name.to_ascii_lowercase();
    SHORTHANDS
        .iter()
        .find_map(|&(letter, first, end)| (letter == name).then_some(&RANGES[first..end]))
}

pub(super) fn fold_range((low, high): (u32, u32)) -> Vec<(u32, u32)> {
    // Add direct equivalences of original members only. Repeating this operation
    // on inserted members would incorrectly take a transitive closure.
    let first = CASES.partition_point(|row| row.0 < low);
    let end = CASES.partition_point(|row| row.0 <= high);
    let variants = if first < end {
        &CASE_VARIANTS[usize::from(CASES[first].3)..usize::from(CASES[end - 1].4)]
    } else {
        &[]
    };
    let mut result = Vec::with_capacity(1 + variants.len());
    result.push((low, high));
    result.extend(variants.iter().map(|&cp| (cp, cp)));
    result
}

pub(super) fn case_equivalent(left: char, right: char) -> bool {
    let mapping = |ch: char| {
        let cp = u32::from(ch);
        let index = CASES.partition_point(|row| row.0 < cp);
        match CASES.get(index) {
            Some(&(key, lower, upper, ..)) if key == cp => (lower, upper),
            _ => (cp, cp),
        }
    };
    let (left_lower, left_upper) = mapping(left);
    let (right_lower, right_upper) = mapping(right);
    left_lower == right_lower || left_upper == right_upper
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named_property(name: &str) -> Option<&'static [(u32, u32)]> {
        property(&name.chars().collect::<Vec<_>>())
    }

    fn contains(ranges: &[(u32, u32)], target: char) -> bool {
        let r = u32::from(target);
        ranges.iter().any(|&(lo, hi)| (lo..=hi).contains(&r))
    }

    #[test]
    fn generated_property_and_shorthand_runs_are_already_canonical() {
        let properties = PROPERTIES.iter().map(|&(_, start, end)| (start, end));
        let shorthands = SHORTHANDS.iter().map(|&(_, start, end)| (start, end));
        for (start, end) in properties.chain(shorthands) {
            let ranges = &RANGES[start..end];
            assert!(ranges.iter().all(|&(lo, hi)| lo <= hi && hi <= 0x10_ffff));
            assert!(ranges.windows(2).all(|pair| pair[0].1 + 1 < pair[1].0));
        }
    }

    #[test]
    fn pinned_unicode_ranges_and_xsd_names() {
        assert!(contains(named_property("IsGreekandCoptic").unwrap(), 'Σ'));
        assert!(!contains(named_property("IsGreekandCoptic").unwrap(), 'S'));
        assert!(named_property("lu").is_none());
        assert!(contains(shorthand('d').unwrap(), '٢'));
        assert!(contains(shorthand('w').unwrap(), '🙂'));
        assert!(contains(shorthand('s').unwrap(), '\r'));
        assert!(!contains(shorthand('s').unwrap(), '\u{a0}'));
        assert!(contains(shorthand('i').unwrap(), ':'));
        assert!(!contains(shorthand('i').unwrap(), '2'));
        assert!(contains(shorthand('c').unwrap(), '2'));
    }

    #[test]
    fn block_repertoire_comes_from_the_complete_official_sources() {
        assert_eq!(named_property("IsLycian").unwrap(), &[(0x10280, 0x1029f)]);
        assert_eq!(
            named_property("IsSupplementalArrows-C").unwrap(),
            &[(0x1f800, 0x1f8ff)]
        );
        assert_eq!(named_property("IsPrivateUse").unwrap(), &[(0xe000, 0xf8ff)]);
        assert_eq!(
            named_property("IsSupplementaryPrivateUseArea-A").unwrap(),
            &[(0xf0000, 0xfffff)]
        );
        assert_eq!(
            named_property("IsSpecials").unwrap(),
            &[(0xfeff, 0xfeff), (0xfff0, 0xfffd)]
        );
        for name in [
            "LC",
            "Cs",
            "IsHighSurrogates",
            "IsHighPrivateUseSurrogates",
            "IsLowSurrogates",
            "IsSupplementalArrowsC",
            "IsGreek_and_Coptic",
        ] {
            assert!(named_property(name).is_none(), "{name}");
        }
    }

    #[test]
    fn scalar_casing_uses_unicode_full_upper_or_lower_mapping() {
        assert!(case_equivalent('K', 'K'));
        assert!(case_equivalent('Σ', 'ς'));
        assert!(case_equivalent('I', 'ı'));
        assert!(!case_equivalent('i', 'İ'));
        assert!(contains(&fold_range((u32::from('K'), u32::from('K'))), 'K'));
        assert!(!contains(
            &fold_range((u32::from('i'), u32::from('i'))),
            'İ'
        ));
    }
}
