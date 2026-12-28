// SPDX-License-Identifier: Apache-2.0

struct Decimal<'a> {
    negative: bool,
    whole: &'a str,
    fraction: &'a str,
}

impl<'a> Decimal<'a> {
    fn parse(text: &'a str) -> Option<Self> {
        let negative = text.starts_with('-');
        let unsigned = text.strip_prefix('-').unwrap_or(text);
        let (whole, fraction) = match unsigned.split_once('.') {
            Some((_, "")) => return None,
            Some(parts) => parts,
            None => (unsigned, ""),
        };
        (!whole.is_empty()
            && whole
                .bytes()
                .chain(fraction.bytes())
                .all(|c| c.is_ascii_digit()))
        .then_some(Self {
            negative,
            whole,
            fraction,
        })
    }

    fn ticks(&self, scale: usize) -> Vec<u8> {
        self.whole
            .bytes()
            .chain(self.fraction.bytes().take(scale))
            .chain(std::iter::repeat_n(
                b'0',
                scale.saturating_sub(self.fraction.len()),
            ))
            .map(|b| b - b'0')
            .collect()
    }

    fn public_width(&self) -> bool {
        let fraction = self.fraction.trim_end_matches('0');
        self.whole.trim_start_matches('0').len() <= 38
            && fraction.len() <= 38
            && format!("{}{fraction}", self.whole).trim_matches('0').len() <= 38
    }
}

// Canonical public number text: no leading zero, no trailing fractional zero, no negative zero.
fn canonical(text: &str) -> bool {
    let unsigned = text.strip_prefix('-').unwrap_or(text);
    let (whole, fraction) = unsigned.split_once('.').unwrap_or((unsigned, ""));
    (whole == "0" || !whole.starts_with('0'))
        && !fraction.ends_with('0')
        && (unsigned == text || unsigned.bytes().any(|digit| digit != b'0' && digit != b'.'))
}

fn accepts(actual: &str, reference: &Decimal<'_>, scale: usize, public: bool) -> bool {
    if public && !canonical(actual) {
        return false;
    }
    let Some(actual) = Decimal::parse(actual) else {
        return false;
    };
    if actual.fraction.trim_end_matches('0').len() > scale || (public && !actual.public_width()) {
        return false;
    }
    let ticks = significant(&actual.ticks(scale)).to_vec();
    (ticks.is_empty() || actual.negative == reference.negative)
        && admissible(reference, scale)
            .iter()
            .any(|candidate| significant(candidate) == ticks)
}

fn significant(digits: &[u8]) -> &[u8] {
    let zeros = digits.iter().take_while(|&&digit| digit == 0).count();
    &digits[zeros..]
}

fn advance(mut digits: Vec<u8>, ticks: u8) -> Vec<u8> {
    let mut carry = ticks;
    for digit in digits.iter_mut().rev() {
        let sum = *digit + carry;
        *digit = sum % 10;
        carry = sum / 10;
    }
    if carry != 0 {
        digits.insert(0, carry);
    }
    digits
}

// The admissible ticks around a strictly inexact result whose toward-zero tick is
// `reference.ticks(scale)`: that tick, the next two, and the previous one unless it changes sign.
fn admissible(reference: &Decimal<'_>, scale: usize) -> Vec<Vec<u8>> {
    let mut below = reference.ticks(scale);
    let mut ticks: Vec<_> = (0..=2).map(|n| advance(below.clone(), n)).collect();
    if let Some(last) = below.iter().rposition(|&digit| digit != 0) {
        below[last] -= 1;
        below[last + 1..].fill(9);
        ticks.push(below);
    }
    ticks
}

fn as_decimal(digits: &[u8], scale: usize, negative: bool) -> String {
    let mut text = String::from(if negative { "-" } else { "" });
    for (i, &digit) in digits.iter().enumerate() {
        if scale != 0 && i == digits.len() - scale {
            text.push('.');
        }
        text.push(char::from(b'0' + digit));
    }
    text
}

// A toward-zero prefix of a strictly inexact result determines all four candidate ticks.
#[track_caller]
fn check(actual: &str, reference: &str, scale: u32, source: &str, public: bool) {
    let scale = scale as usize;
    let reference = Decimal::parse(reference).expect("independent decimal reference");
    assert!(scale <= 38 && reference.fraction.len() >= scale + 10);
    assert!(
        accepts(actual, &reference, scale, public),
        "{source}: {actual} not admissible at scale {scale}"
    );

    let ticks = reference.ticks(scale);
    let distant = advance(ticks.clone(), 4);
    let outside = as_decimal(&distant, scale, reference.negative);
    assert!(
        !accepts(&outside, &reference, scale, false),
        "{source}: accepted candidate more than three ULP away: {outside}"
    );
    let mut opposite = vec![0; scale + 1];
    opposite[scale] = 1;
    let opposite = as_decimal(&opposite, scale, !reference.negative);
    assert!(
        !accepts(&opposite, &reference, scale, false),
        "{source}: accepted candidate of the opposite sign: {opposite}"
    );
    let mut off_grid = ticks;
    off_grid.push(1);
    let off_grid = as_decimal(&off_grid, scale + 1, reference.negative);
    assert!(
        !accepts(&off_grid, &reference, scale, false),
        "{source}: accepted off-grid candidate: {off_grid}"
    );
}

#[allow(dead_code)]
#[track_caller]
pub fn assert_general(actual: &str, reference: &str, scale: u32, source: &str) {
    check(actual, reference, scale, source, true);
}

/// `stored` is the computed result that publication refused.
#[allow(dead_code)]
#[track_caller]
pub fn assert_general_refused(stored: &str, reference: &str, scale: u32, source: &str) {
    check(stored, reference, scale, source, false);
    let publishable = Decimal::parse(stored).is_some_and(|value| value.public_width());
    assert!(!publishable, "{source}: publication refused {stored}");
}

#[allow(dead_code)]
#[track_caller]
pub fn assert_general_stored(actual: &str, reference: &str, scale: u32, source: &str) {
    check(actual, reference, scale, source, false);
}
