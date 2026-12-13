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
    let a = actual.ticks(scale);
    let b = reference.ticks(scale);
    let width = a.len().max(b.len());
    let signed_digit = |digits: &[u8], negative, i: usize| {
        let digit = i.checked_sub(width - digits.len()).map_or(0, |j| digits[j]);
        if negative {
            -i16::from(digit)
        } else {
            i16::from(digit)
        }
    };
    let difference = (0..width).fold(0, |difference, i| {
        // Once a prefix differs by more than two ticks, later digits cannot bring it back.
        (difference * 10 + signed_digit(&a, actual.negative, i)
            - signed_digit(&b, reference.negative, i))
        .clamp(-4, 4)
    });
    if reference.negative {
        (-2..=1).contains(&difference)
    } else {
        (-1..=2).contains(&difference)
    }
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
    let mut distant = ticks.clone();
    let mut carry = 4;
    for digit in distant.iter_mut().rev() {
        let sum = *digit + carry;
        *digit = sum % 10;
        carry = sum / 10;
    }
    if carry != 0 {
        distant.insert(0, carry);
    }
    let outside = as_decimal(&distant, scale, reference.negative);
    assert!(
        !accepts(&outside, &reference, scale, false),
        "{source}: accepted candidate more than three ULP away: {outside}"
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

#[allow(dead_code)]
#[track_caller]
pub fn assert_general_stored(actual: &str, reference: &str, scale: u32, source: &str) {
    check(actual, reference, scale, source, false);
}
