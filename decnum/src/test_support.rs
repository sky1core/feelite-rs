// SPDX-License-Identifier: Apache-2.0
pub fn limbs(value: u128) -> Vec<u64> {
    match value {
        0 => Vec::new(),
        n if n <= u64::MAX as u128 => vec![n as u64],
        n => vec![n as u64, (n >> 64) as u64],
    }
}

// Independent base-10 input model: each input digit is accumulated directly in
// base 2^64 using primitive u128 arithmetic, without any decnum operation.
pub fn decimal_limbs(digits: &str) -> Vec<u64> {
    let mut words = Vec::<u64>::new();
    for digit in digits.bytes() {
        assert!(digit.is_ascii_digit());
        let mut carry = u128::from(digit - b'0');
        for word in &mut words {
            let next = u128::from(*word) * 10 + carry;
            *word = next as u64;
            carry = next >> 64;
        }
        if carry != 0 {
            words.push(carry as u64);
        }
    }
    words
}

pub fn decimal_parts(number: &crate::fixed_exact::FixedExactDecimal) -> ([u64; 4], i64, bool) {
    (number.coefficient.0, number.exponent, number.negative)
}

mod general_decimal;

pub fn assert_stored_general(
    number: crate::fixed_exact::FixedExactDecimal,
    reference: &str,
    scale: u32,
    source: &str,
) {
    if number.coefficient.0 == [0; 4] {
        assert_normalized(&number, source);
        general_decimal::assert_general_stored("0", reference, scale, source);
        return;
    }

    let mut digits = vec![0u16];
    for word in number.coefficient.0.iter().rev() {
        for byte in word.to_be_bytes() {
            let mut carry = u16::from(byte);
            for digit in &mut digits {
                let next = 256 * *digit + carry;
                *digit = next % 10;
                carry = next / 10;
            }
            while carry != 0 {
                digits.push(carry % 10);
                carry /= 10;
            }
        }
    }
    let mut magnitude: String = digits
        .into_iter()
        .rev()
        .map(|digit| char::from(b'0' + digit as u8))
        .collect();
    assert!(
        number.exponent.unsigned_abs() <= (reference.len() + 78) as u64,
        "{source}: value exponent cannot be within the reference's tolerance"
    );
    if number.exponent >= 0 {
        magnitude.extend(std::iter::repeat_n('0', number.exponent as usize));
    } else {
        let places = number.exponent.unsigned_abs() as usize;
        if places >= magnitude.len() {
            let zeros = "0".repeat(places - magnitude.len());
            magnitude = format!("0.{zeros}{magnitude}");
        } else {
            magnitude.insert(magnitude.len() - places, '.');
        }
    }
    if number.negative {
        magnitude.insert(0, '-');
    }
    general_decimal::assert_general_stored(&magnitude, reference, scale, source);
}

// Zero is stored as non-negative 0 with exponent 0; a nonzero coefficient keeps no removable zero.
pub fn assert_normalized(number: &crate::fixed_exact::FixedExactDecimal, source: &str) {
    let words = number.coefficient.0;
    if words == [0; 4] {
        assert!(number.exponent == 0 && !number.negative, "{source}");
        return;
    }
    let last = words
        .iter()
        .rev()
        .fold(0u128, |rest, &word| ((rest << 64) | u128::from(word)) % 10);
    assert_ne!(last, 0, "{source}: removable trailing zero");
}
