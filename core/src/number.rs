// SPDX-License-Identifier: Apache-2.0
use feelite_decnum::{
    Uint256,
    fixed_compare::{exact_decimal_order, narrow_decimal_order},
    fixed_decimal_coefficient::strip_u128_trailing_zeros,
    fixed_exact::{ExactDecimalRef, FixedExactDecimal},
};
use std::{error::Error, fmt, sync::Arc};

pub(crate) mod decimal_text;
pub(crate) mod literal;
mod render_segments;
pub(crate) use render_segments::DigitDomain;
pub use render_segments::DigitDomain as NumberFormatError;

#[derive(Clone)]
pub struct Number(Repr<Arc<WideNumber>>);

#[derive(Clone)]
enum Repr<Wide> {
    Narrow(NarrowNumber),
    Wide(Wide),
}

#[derive(Clone, Copy)]
#[repr(C)]
struct NarrowNumber {
    flags: NarrowFlags,
    exponent: i32,
    coefficient: [u64; 2],
}

#[derive(Clone, Copy)]
#[repr(u32)]
enum NarrowFlags {
    Positive = 1,
    Negative,
    PositiveOverflow,
    NegativeOverflow,
    PositiveFractionalPrecision,
    NegativeFractionalPrecision,
    PositivePrecision,
    NegativePrecision,
}

impl NarrowFlags {
    fn new(negative: bool, domain: Result<(), DigitDomain>) -> Self {
        match (domain, negative) {
            (Ok(()), false) => Self::Positive,
            (Ok(()), true) => Self::Negative,
            (Err(DigitDomain::Overflow), false) => Self::PositiveOverflow,
            (Err(DigitDomain::Overflow), true) => Self::NegativeOverflow,
            (Err(DigitDomain::FractionalPrecision), false) => Self::PositiveFractionalPrecision,
            (Err(DigitDomain::FractionalPrecision), true) => Self::NegativeFractionalPrecision,
            (Err(DigitDomain::Precision), false) => Self::PositivePrecision,
            (Err(DigitDomain::Precision), true) => Self::NegativePrecision,
        }
    }

    fn negative(self) -> bool {
        matches!(
            self,
            Self::Negative
                | Self::NegativeOverflow
                | Self::NegativeFractionalPrecision
                | Self::NegativePrecision
        )
    }

    fn public_domain(self) -> Result<(), DigitDomain> {
        match self {
            Self::Positive | Self::Negative => Ok(()),
            Self::PositiveOverflow | Self::NegativeOverflow => Err(DigitDomain::Overflow),
            Self::PositiveFractionalPrecision | Self::NegativeFractionalPrecision => {
                Err(DigitDomain::FractionalPrecision)
            }
            Self::PositivePrecision | Self::NegativePrecision => Err(DigitDomain::Precision),
        }
    }
}

#[derive(Clone, Copy)]
struct WideNumber {
    numeric: FixedExactDecimal,
    public_domain: Result<(), DigitDomain>,
}

pub(crate) struct NumberStorage(Repr<WideNumber>);

pub(crate) struct WideSlots {
    slots: [Option<Arc<WideNumber>>; 8],
    next: usize,
}

#[allow(clippy::derivable_impls)]
impl Default for WideSlots {
    fn default() -> Self {
        Self {
            slots: [None, None, None, None, None, None, None, None],
            next: 0,
        }
    }
}

impl WideSlots {
    fn store(&mut self, value: WideNumber) -> Arc<WideNumber> {
        let slot_count = self.slots.len();
        let start = self.next;
        let mut index = start;
        let index = loop {
            let Some(arc) = &mut self.slots[index] else {
                break index;
            };
            if let Some(stored) = Arc::get_mut(arc) {
                *stored = value;
                self.next = (index + 1) % slot_count;
                return Arc::clone(arc);
            }
            index = (index + 1) % slot_count;
            if index == start {
                break start;
            }
        };
        self.next = (index + 1) % slot_count;
        let arc = Arc::new(value);
        self.slots[index] = Some(Arc::clone(&arc));
        arc
    }
}

impl NumberStorage {
    #[inline]
    fn select(numeric: FixedExactDecimal, public_domain: Result<(), DigitDomain>) -> Self {
        let repr = match (numeric.coefficient.0, i32::try_from(numeric.exponent)) {
            ([lo, hi, 0, 0], Ok(exponent)) => Repr::Narrow(NarrowNumber::new(
                [lo, hi],
                exponent,
                numeric.negative,
                public_domain,
            )),
            _ => Repr::Wide(WideNumber {
                numeric,
                public_domain,
            }),
        };
        Self(repr)
    }

    #[inline]
    pub(crate) fn place(self, slots: &mut WideSlots) -> Number {
        Number(match self.0 {
            Repr::Narrow(number) => Repr::Narrow(number),
            Repr::Wide(value) => Repr::Wide(slots.store(value)),
        })
    }
}

impl NarrowNumber {
    fn new(
        coefficient: [u64; 2],
        exponent: i32,
        negative: bool,
        public_domain: Result<(), DigitDomain>,
    ) -> Self {
        Self {
            coefficient,
            exponent,
            flags: NarrowFlags::new(negative, public_domain),
        }
    }

    fn magnitude(self) -> u128 {
        let [lo, hi] = self.coefficient;
        (u128::from(hi) << 64) | u128::from(lo)
    }

    fn exact_operand(self) -> FixedExactDecimal {
        let [lo, hi] = self.coefficient;
        FixedExactDecimal {
            coefficient: Uint256([lo, hi, 0, 0]),
            exponent: i64::from(self.exponent),
            negative: self.flags.negative(),
        }
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Number>() == 24);

impl fmt::Debug for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let number = self.exact_operand();
        f.debug_struct("Number")
            .field("negative", &number.negative())
            .field("exponent", &number.exponent())
            .field("coefficient_bits", &number.coefficient_bit_len())
            .finish()
    }
}

impl Number {
    // The caller has checked the value's cached digit-domain result.
    pub(crate) fn render_checked_digits(&self) -> decimal_text::PlainDecimal {
        decimal_text::render_public(self.exact_operand())
    }

    pub(crate) fn from_i64(value: i64) -> Self {
        Self::from_parsed_literal(u128::from(value.unsigned_abs()), 0, value < 0)
    }

    pub(crate) fn from_u64(value: u64) -> Self {
        Self::from_parsed_literal(u128::from(value), 0, false)
    }

    pub(crate) fn from_fixed(
        slots: &mut WideSlots,
        coefficient: Uint256,
        exponent: i64,
        negative: bool,
    ) -> Self {
        Self::from_exact(
            slots,
            FixedExactDecimal::from_parts(coefficient, exponent, negative),
        )
    }

    pub(crate) fn from_exact(slots: &mut WideSlots, numeric: FixedExactDecimal) -> Self {
        let public_domain = decimal_text::classify_number(numeric.coefficient, numeric.exponent);
        NumberStorage::select(numeric, public_domain).place(slots)
    }

    // literal::parse has established both the declared decimal domain and its payload.
    pub(super) fn from_parsed_literal(coefficient: u128, exponent: i32, negative: bool) -> Self {
        Self(Repr::Narrow(NarrowNumber::new(
            [coefficient as u64, (coefficient >> 64) as u64],
            exponent,
            negative,
            Ok(()),
        )))
    }

    pub(crate) fn public_domain(&self) -> Result<(), DigitDomain> {
        match &self.0 {
            Repr::Narrow(value) => value.flags.public_domain(),
            Repr::Wide(value) => value.public_domain,
        }
    }

    pub(crate) fn exact_operand(&self) -> FixedExactDecimal {
        match &self.0 {
            Repr::Narrow(value) => value.exact_operand(),
            Repr::Wide(value) => value.numeric,
        }
    }

    #[inline]
    pub(crate) fn exact_operand_ref(&self) -> ExactDecimalRef<'_> {
        match &self.0 {
            Repr::Narrow(value) => ExactDecimalRef::from_narrow(
                &value.coefficient,
                i64::from(value.exponent),
                value.flags.negative(),
            ),
            Repr::Wide(value) => value.numeric.as_operand(),
        }
    }

    /// Logical coefficient for operation planning and kernels whose work
    /// depends on digit length. Removes all removable decimal zeros
    /// without allocating or changing the number's stored presentation.
    pub(crate) fn logical_operand(&self) -> FixedExactDecimal {
        self.exact_operand().without_padding()
    }

    #[inline(always)]
    pub(crate) fn compare(&self, other: &Self) -> i8 {
        if let (Repr::Narrow(a), Repr::Narrow(b)) = (&self.0, &other.0) {
            return narrow_decimal_order(
                (a.coefficient, a.exponent, a.flags.negative()),
                (b.coefficient, b.exponent, b.flags.negative()),
            );
        }
        exact_decimal_order(self.exact_operand_ref(), other.exact_operand_ref())
    }

    pub fn to_decimal_text(&self) -> Result<String, NumberFormatError> {
        Ok(decimal_text::render_number(self)?.as_str().to_owned())
    }

    pub(crate) fn negated(&self, slots: &mut WideSlots) -> Self {
        let negative = match &self.0 {
            Repr::Narrow(value) => value.flags.negative(),
            Repr::Wide(value) => value.numeric.negative,
        };
        self.with_sign(!negative, slots)
    }

    pub(crate) fn absolute(&self, slots: &mut WideSlots) -> Self {
        self.with_sign(false, slots)
    }

    fn with_sign(&self, negative: bool, slots: &mut WideSlots) -> Self {
        let numeric = match &self.0 {
            Repr::Narrow(value) => {
                let coefficient = value.magnitude();
                if coefficient == 0 {
                    return Self(Repr::Narrow(NarrowNumber::new(
                        [0, 0],
                        0,
                        false,
                        value.flags.public_domain(),
                    )));
                }
                let (coefficient, removed) = strip_u128_trailing_zeros(coefficient, u64::MAX);
                let exponent = i64::from(value.exponent) + i64::from(removed);
                if let Ok(exponent) = i32::try_from(exponent) {
                    return Self(Repr::Narrow(NarrowNumber::new(
                        [coefficient as u64, (coefficient >> 64) as u64],
                        exponent,
                        negative,
                        value.flags.public_domain(),
                    )));
                }
                FixedExactDecimal::from_parts(
                    Uint256([coefficient as u64, (coefficient >> 64) as u64, 0, 0]),
                    exponent,
                    negative,
                )
            }
            Repr::Wide(value) => {
                let numeric = value.numeric.without_padding();
                FixedExactDecimal::from_parts(numeric.coefficient, numeric.exponent, negative)
            }
        };
        NumberStorage::select(numeric, self.public_domain()).place(slots)
    }
}

pub(crate) const LOGICAL_NUMBER_BYTES: usize = 41;
pub(crate) const NUMERIC_RANGE_MESSAGE: &str = "the numeric value is outside the supported range";

impl DigitDomain {
    pub(crate) fn diagnostic_fields(self) -> (&'static str, &'static str) {
        let message = match self {
            Self::Overflow => NUMERIC_RANGE_MESSAGE,
            Self::FractionalPrecision => "numeric value exceeds supported fractional precision",
            Self::Precision => "numeric value exceeds supported significant precision",
        };
        ("NUMBER_OVERFLOW", message)
    }
}

impl fmt::Display for NumberFormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Overflow => NUMERIC_RANGE_MESSAGE,
            Self::FractionalPrecision => "FEEL number exceeds supported fractional precision",
            Self::Precision => "FEEL number exceeds supported significant precision",
        })
    }
}
impl Error for NumberFormatError {}

// Any value of the type: every stored coefficient, exponent and sign,
// including zero with any exponent and sign, and every digit-domain result.
#[cfg(kani)]
impl Number {
    pub(crate) fn arbitrary() -> Self {
        let public_domain = match kani::any::<u8>() % 4 {
            0 => Ok(()),
            1 => Err(DigitDomain::Overflow),
            2 => Err(DigitDomain::FractionalPrecision),
            _ => Err(DigitDomain::Precision),
        };
        Self::from_kani_operand(
            FixedExactDecimal {
                coefficient: Uint256(kani::any()),
                exponent: kani::any(),
                negative: kani::any(),
            },
            public_domain,
        )
    }

    pub(crate) fn from_kani_operand(
        numeric: FixedExactDecimal,
        public_domain: Result<(), DigitDomain>,
    ) -> Self {
        Self(match NumberStorage::select(numeric, public_domain).0 {
            Repr::Narrow(value) => Repr::Narrow(value),
            Repr::Wide(value) => Repr::Wide(Arc::new(value)),
        })
    }
}

#[cfg(kani)]
mod wide_slots_kani {
    use super::{
        Arc, DigitDomain, FixedExactDecimal, Number, NumberStorage, Repr, Uint256, WideNumber,
        WideSlots,
    };
    use std::ptr;

    fn same_value(actual: &WideNumber, expected: WideNumber) -> bool {
        let [a0, a1, a2, a3] = actual.numeric.coefficient.0;
        let [e0, e1, e2, e3] = expected.numeric.coefficient.0;
        (a0 == e0)
            & (a1 == e1)
            & (a2 == e2)
            & (a3 == e3)
            & (actual.numeric.exponent == expected.numeric.exponent)
            & (actual.numeric.negative == expected.numeric.negative)
            & (actual.public_domain == expected.public_domain)
    }

    fn arbitrary_value() -> WideNumber {
        WideNumber {
            numeric: FixedExactDecimal {
                coefficient: Uint256(kani::any()),
                exponent: kani::any(),
                negative: kani::any(),
            },
            public_domain: match kani::any::<u8>() % 4 {
                0 => Ok(()),
                1 => Err(DigitDomain::Overflow),
                2 => Err(DigitDomain::FractionalPrecision),
                _ => Err(DigitDomain::Precision),
            },
        }
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn wide_slots_store_from_arbitrary_state() {
        let kinds = kani::any::<[u8; 8]>().map(|kind| kind % 4);
        let start = usize::from(kani::any::<u8>() % 8);
        let mut slots = WideSlots {
            slots: [const { None }; 8],
            next: start,
        };
        let mut retained = [const { [None, None] }; 8];
        let mut before = [ptr::null(); 8];
        let mut previous_values = [arbitrary_value(); 8];
        for index in 0..8 {
            let kind = kinds[index];
            let value = arbitrary_value();
            previous_values[index] = value;
            if kind != 0 {
                let arc = Arc::new(value);
                before[index] = Arc::as_ptr(&arc);
                if kind >= 2 {
                    retained[index][0] = Some(Arc::clone(&arc));
                }
                if kind == 3 {
                    retained[index][1] = Some(Arc::clone(&arc));
                }
                slots.slots[index] = Some(arc);
            }
        }

        let mut expected_offset = 8;
        for offset in (0..8).rev() {
            if kinds[(start + offset) % 8] < 2 {
                expected_offset = offset;
            }
        }
        let expected_index = (start + expected_offset) % 8;
        let reuse = expected_offset < 8 && kinds[expected_index] == 1;
        let value = arbitrary_value();
        let Number(Repr::Wide(returned)) = NumberStorage(Repr::Wide(value)).place(&mut slots)
        else {
            panic!("wide storage must return a wide number");
        };

        assert!(same_value(&returned, value), "returned value changed");
        let mut has_retained = false;
        for index in 0..8 {
            for holder in &retained[index] {
                if let Some(arc) = holder {
                    has_retained = true;
                    assert!(
                        same_value(arc, previous_values[index]),
                        "retained value changed"
                    );
                }
            }
        }
        assert!(slots.next < 8, "next slot out of range");

        let returned_ptr = Arc::as_ptr(&returned);
        let installed_as_expected = slots.slots[expected_index]
            .as_ref()
            .is_some_and(|slot| Arc::ptr_eq(slot, &returned));
        assert!(
            installed_as_expected,
            "returned allocation is missing from the selected slot"
        );
        assert_eq!(slots.next, (expected_index + 1) % 8);
        let left = usize::from(kani::any::<u8>() % 8);
        let right = usize::from(kani::any::<u8>() % 8);
        if left != right
            && let (Some(a), Some(b)) = (&slots.slots[left], &slots.slots[right])
        {
            assert!(!Arc::ptr_eq(a, b), "two slots share one allocation");
        }
        for (index, previous_ptr) in before.into_iter().enumerate() {
            assert!(
                ptr::eq(previous_ptr, returned_ptr) == (reuse && index == expected_index),
                "returned allocation must reuse only the selected slot or be fresh"
            );
            if index != expected_index {
                let current = slots.slots[index].as_ref().map_or(ptr::null(), Arc::as_ptr);
                assert!(ptr::eq(current, previous_ptr), "unselected slot changed");
            }
        }

        let reused_selected_slot = ptr::eq(before[expected_index], returned_ptr);
        kani::cover!(
            installed_as_expected & reused_selected_slot & (expected_offset == 0),
            "reused the starting slot"
        );
        kani::cover!(
            installed_as_expected & reused_selected_slot & (expected_offset > 0),
            "reused a slot after skipping shared slots"
        );
        kani::cover!(
            installed_as_expected & !reused_selected_slot & (kinds[expected_index] == 0),
            "allocated into an empty slot"
        );
        kani::cover!(
            installed_as_expected & !reused_selected_slot & (expected_offset == 8),
            "replaced the starting slot when all eight were shared"
        );
        kani::cover!(
            installed_as_expected & reused_selected_slot & has_retained,
            "reused a slot while a previous result was retained"
        );
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn wide_slots_store_three_from_empty() {
        let mut slots = WideSlots::default();
        let mut retained: [Option<(Arc<WideNumber>, WideNumber)>; 3] = [const { None }; 3];
        for step in 0..3 {
            let value = arbitrary_value();
            let Number(Repr::Wide(returned)) = NumberStorage(Repr::Wide(value)).place(&mut slots)
            else {
                panic!("wide storage must return a wide number");
            };
            assert!(same_value(&returned, value), "returned value changed");
            for holder in &retained {
                if let Some((arc, previous_value)) = holder {
                    assert!(same_value(arc, *previous_value), "retained value changed");
                }
            }
            assert!(slots.next < 8, "next slot out of range");

            if kani::any() {
                retained[step] = Some((returned, value));
            }
        }
        kani::cover!(
            retained[0].is_some() & retained[1].is_some() & retained[2].is_some(),
            "retained all three returned allocations"
        );
    }
}

#[cfg(test)]
mod coefficient_domain_tests {
    use super::{Number, Uint256, WideSlots};

    #[test]
    fn storage_selects_by_raw_coefficient_and_exponent() {
        use super::{DigitDomain, FixedExactDecimal, Repr, decimal_text::stored_number};

        let mut slots = WideSlots::default();
        let padded = [6_873_995_514_006_732_800, 17_316_620_476_856_118_468, 2, 0];
        for (words, exponent, narrow, domain) in [
            (
                [u64::MAX, u64::MAX, 0, 0],
                -1,
                true,
                Err(DigitDomain::Precision),
            ),
            ([0, 0, 1, 0], -1, false, Err(DigitDomain::Precision)),
            (
                [0, 0, 1, 0],
                -39,
                false,
                Err(DigitDomain::FractionalPrecision),
            ),
            (padded, -2, false, Ok(())),
            ([1, 0, 0, 0], 38, true, Err(DigitDomain::Overflow)),
            (
                [1, 0, 0, 0],
                i64::from(i32::MIN),
                true,
                Err(DigitDomain::Overflow),
            ),
            (
                [1, 0, 0, 0],
                i64::from(i32::MIN) - 1,
                false,
                Err(DigitDomain::Overflow),
            ),
            (
                [1, 0, 0, 0],
                i64::from(i32::MAX),
                true,
                Err(DigitDomain::Overflow),
            ),
            (
                [1, 0, 0, 0],
                i64::from(i32::MAX) + 1,
                false,
                Err(DigitDomain::Overflow),
            ),
            ([0, 0, 0, 0], i64::MAX, false, Ok(())),
        ] {
            let exact = FixedExactDecimal {
                coefficient: Uint256(words),
                exponent,
                negative: true,
            };
            let number = Number::from_exact(&mut slots, exact);
            assert_eq!(matches!(number.0, Repr::Narrow(_)), narrow);
            assert_eq!(number.public_domain(), domain);
            let stored = number.exact_operand();
            assert_eq!(
                (stored.coefficient, stored.exponent, stored.negative),
                (exact.coefficient, exact.exponent, exact.negative)
            );
            if let Some(storage) = stored_number(exact) {
                let number = storage.place(&mut slots);
                assert_eq!(matches!(number.0, Repr::Narrow(_)), narrow);
                assert_eq!(number.public_domain(), domain);
                let stored = number.exact_operand();
                assert_eq!(
                    (stored.coefficient, stored.exponent, stored.negative),
                    (exact.coefficient, exact.exponent, exact.negative)
                );
            } else {
                assert!(exponent.unsigned_abs() > 76 && words != [0; 4]);
            }
        }
    }

    #[test]
    fn narrow_sign_and_order_preserve_exact_decimal_behavior() {
        use super::Repr;

        let mut slots = WideSlots::default();
        let padded = Number::from_fixed(&mut slots, Uint256([120, 0, 0, 0]), -2, true);
        let absolute = padded.absolute(&mut slots);
        let negated = padded.negated(&mut slots);
        assert!(matches!(absolute.0, Repr::Narrow(_)));
        for value in [&absolute, &negated] {
            let exact = value.exact_operand();
            assert_eq!(
                (exact.coefficient.0, exact.exponent, exact.negative),
                ([12, 0, 0, 0], -1, false)
            );
        }
        let raw = padded.exact_operand();
        assert_eq!(
            (raw.coefficient.0, raw.exponent, raw.negative),
            ([120, 0, 0, 0], -2, true)
        );

        let same = Number::from_fixed(&mut slots, Uint256([12, 0, 0, 0]), -1, true);
        assert_eq!(padded.compare(&same), 0);
        assert_eq!(padded.compare(&absolute), -1);
        let maximum = Number::from_fixed(&mut slots, Uint256([u64::MAX, u64::MAX, 0, 0]), 0, false);
        let scaled = Number::from_fixed(&mut slots, Uint256([4, 0, 0, 0]), 38, false);
        assert_eq!(maximum.compare(&scaled), -1);
        assert_eq!(scaled.compare(&maximum), 1);

        let smallest_exponent = Number::from_fixed(
            &mut slots,
            Uint256([1, 0, 0, 0]),
            i64::from(i32::MIN),
            false,
        );
        let padded_at_max = Number::from_fixed(
            &mut slots,
            Uint256([10, 0, 0, 0]),
            i64::from(i32::MAX),
            false,
        );
        assert_eq!(padded_at_max.compare(&smallest_exponent), 1);
        let negated = padded_at_max.negated(&mut slots);
        assert!(matches!(negated.0, Repr::Wide(_)));
        let exact = negated.exact_operand();
        assert_eq!(
            (exact.coefficient.0, exact.exponent, exact.negative),
            ([1, 0, 0, 0], i64::from(i32::MAX) + 1, true)
        );
    }

    #[test]
    fn prepared_and_published_numbers_are_narrow_with_wide_intermediates() {
        use super::Repr;
        use crate::{Environment, EvaluationOutcome, Value};

        fn check_narrow(value: &Value) {
            match value {
                Value::Number(number) => assert!(matches!(number.0, Repr::Narrow(_))),
                Value::List(list) => list.as_slice().iter().for_each(check_narrow),
                Value::Context(context) => {
                    context
                        .as_slice()
                        .iter()
                        .for_each(|entry| check_narrow(&entry.value));
                }
                other => panic!("expected a numeric value or collection, got {other:?}"),
            }
        }

        let env = Environment::new(["x", "nested"]).unwrap();
        let x = "99999999999999999999999999999999999999";
        let input = env
            .prepare_input([
                ("x", Value::new_number(x).unwrap()),
                ("nested", Value::from_json(br#"[{"n":12.340}]"#).unwrap()),
            ])
            .unwrap();
        input.backing.slots.values().for_each(check_narrow);
        for (source, expected) in [
            ("(x * x) / x", x),
            ("[x * x][1] / x", x),
            ("{ p: x * x, q: p / x }.q", x),
            (
                "{ v: for i in 1..12 return x * x + i, d: v[1] - v[12] }.d",
                "-11",
            ),
        ] {
            let value = env
                .compile(source)
                .unwrap()
                .evaluate_prepared_value(&input)
                .unwrap();
            check_narrow(&value);
            assert_eq!(
                value.as_number().unwrap().to_decimal_text().unwrap(),
                expected,
                "{source}"
            );
        }
        for source in ["nested", "[{n: 12.340}]", "[{n: (x * x) / x}]"] {
            let value = env
                .compile(source)
                .unwrap()
                .evaluate_prepared_value(&input)
                .unwrap();
            check_narrow(&value);
            let number = value.as_list().unwrap()[0]
                .get("n")
                .unwrap()
                .as_number()
                .unwrap();
            if source == "[{n: (x * x) / x}]" {
                assert_eq!(number.to_decimal_text().unwrap(), x);
            } else {
                let exact = number.exact_operand();
                assert_eq!(
                    (exact.coefficient.0, exact.exponent, exact.negative),
                    ([12340, 0, 0, 0], -3, false)
                );
                assert_eq!(number.to_decimal_text().unwrap(), "12.34");
            }
        }
        for source in [
            "x * x",
            "[x * x]",
            "{p: x * x}",
            "10000000000000000000000000000000000000 * 10",
            "10 ** 37 * 10",
        ] {
            assert!(
                matches!(env.compile(source).unwrap().evaluate_prepared(&input).unwrap(),
                EvaluationOutcome::NullWithError(d) if d.code == "NUMBER_OVERFLOW"),
                "{source}"
            );
        }
    }

    #[test]
    fn debug_keeps_the_stored_exponent_sign_and_bit_width() {
        for (value, expected) in [
            (
                Number::from_fixed(&mut WideSlots::default(), Uint256([0; 4]), i64::MIN, true),
                "Number { negative: false, exponent: 0, coefficient_bits: 0 }",
            ),
            (
                Number::from_fixed(&mut WideSlots::default(), Uint256([u64::MAX; 4]), -40, true),
                "Number { negative: true, exponent: -40, coefficient_bits: 256 }",
            ),
            (
                Number::from_fixed(&mut WideSlots::default(), Uint256([10, 0, 0, 0]), -1, false),
                "Number { negative: false, exponent: -1, coefficient_bits: 4 }",
            ),
        ] {
            assert_eq!(format!("{value:?}"), expected);
        }
    }

    #[test]
    fn fixed_four_word_comparison_preserves_sign_and_virtual_exponent_alignment() {
        let wide = Number::from_fixed(&mut WideSlots::default(), Uint256([0, 0, 1, 0]), 0, false);
        let equal =
            Number::from_fixed(&mut WideSlots::default(), Uint256([0, 0, 10, 0]), -1, false);
        let larger =
            Number::from_fixed(&mut WideSlots::default(), Uint256([1, 0, 10, 0]), -1, false);
        assert_eq!(wide.compare(&equal), 0);
        assert_eq!(wide.compare(&larger), -1);
        assert_eq!(
            wide.negated(&mut WideSlots::default())
                .compare(&larger.negated(&mut WideSlots::default())),
            1
        );
        let smaller = Number::from_fixed(
            &mut WideSlots::default(),
            Uint256([u64::MAX; 4]),
            i64::MIN,
            false,
        );
        // Absolute value undoes negation without rounding a 256-bit magnitude.
        let maximum = Number::from_fixed(
            &mut WideSlots::default(),
            Uint256([u64::MAX; 4]),
            -40,
            false,
        );
        assert_eq!(maximum.exact_operand().coefficient_bit_len(), 256);
        assert_eq!(
            maximum
                .negated(&mut WideSlots::default())
                .absolute(&mut WideSlots::default())
                .compare(&maximum),
            0
        );
        let enormous = Number::from_fixed(
            &mut WideSlots::default(),
            Uint256([1, 0, 0, 0]),
            i64::MAX,
            false,
        );
        assert_eq!(smaller.compare(&enormous), -1);
        assert_eq!(Number::from_i64(i64::MIN).compare(&Number::from_u64(0)), -1);
    }

    // Unary minus changes the sign and preserves the coefficient and exponent.
    #[test]
    fn negation_preserves_coefficient_at_both_storage_exponent_extremes() {
        for (coefficient, exponent) in [
            (Uint256([17, u64::MAX, 0, 0]), i64::MIN),
            (Uint256([17, 0, 1, 0]), i64::MAX),
        ] {
            let number = Number::from_fixed(&mut WideSlots::default(), coefficient, exponent, true);
            let result = number.negated(&mut WideSlots::default()).exact_operand();
            assert_eq!(result.coefficient, coefficient);
            assert_eq!(result.exponent(), exponent);
            assert!(!result.negative());
        }
    }

    #[test]
    fn feel_number_producers_preserve_value_sign() {
        use crate::{Environment, Value, compile};

        fn check(value: &Value, negative: bool, source: &str) {
            let number = value
                .as_number()
                .expect("numeric producer returned a number");
            assert_eq!(number.exact_operand().negative(), negative, "{source}");
        }

        for (source, negative) in [
            ("-1.25", true),
            (r#"number("-1.25")"#, true),
            ("-1.25 + -2.5", true),
            ("1.25 - 2.5", true),
            ("-1.25 * 2.5", true),
            ("-1 / 4", true),
            ("divround(-1, 3)", true),
            ("modulo(1, -3)", true),
            ("(-2) ** 5", true),
            ("2 ** 3", false),
            ("decimal(-1.25, 1)", true),
            ("abs(-1.25)", false),
            ("sqrt(2)", false),
            ("exp(-2)", false),
            ("log(0.5)", true),
            ("sum([-1, -2])", true),
            ("product([-1, 2])", true),
            ("mean([-1, -2])", true),
            ("median([-1, -2])", true),
            ("stddev([-1, 2])", false),
        ] {
            let actual = compile(source)
                .unwrap()
                .evaluate_value()
                .unwrap_or_else(|error| panic!("{source}: {error:?}"));
            check(&actual, negative, source);
        }

        let env = Environment::new(["x"]).unwrap();
        let program = env.compile("x").unwrap();
        for (source, value) in [
            ("host integer", Value::from(-1i64)),
            ("host decimal", Value::new_number("-1.25").unwrap()),
            ("JSON", Value::from_json(b"-1.25").unwrap()),
            (
                "tagged JSON",
                Value::from_tagged_json(br#"["feelite/v1",["number","-1.25"]]"#).unwrap(),
            ),
        ] {
            check(&value, true, source);
            let input = env.prepare_input([("x", value.clone())]).unwrap();
            check(
                &program.evaluate_prepared_value(&input).unwrap(),
                true,
                source,
            );
        }
    }
}
