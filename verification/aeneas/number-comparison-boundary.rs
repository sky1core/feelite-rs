#[test]
fn number_comparison_boundary() {
    use std::{fs, io::Write};

    fn operand<'a>(fields: &mut impl Iterator<Item = &'a str>, slots: &mut WideSlots) -> Number {
        let coefficient = Uint256(std::array::from_fn(|_| fields.next().unwrap().parse().unwrap()));
        let exponent = fields.next().unwrap().parse().unwrap();
        let negative = fields.next().unwrap() == "1";
        let public_domain = match fields.next().unwrap() {
            "0" => Ok(()),
            "1" => Err(DigitDomain::Overflow),
            "2" => Err(DigitDomain::FractionalPrecision),
            "3" => Err(DigitDomain::Precision),
            _ => panic!("invalid domain"),
        };
        NumberStorage::select(FixedExactDecimal { coefficient, exponent, negative }, public_domain).place(slots)
    }

    let fixture = fs::read_to_string(std::env::var_os("FEEL_CMP_CASES").unwrap()).unwrap();
    let mut reply = fs::File::create(std::env::var_os("FEEL_CMP_RESULT").unwrap()).unwrap();
    let mut slots = WideSlots::default();
    let mut count = 0;
    for row in fixture.lines() {
        let mut fields = row.split_ascii_whitespace();
        let a = operand(&mut fields, &mut slots);
        let b = operand(&mut fields, &mut slots);
        assert!(fields.next().is_none());
        let parts = |number: &Number| {
            let value = number.exact_operand();
            (value.coefficient, value.exponent, value.negative)
        };
        let lower = feelite_decnum::fixed_compare::fixed_parts_order(parts(&a), parts(&b));
        writeln!(reply, "{row}\t{lower}\t{}", a.compare(&b)).unwrap();
        count += 1;
    }
    assert!(count > 0);
}
