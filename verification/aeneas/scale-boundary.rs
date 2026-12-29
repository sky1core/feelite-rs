#[test]
fn decimal_scale_boundary() {
    use std::{fs, io::Write};
    let fixture = fs::read_to_string(std::env::var_os("FEEL_SCALE_CASES").unwrap()).unwrap();
    let mut reply = fs::File::create(std::env::var_os("FEEL_SCALE_RESULT").unwrap()).unwrap();
    let mut scale_count = 0;
    let mut first_count = 0;
    for row in fixture.lines() {
        let mut fields = row.split_ascii_whitespace();
        let kind = fields.next().unwrap();
        match kind {
            "scale" => {
                let n: u64 = fields.next().unwrap().parse().unwrap();
                let w: [u64; 4] = std::array::from_fn(|_| fields.next().unwrap().parse().unwrap());
                assert!(fields.next().is_none());
                let (value, fits) = Uint256(w).scale(n);
                let [a, b, c, d] = value.0;
                writeln!(reply, "{row}\t{}\t{a}\t{b}\t{c}\t{d}", u8::from(fits)).unwrap();
                scale_count += 1;
            }
            "first" => {
                let edit: Option<u64> = match fields.next().unwrap() {
                    "-" => None,
                    x => Some(x.parse().unwrap()),
                };
                let mut words: Vec<u64> = fields.map(|x| x.parse().unwrap()).collect();
                let first = words.as_mut_slice().first_mut();
                let original = first.as_deref().copied();
                if let (Some(p), Some(x)) = (first, edit) {
                    *p = x;
                }
                let display = original.map(|x| x.to_string()).unwrap_or("-".into());
                write!(reply, "{row}\t|\t{display}").unwrap();
                for word in words {
                    write!(reply, "\t{word}").unwrap();
                }
                writeln!(reply).unwrap();
                first_count += 1;
            }
            _ => panic!("unknown row: {row}"),
        }
    }
    assert!(scale_count > 0 && first_count > 0);
}
