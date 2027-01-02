// SPDX-License-Identifier: Apache-2.0
//! Line protocol for FEEL evaluation.
use feelite::{Diagnostic, DivisionMode, Environment, EvaluationOutcome, RuntimeFailure, Value};
use std::io::{self, BufRead, Write};
#[derive(Clone, Copy)]
enum Output {
    Json,
    TaggedJson,
    HostDecimal,
    FeelDecimal,
}

fn main() -> io::Result<()> {
    let output = match std::env::args().nth(1).as_deref() {
        None => Output::Json,
        Some("--tagged-json") => Output::TaggedJson,
        Some("--host-decimal") => Output::HostDecimal,
        Some("--feel-decimal") => Output::FeelDecimal,
        Some(_) => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
    };
    let stdin = io::stdin();
    let mut stdout = io::BufWriter::new(io::stdout().lock());
    for row in stdin.lock().lines() {
        let row = row?;
        let mut fields = row.splitn(3, '\t');
        let mode = match fields.next().expect("division mode") {
            "exact" => DivisionMode::Div,
            "round" => DivisionMode::DivRound,
            "floor" => DivisionMode::Floor,
            "ceil" => DivisionMode::Ceil,
            _ => panic!("invalid division mode"),
        };
        let scale: i32 = fields
            .next()
            .expect("scale")
            .parse()
            .expect("integer scale");
        let source = fields.next().expect("source");
        let env =
            Environment::from_declarations_with_division([], mode, scale).expect("valid settings");
        match env.compile(source) {
            Err(error) => writeln!(stdout, "COMPILE\t{}", error.code)?,
            Ok(program) => match program.evaluate() {
                Err(RuntimeFailure::Diagnostic(error)) => writeln!(stdout, "ERR\t{}", error.code)?,
                Err(error) => writeln!(stdout, "ERR\t{error:?}")?,
                Ok(EvaluationOutcome::NullWithError(error)) => {
                    writeln!(stdout, "NULL_WITH_ERROR\t{}", error.code)?
                }
                Ok(EvaluationOutcome::Invalid { warnings, error }) => {
                    write!(stdout, "INVALID\t{}", error.code)?;
                    if !warnings.is_empty() {
                        stdout.write_all(b"\t")?;
                        write_warnings(&mut stdout, &warnings)?;
                    }
                    writeln!(stdout)?;
                }
                Ok(EvaluationOutcome::Value(value)) => {
                    stdout.write_all(b"VALUE\t")?;
                    write_value(&mut stdout, &value, output)?;
                }
                Ok(EvaluationOutcome::WithWarnings {
                    value,
                    warnings,
                    error,
                }) => {
                    write!(
                        stdout,
                        "WITH_WARNINGS\t{}\t",
                        error.as_ref().map_or("", |d| d.code.as_ref())
                    )?;
                    write_warnings(&mut stdout, &warnings)?;
                    stdout.write_all(b"\t")?;
                    write_value(&mut stdout, &value, output)?;
                }
                Ok(other) => writeln!(stdout, "OTHER_OUTCOME\t{other:?}")?,
            },
        }
    }
    stdout.flush()
}

fn write_warnings(out: &mut impl Write, warnings: &[Diagnostic]) -> io::Result<()> {
    let mut separator = b"".as_slice();
    for diagnostic in warnings {
        out.write_all(separator)?;
        out.write_all(diagnostic.code.as_bytes())?;
        separator = b",";
    }
    Ok(())
}

fn write_value(out: &mut impl Write, value: &Value, output: Output) -> io::Result<()> {
    match output {
        Output::Json => out.write_all(&value.to_json(usize::MAX).expect("public JSON"))?,
        Output::TaggedJson => out.write_all(
            &value
                .to_tagged_json(usize::MAX)
                .expect("public tagged JSON"),
        )?,
        Output::HostDecimal => {
            // Sign, up to 38 digits on each side, and a decimal point.
            let text = value
                .as_number()
                .expect("host number")
                .to_decimal_text()
                .expect("public decimal text");
            out.write_all(text.as_bytes())?;
        }
        Output::FeelDecimal => {
            // Run the public conversion on the already-published number.
            // Reparenting the producing expression inside string(...) would
            // change the domain of top-level context and function syntax.
            value.as_number().expect("FEEL number input");
            let environment = Environment::new(["n"]).expect("FEEL string environment");
            let program = environment.compile("string(n)").expect("FEEL conversion");
            let input = environment
                .prepare_input([("n", value.clone())])
                .expect("published number is admissible");
            let outcome = program
                .evaluate_prepared(&input)
                .expect("FEEL decimal text");
            let EvaluationOutcome::Value(converted) = outcome else {
                panic!("unexpected FEEL decimal outcome: {outcome:?}");
            };
            out.write_all(converted.as_str().expect("FEEL string").as_bytes())?;
        }
    }
    out.write_all(b"\n")
}
