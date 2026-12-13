# feelite

A Rust implementation of a subset of the FEEL expression language from
DMN 1.6. feelite compiles FEEL expressions into reusable programs and
evaluates them against declared inputs with bounded resource use.

## Usage

```rust
use feelite::{Environment, EvaluationOutcome, Value};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let env = Environment::new(["price"])?;
    let program = env.compile("if price > 10 then [price, 10] else []")?;
    let input = env.prepare_input([("price", Value::from(15))])?;
    assert!(matches!(
        program.evaluate_prepared(&input)?,
        EvaluationOutcome::Value(value) if value.as_list().is_some_and(|items| items.len() == 2)
    ));
    Ok(())
}
```

`Program::evaluate` and `Program::evaluate_prepared` return an
`EvaluationOutcome` (a value, null with an error, a value with warnings, or
an invalid result), or a `RuntimeFailure` such as a resource limit,
cancellation, a deadline or a host callback failure. `evaluate_value` and
`evaluate_prepared_value` return only the value.

## Numbers

- Input and output numbers have at most 38 significant digits, 38 integer
  digits and 38 fractional digits. Numeric text input is at most 41 bytes,
  including sign and decimal point.
- Output uses plain decimal notation without an exponent. Trailing zeros
  that only affect display are not kept.
- `/` is exact division by default: `1 / 8` is `0.125`, and `1 / 3` is an
  error. `Environment::from_declarations_with_division` selects
  `DivisionMode::DivRound`, `Floor` or `Ceil` instead. The `div` and
  `divround` functions keep their own semantics.
- `sqrt`, `log`, `exp` and `stddev` have GENERAL accuracy. With rounding
  scale s (0 to 38, default 19, set by
  `Environment::from_declarations_with_automatic_rounding_scale`), the result
  is a multiple of 10^-s within two such units of the exact value and never
  of the opposite sign. An exact value that is a finite decimal is returned
  rounded half-even at scale s. When no multiple within one unit of the
  exact value fits the limits above, the result may be an error. `exp` is an
  error whenever its exact value, rounded half-even at scale s, is 10^38 or
  larger.
- A result that does not fit is reported as an error, not rounded to fit.

## Building and testing

```sh
cargo test --locked --offline
```

`FEEL_GATE_OUT="$(mktemp -d)" make gate` also runs the Verus and Kani proofs
and independent specification/Unicode checks. It needs Python 3, `make`, and the Verus and Kani
versions in `verification/tool-versions.env` (`verus` on `PATH` or `VERUS`
set, `kani` on `PATH` or `KANI` set, and `cargo kani`). Outside a Git checkout, set `FEEL_TRACKED_FILES` to
the absolute path of a `git ls-files -z` list of the source tree.

Longer checks are opt-in: the `#[ignore]` tests
(`cargo test --locked --offline --release -- --ignored`) and the Kani
harnesses under `cfg(extended_numeric_checks)`,
`cfg(extended_decimal_checks)` and `cfg(extended_multiplication_checks)`.
With the cfg and its `--check-cfg` declaration in `RUSTFLAGS`, run one
harness at a time with `sh verification/kani-suite.sh --harness <name>` for
`feelite-decnum` or `cargo kani -p feelite --lib -Z stubbing --harness <name>`
for `feelite`. Some of these harnesses run for hours or exhaust memory
without producing a result.

## License

Apache-2.0. Third-party notices are in `NOTICE` and `LICENSES/`.
