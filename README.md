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

Compile the program and prepare its input with the same environment.
Names must be in Unicode NFC and match exactly, including case.
Three functions decide whether a string can be used as a name before it is
passed in: `is_identifier` for a key of a context value, `is_field_name` for a
field of a context shape, and `is_declarable_name` for a declared input, a host
function or one of its parameters. A keyword such as `if` is an identifier but
not a field name, and a builtin name such as `sum` is a field name but cannot
be declared. `item` is an ordinary declaration name.
A filter such as `employees[dept = 20]` reads `dept` from each row before
consulting outer definitions. Implicit `item` reads the row's `item` key
when present and the whole row otherwise.
A context key, function parameter or loop variable cannot take the name of a
function that is visible there. A function defined in an expression cannot take
the name of a declared input. Both are compile errors. A key that is repeated in
one context is an evaluation error.
`evaluate` and `evaluate_prepared` return an `EvaluationOutcome` with the
value or diagnostics. Use these methods to keep warnings. `evaluate_value` and
`evaluate_prepared_value` return a value on success. They distinguish FEEL
errors (`ValueEvaluationError::Diagnostic`) from runtime failures
(`ValueEvaluationError::Runtime`).

To evaluate a program many times, change single values of the prepared input
with `PreparedInput::set` and keep the registers, which hold operands and
intermediate results, allocated between evaluations with an `Evaluator`:

```rust
use feelite::{Environment, EvaluationContext, Evaluator, Value};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let env = Environment::new(["price", "limit"])?;
    let program = env.compile("price > limit")?;
    let mut input = env.prepare_input([("limit", Value::from(10))])?;
    let context = EvaluationContext::new();
    let mut evaluator = Evaluator::new();
    for price in [5, 15] {
        input.set("price", Value::from(price))?;
        println!("{:?}", evaluator.evaluate(&program, Some(&input), &context)?);
    }
    Ok(())
}
```

`set` keeps the values of the other names, and an error leaves the input
unchanged.

To restrict what an expression may contain, parse it first, check the
read-only expression, and compile the same parsed expression:

```rust
use feelite::{CalledFunction, CompileOptions, Environment, Expression, ExpressionKind};

fn allowed(expression: Expression<'_>) -> bool {
    match expression.kind() {
        ExpressionKind::Number(_) | ExpressionKind::Input(_) => true,
        ExpressionKind::Binary { left, right, .. } => allowed(left) && allowed(right),
        ExpressionKind::Call(call) => {
            call.function() == CalledFunction::Builtin("abs")
                && call.arguments().all(|argument| allowed(argument.value))
        }
        _ => false,
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let env = Environment::new(["price"])?;
    let parsed = env.parse(b"abs(price) + 1", CompileOptions::default())?;
    assert!(allowed(parsed.expression()));
    let program = parsed.compile();
    assert_eq!(program.source(), "abs(price) + 1");
    Ok(())
}
```

`expression` exposes every parsed expression's kind and children. Use
`ListLiteral::items` and `ContextLiteral::entries` to inspect literals in source order.
`ExpressionKind::RowName` exposes a name that can read a filter row and its
optional outer binding.

For cancellation, call
`program.evaluate_with_context(Some(&input), &context)`. Use `None` for a
program without prepared input. `EvaluationContext::cancellable()` returns
a context and a cancellation signal. Evaluation returns
`RuntimeFailure::Cancelled` when it observes that the signal is set. Set evaluation memory, steps, and data throughput with
`Environment::with_evaluation_limits`. The defaults are 256 MiB, 100,000,000
steps, and 104,857,600 data units. Values have a nesting limit of 512 and can
contain any number of items or bytes. JSON encoding takes an output byte cap.

A host function returns `HostCallReport::Success { value, warnings }` or
`HostCallReport::Failure { warnings, error }` inside `Ok`. A callback that
returns `Err` causes a runtime failure.

## Numbers

- Input and output numbers have at most 38 significant digits, 38 integer
  digits and 38 fractional digits. Output uses plain decimal notation
  without an exponent or trailing fractional zeros.
- Numeric input text is limited to 41 bytes, including any decimal point.
  In FEEL source, this limit applies to the unsigned number token. The
  minus sign is a separate operator. In strings passed to `number`, host
  input and both JSON formats, a sign counts toward the limit. The integer
  and fractional parts can each contain at most 38 written digits,
  including leading and trailing zeros.
- Intermediate results have separate 76-digit limits on significant,
  integer and fractional digits. An operation can overflow before a
  later operation reduces the magnitude.
- A `for` range `a..b` requires integers with `a <= b` and absolute
  values below `10^18`. Larger numbers can still be used in arithmetic.
- By default, `/` requires exact division. `1 / 8` gives `0.125` and
  `1 / 3` produces an error. Use `Environment::from_declarations_with_division`
  to select `DivisionMode::DivRound`, `Floor` or `Ceil`. The functions
  `div` and `divround` keep their own semantics.
- The automatic rounding scale s defaults to 19. Set it from 0 to 38
  with `Environment::from_declarations_with_automatic_rounding_scale`.
  The rounding unit is `10^(-s)`. If the exact value falls between units,
  the rounded or approximate result must have magnitude below `10^(76-s)`.
- `**` requires an integer exponent from -999999999 to 999999999 and
  rounds half-even at scale s.
  Both `**` and `exp` overflow if the magnitude is at least `10^38`
  before or after half-even rounding at scale s.
- For `sqrt`, `log`, `exp` and `stddev`, an exact finite decimal result
  rounds half-even at scale s. Otherwise the result is a multiple of the
  rounding unit within two units of the exact value and cannot have the
  opposite sign. If some eligible results exceed the limits, a range
  error is possible.

## Building and testing

From the workspace root, fetch the locked dependencies once. The tests
can then run offline.

```sh
cargo fetch --locked
cargo test --locked --offline
```

`FEEL_GATE_OUT="$(mktemp -d)" make gate` also runs the Verus and Kani proofs
and independent arithmetic, expression and Unicode checks. Install Python 3,
Make, the tools in `verification/tool-versions.env` and the Rust nightly
used by Kani (`rustup toolchain install nightly-2026-08-21 --profile minimal`).
Make `verus` and `kani` available on `PATH` or set `VERUS` and `KANI`.
The gate also uses `cargo kani`. Outside a Git checkout, set
`FEEL_TRACKED_FILES` to the absolute path of a `git ls-files -z` list
of the source tree.

The ignored tests take longer:
`cargo test --locked --offline --release -- --ignored`.

The gate does not run the Kani harnesses under
`cfg(extended_multiplication_checks)`, `cfg(extended_decimal_checks)` and
`cfg(extended_numeric_checks)`. Run them one at a time. Some take hours or
give no result. For example, in `feelite-decnum` and in `feelite`:

```sh
RUSTFLAGS='--check-cfg=cfg(extended_multiplication_checks) --cfg extended_multiplication_checks' \
  sh verification/kani-suite.sh --harness multiply_words_2_2
RUSTFLAGS='--check-cfg=cfg(extended_numeric_checks) --cfg extended_numeric_checks -Zcrate-attr=recursion_limit="256"' \
  cargo kani -p feelite --lib -Z stubbing --harness admit_public_nonzero
```

## Proofs

Lean proves properties of models that Charon and Aeneas extract from the
Rust source. The proved results cover numeric comparison, exact addition,
subtraction and multiplication, the division modes, modulo, rounding, sign
and parity, integer projection, number construction, the public range check
and decimal text. For `**`, `sqrt`, `exp`, `log`, `sum`, `product`, `mean`,
`median`, `stddev`, `min`, `max` and `mode` they cover the numeric kernels and
selected evaluation paths. The
[operation table](verification/aeneas/operation-chain-status.tsv) lists the
Rust functions covered for each operation, and
[operation-chains.tsv](verification/aeneas/operation-chains.tsv) names the
theorems.

The proofs trust the Charon and Aeneas translation, the Lean kernel and the
[documented behavior of the standard-library functions they use](verification/aeneas/trusted-library-contracts.tsv).
They assume that memory allocation succeeds and that `Arc::clone` returns.
The `unchecked-*.tsv` files in [verification/aeneas](verification/aeneas/)
list the other steps that no tool checks: edits to the translation, joins
between models, links to call sites and remaining premises. An entry applies
to the results it names and to every result that uses one of them. No tool
checks that the Kani, Verus, test and script evidence cited there matches the
Lean premises.

Parsing, lowering and evaluation in general, cancellation, resource limits
and some 32-bit cases are not proved.

With Git, Make, curl, tar, zstd, a C compiler, Python 3.10 or later and rustup
installed and 20 GB of free disk space, run these commands from the workspace
root. They install the pinned tools, extract the models and check the proofs:

```sh
TOOLS="$(mktemp -d)"
verification/aeneas/install-tools.sh "$TOOLS"
make lean-proofs TOOLS="$TOOLS" OUT="$(mktemp -d)" STORE="$(mktemp -d)" JOBS=4
```

## License

Apache-2.0. Third-party notices are in `NOTICE` and `LICENSES/`.
