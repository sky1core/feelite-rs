import RestatementView
import PublicClassificationSpec
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

/-!
Required results of five evaluator functions that call the exact decimal kernels and build the
returned `Number`:

* `eval::numeric::fixed_stored_operation` (`+`, `-`, `*`)
* `eval::builtin_scalar::fixed_division` (`/`, `div`, floor and ceiling division, `divround`)
* `eval::builtin_scalar::modulo`
* `eval::builtin_scalar::round` (`decimal`, `floor`, `ceiling`, `round up`, `round down`,
  `round half up`, `round half down`)
* `eval::builtin_scalar::parity` (`even`, `odd`)

Every statement is on rational values. `value` is the value of the stored decimal of a `Number`.
The stored representation of a result is not fixed here, except `Canonical` for `+`, `-`, `*`.
`Classified` states that the public-domain field of the result is the classification of its
stored decimal. A failure is specified by the result of the corresponding diagnostic constructor.
-/

namespace Feelite.BoundarySpec

open Aeneas Aeneas.Std
open RestatementView (StoredValue stored ValidSlots)
open feelite.number (WideSlots)
open PublicClassificationSpec (FixedExactDecimal coefficientValue valueOf allowedResult)

abbrev Number := feelite.number.Number
abbrev Failure := feelite.eval.failure.EvaluationFailure
abbrev Span := feelite.diagnostic.Span
abbrev Outcome (T : Type) := core.result.Result T Failure
abbrev SlotOutcome (α : Type) := Result (Outcome α × WideSlots)
abbrev Operation := feelite.feelite_decnum.fixed_exact.normalized.FixedExactOperation
abbrev DivisionKind := feelite.feelite_decnum.fixed_division.CompactDivisionKind
abbrev RoundingMode := feelite.feelite_decnum.quantize.RoundingMode

def value (v : StoredValue) : ℚ := valueOf v.1

/-- Some coefficient below 2^256 and some signed 64-bit exponent represent `q`. -/
def Storable (q : ℚ) : Prop :=
  ∃ c e : Int, c.natAbs < 2 ^ 256 ∧ -(2 ^ 63 : Int) ≤ e ∧ e < 2 ^ 63 ∧
    (c : ℚ) * (10 : ℚ) ^ e = q

/-- Some coefficient below 2^256 represents `q` with some exponent. -/
def CoefficientFits (q : ℚ) : Prop := ∃ c : ℕ, c < 2 ^ 256 ∧ ∃ e : ℤ, |q| = c * 10 ^ e

def Classified (v : StoredValue) : Prop :=
  allowedResult (coefficientValue v.1.coefficient) v.1.exponent.val v.2

def Holds (v : StoredValue) (q : ℚ) : Prop := value v = q ∧ Classified v

/-- The evaluation returns the failure that the diagnostic constructor returns. -/
noncomputable def failed {T : Type} (failure : Result Failure) : Result (Outcome T) := do
  let built ← failure
  .ok (.Err built)

/-- The failure that `issue` returns for the span, the operation and the code. No requirement
fixes the message, so it is left open. -/
def Issued {T : Type} (run : Result (Outcome T)) (span : Span) (operation code : Str) : Prop :=
  ∃ message, run = failed (feelite.eval.builtin_scalar.issue span operation code message)

/-- Codes that the specification gives to other failures: `RESOURCE_LIMIT` to an exceeded limit
and `SUBSET_UNSUPPORTED` to a rejected Subset form. -/
def OtherFailure (code : Str) : Prop :=
  code = toStr "RESOURCE_LIMIT" ∨ code = toStr "SUBSET_UNSUPPORTED"

/-- The failure of `issue` for a zero divisor. No requirement names its code or its message. The
code is none of the codes of other failures, and it is not `NUMBER_OVERFLOW`, which the
specification gives to a nonzero result outside the representable range. -/
def ZeroDivisor {T : Type} (run : Result (Outcome T)) (span : Span) (operation : Str) : Prop :=
  ∃ code, code ≠ toStr "NUMBER_OVERFLOW" ∧ ¬ OtherFailure code ∧ Issued run span operation code

/-- The failure of `issue` for an exact quotient that is not a finite decimal. No requirement
names its code or its message, and the specification does not settle whether `NUMBER_OVERFLOW`
applies. The code is none of the codes of other failures. -/
def NoFiniteQuotient {T : Type} (run : Result (Outcome T)) (span : Span) (operation : Str) :
    Prop :=
  ∃ code, ¬ OtherFailure code ∧ Issued run span operation code

/-! ## `+`, `-`, `*` -/

def combined (op : Operation) (x y : ℚ) : ℚ :=
  match op with
  | .Add => x + y
  | .Subtract => x - y
  | .Multiply => x * y

structure Canonical (stored : FixedExactDecimal) : Prop where
  zero : coefficientValue stored.coefficient = 0 →
    stored.exponent.val = 0 ∧ stored.negative = false
  reduced : coefficientValue stored.coefficient ≠ 0 → stored.exponent.val ≠ 2 ^ 63 - 1 →
    ¬ (10 : Nat) ∣ coefficientValue stored.coefficient

def HoldsCanonical (n : Number) (q : ℚ) (canon : FixedExactDecimal → Prop) : Prop :=
  Holds (stored n) q ∧ canon (stored n).1

noncomputable def failedWithSlots {T : Type} (slots : WideSlots) (failure : Result Failure) :
    SlotOutcome T := do
  let built ← failure
  .ok (.Err built, slots)

def ZeroDivisorWithSlots {T : Type} (run : SlotOutcome T) (slots : WideSlots)
    (span : Span) (operation : Str) : Prop :=
  ∃ code, code ≠ toStr "NUMBER_OVERFLOW" ∧ ¬ OtherFailure code ∧
    ∃ message, run = failedWithSlots slots (feelite.eval.builtin_scalar.issue span operation code message)

def NoFiniteQuotientWithSlots {T : Type} (run : SlotOutcome T) (slots : WideSlots)
    (span : Span) (operation : Str) : Prop :=
  ∃ code, ¬ OtherFailure code ∧
    ∃ message, run = failedWithSlots slots (feelite.eval.builtin_scalar.issue span operation code message)

def ArithmeticTarget
    (f : WideSlots → Span → Str → Operation → Number → Number → SlotOutcome Number) : Prop :=
  ∀ slots span operation op a b, ValidSlots slots →
    let q := combined op (value (stored a)) (value (stored b))
    (Storable q → ∃ n out, f slots span operation op a b = .ok (.Ok n, out) ∧ ValidSlots out ∧
      Holds (stored n) q ∧ Canonical (stored n).1) ∧
    (¬ Storable q →
      f slots span operation op a b = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

/-! ## Division -/

def Terminating (q : ℚ) : Prop := ∃ c : ℕ, ∃ e : ℤ, |q| = c * 10 ^ e

def HalfEvenNearest (x : ℚ) (n : ℤ) : Prop :=
  |x - n| < 1 / 2 ∨ (|x - n| = 1 / 2 ∧ Even n)

/-- `Quotient kind q r`: `r` is the result that `kind` requires for the exact quotient `q`. -/
def Quotient : DivisionKind → ℚ → ℚ → Prop
  | .Exact, q, r => Terminating q ∧ r = q
  | .Floor, q, r => r = (⌊q⌋ : ℚ)
  | .Ceil, q, r => r = (⌈q⌉ : ℚ)
  | .HalfEven s, q, r => ∃ n : ℤ, HalfEvenNearest (q * 10 ^ s.val) n ∧ r = n / 10 ^ s.val

/-- The model type of a rounding scale is `U8`; the Rust type admits 0 to 38 only. -/
def KindValid : DivisionKind → Prop
  | .HalfEven s => s.val ≤ 38
  | _ => True

def DivisionTarget
    (f : WideSlots → Span → Str → Array Number 2#usize → DivisionKind → SlotOutcome Number) : Prop :=
  ∀ slots span operation a b kind, ValidSlots slots → KindValid kind →
    let y := value (stored b)
    let q := value (stored a) / y
    let run := f slots span operation (Array.make 2#usize [a, b]) kind
    (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
    (y ≠ 0 → kind = .Exact → ¬ Terminating q → NoFiniteQuotientWithSlots run slots span operation) ∧
    (∀ r, y ≠ 0 → Quotient kind q r → Storable r → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) r) ∧
    (∀ r, y ≠ 0 → Quotient kind q r → ¬ Storable r →
      run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

/-! ## Modulo -/

def remainder (x y : ℚ) : ℚ := x - y * ⌊x / y⌋

def ModuloTarget (f : WideSlots → Span → Str → Number → Number → SlotOutcome Number) : Prop :=
  ∀ slots span operation a b, ValidSlots slots →
    let y := value (stored b)
    let r := remainder (value (stored a)) y
    let run := f slots span operation a b
    (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
    (y ≠ 0 → CoefficientFits r → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) r) ∧
    (y ≠ 0 → ¬ CoefficientFits r →
      run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

/-! ## Rounding to a multiple of a power of ten -/

def OnGrid (q r : ℚ) : Prop := ∃ k : ℤ, r = k * q

def Between (a b c : ℚ) : Prop := min a c ≤ b ∧ b ≤ max a c

def Nearest (q x r : ℚ) : Prop := OnGrid q r ∧ ∀ g, OnGrid q g → |x - r| ≤ |x - g|

/-- `RoundsTo mode q x r`: `r` is `x` rounded to a multiple of `q` in `mode`. -/
def RoundsTo : RoundingMode → ℚ → ℚ → ℚ → Prop
  | .Floor, q, x, r => OnGrid q r ∧ r ≤ x ∧ ∀ g, OnGrid q g → g ≤ x → g ≤ r
  | .Ceil, q, x, r => OnGrid q r ∧ x ≤ r ∧ ∀ g, OnGrid q g → x ≤ g → r ≤ g
  | .TowardZero, q, x, r =>
      OnGrid q r ∧ Between 0 r x ∧ ∀ g, OnGrid q g → Between 0 g x → |g| ≤ |r|
  | .AwayFromZero, q, x, r =>
      OnGrid q r ∧ Between 0 x r ∧ ∀ g, OnGrid q g → Between 0 x g → |r| ≤ |g|
  | .HalfUp, q, x, r => Nearest q x r ∧ ∀ g, Nearest q x g → g ≠ r → |g| < |r|
  | .HalfDown, q, x, r => Nearest q x r ∧ ∀ g, Nearest q x g → g ≠ r → |r| < |g|
  | .HalfEven, q, x, r => Nearest q x r ∧ ∀ g, Nearest q x g → g ≠ r → ∃ k : ℤ, r = (2 * k) * q

/-- `target` is the negated scale; the caller admits scales from -6111 to 6176. -/
def RoundTarget (f : WideSlots → Span → Str → RoundingMode → Number → I64 → SlotOutcome Number) : Prop :=
  ∀ slots span operation mode input target, ValidSlots slots → -6176 ≤ target.val → target.val ≤ 6111 →
    ∃ n out, f slots span operation mode input target = .ok (.Ok n, out) ∧ ValidSlots out ∧
      RoundsTo mode ((10 : ℚ) ^ target.val) (value (stored input)) (value (stored n)) ∧ Classified (stored n)

/-! ## Parity -/

def ParityTarget (f : Span → feelite.eval.builtin_scalar.ParityTest → Str → Number → Result (Outcome Bool)) : Prop :=
  ∀ span test operation input,
    let odd := match test with | .Odd => true | .Even => false
    let x := value (stored input)
    let run := f span test operation input
    (∀ k : ℤ, x = k → Even k → run = .ok (.Ok (!odd))) ∧
    (∀ k : ℤ, x = k → Odd k → run = .ok (.Ok odd)) ∧
    ((∀ k : ℤ, x ≠ k) → Issued run span operation (toStr "INVALID_ARGUMENT"))

end Feelite.BoundarySpec
