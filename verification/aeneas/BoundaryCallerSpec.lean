import BoundarySpec

/-!
Required results of the evaluator functions that select the operation for the functions of
`BoundarySpec`:

* `eval::numeric::arithmetic` (`+`, `-`, `*`, `/` with the division kind of the environment)
* `eval::numeric::integer_power_exponent` (the exponent of `**`)
* `eval::builtin_scalar::quantize_target` (the scale argument of the rounding functions)
-/

namespace Feelite.BoundaryCallerSpec

open Aeneas Aeneas.Std
open BoundarySpec
open RestatementView (stored ValidSlots)
open feelite.number (WideSlots)

abbrev Arithmetic := feelite.eval.numeric.Arithmetic

/-- The result required of one `+`, `-` or `*` evaluation reported under `operation`. -/
def ArithmeticAt (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (operation : Str)
    (op : Operation) (a b : Number) : Prop :=
  let q := combined op (value (stored a)) (value (stored b))
  (Storable q → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) q ∧ Canonical (stored n).1) ∧
  (¬ Storable q → run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

/-- The result required of one division reported under `operation`. -/
def DivisionAt (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (operation : Str)
    (a b : Number) (kind : DivisionKind) : Prop :=
  let y := value (stored b)
  let q := value (stored a) / y
  (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
  (y ≠ 0 → kind = .Exact → ¬ Terminating q → NoFiniteQuotientWithSlots run slots span operation) ∧
  (∀ r, y ≠ 0 → Quotient kind q r → Storable r → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) r) ∧
  (∀ r, y ≠ 0 → Quotient kind q r → ¬ Storable r →
    run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

theorem arithmeticTarget_iff :
  ∀ (f : WideSlots → Span → Str → Operation → Number → Number → SlotOutcome Number),
    ArithmeticTarget f ↔
      ∀ slots span operation op a b, ValidSlots slots → ArithmeticAt (f slots span operation op a b) slots span operation op a b := by
  intro f
  rfl

theorem divisionTarget_iff :
  ∀ (f : WideSlots → Span → Str → Array Number 2#usize → DivisionKind → SlotOutcome Number),
    DivisionTarget f ↔
      ∀ slots span operation a b kind, ValidSlots slots → KindValid kind →
        DivisionAt (f slots span operation (Array.make 2#usize [a, b]) kind) slots span operation a b kind := by
  intro f
  rfl

/-- Each operator reports its own symbol; `/` uses the division kind it carries. -/
def OperatorTarget
    (f : WideSlots → Span → Arithmetic → Number → Number → SlotOutcome Number) : Prop :=
  ∀ slots span a b, ValidSlots slots →
    ArithmeticAt (f slots span .Plus a b) slots span (toStr "+") .Add a b ∧
    ArithmeticAt (f slots span .Minus a b) slots span (toStr "-") .Subtract a b ∧
    ArithmeticAt (f slots span .Multiply a b) slots span (toStr "*") .Multiply a b ∧
    ∀ kind, KindValid kind → DivisionAt (f slots span (.Divide kind) a b) slots span (toStr "/") a b kind

/-! ## Exponent of `**` -/

abbrev IntegerExponent := feelite.eval.numeric.IntegerExponent
abbrev PowerDomainError := feelite.eval.numeric.PowerDomainError

/-- Zero, or a nonzero integer of magnitude at most 999999999 with its sign. -/
def ExponentAt (run : Result (core.result.Result IntegerExponent PowerDomainError)) (x : ℚ) :
    Prop :=
  (x = 0 → run = .ok (.Ok .Zero)) ∧
  (∀ k : ℤ, x = k → k ≠ 0 → |k| ≤ 999999999 →
    ∃ magnitude : U32, run = .ok (.Ok (.Nonzero magnitude (decide (k < 0)))) ∧
      (magnitude.val : ℤ) = |k|) ∧
  (∀ k : ℤ, x = k → 999999999 < |k| → run = .ok (.Err .InvalidExponent)) ∧
  ((∀ k : ℤ, x ≠ k) → run = .ok (.Err .InvalidExponent))

def ExponentTarget
    (f : Number → Result (core.result.Result IntegerExponent PowerDomainError)) : Prop :=
  ∀ exponent, ExponentAt (f exponent) (value (stored exponent))

def ExponentExecutionTarget
    (f : Number → Result (core.result.Result IntegerExponent PowerDomainError)) : Prop :=
  ∀ exponent, (RestatementView.IsNarrow exponent ∨ RestatementView.WideReads) →
    ExponentAt (f exponent) (value (stored exponent))

/-! ## Scale of the rounding functions -/

/-- Without a scale argument the target is 0. A scale from -6111 through 6176 gives its
negation. A scale outside that range and an explicit argument without an `i64` value are
rejected. -/
def ScaleTarget (f : Span → Str → Bool → Option I64 → Result (Outcome I64)) : Prop :=
  ∀ span operation explicit scale,
    let run := f span operation explicit scale
    (explicit = false → run = .ok (.Ok 0#i64)) ∧
    (explicit = true → ∀ s : I64, scale = some s → -6111 ≤ s.val → s.val ≤ 6176 →
      ∃ target : I64, run = .ok (.Ok target) ∧ target.val = -s.val) ∧
    (explicit = true → (∀ s : I64, scale = some s → s.val < -6111 ∨ 6176 < s.val) →
      Issued run span operation (toStr "INVALID_ARGUMENT"))

end Feelite.BoundaryCallerSpec
