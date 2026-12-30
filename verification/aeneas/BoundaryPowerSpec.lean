import RestatementView
import PublicClassificationSpec
import Mathlib.Algebra.Order.Ring.Abs

/-!
Required results of three evaluator functions around the kernels of `**` and `/`:

* `eval::numeric::prepare_power` (the decisions of `**` that precede the power kernel)
* `eval::numeric::finish_integer_power` (the number built from the result the power kernel reports)
* `eval::numeric::division_kind` (the division kind of the environment mode)
-/

namespace Feelite.RoundedPowerDriver

/-- `r` is `q` rounded half-even to a multiple of `10^-s`. -/
def Rounded (s : ℕ) (q r : ℚ) : Prop :=
  ∃ n : ℤ, (|q * (10 : ℚ) ^ s - (n : ℚ)| < 1 / 2 ∨
      (|q * (10 : ℚ) ^ s - (n : ℚ)| = 1 / 2 ∧ Even n)) ∧ r = (n : ℚ) / (10 : ℚ) ^ s

/-- The magnitude before rounding or the magnitude of the value rounded at `s` is at least
`10^38`. -/
def Overflows (s : ℕ) (q : ℚ) : Prop :=
  (10 : ℚ) ^ 38 ≤ |q| ∨ ∃ r, Rounded s q r ∧ (10 : ℚ) ^ 38 ≤ |r|

end Feelite.RoundedPowerDriver

namespace Feelite.BoundaryPowerSpec

open RestatementView (stored IsNarrow ValidSlots SelectsNarrow StoreReturnsAt StoreValue WideReads withSlots Run)
open feelite.number (WideSlots)
open Aeneas Aeneas.Std
open feelite.eval.numeric (PowerDomainError)
open PublicClassificationSpec (coefficientValue valueOf)

abbrev Span := feelite.diagnostic.Span
abbrev Number := feelite.number.Number
abbrev Failure := feelite.eval.failure.EvaluationFailure
abbrev Outcome (α : Type) := core.result.Result α Failure
abbrev SlotOutcome (α : Type) := Result (Outcome α × WideSlots)
abbrev DivisionKind := feelite.feelite_decnum.fixed_division.CompactDivisionKind

def numberValue (v : RestatementView.StoredValue) : ℚ := valueOf v.1

def holdsNumber (n : Number) (q : ℚ) : Prop :=
  let v := stored n
  numberValue v = q ∧ PublicClassificationSpec.allowedResult (coefficientValue v.1.coefficient) v.1.exponent.val v.2

noncomputable def failedAt {α : Type} (slots : WideSlots) (failure : Result Failure) : SlotOutcome α := do
  let f ← failure
  .ok (.Err f, slots)

abbrev PowerRequest := feelite.eval.numeric.PowerRequest
abbrev PowerOperands := feelite.eval.numeric.PowerOperands
abbrev DecimalScale := feelite.feelite_decnum.DecimalScale
abbrev DivisionMode := feelite.environment.DivisionMode
abbrev PowerStage := feelite.eval.numeric.PowerStage
abbrev PowerPrecision := feelite.feelite_decnum.rounded_power.PowerPrecision
abbrev RoundedPower := feelite.feelite_decnum.rounded_power.RoundedPower

/-! ## Preparing `**` -/

/-- The exact power that a kernel request denotes: `±base^power` or `±base^(-power)`. -/
noncomputable def requested (r : PowerOperands) : ℚ :=
  (if r.negative then -1 else 1) *
    valueOf r.base ^ (if r.inverse then -(r.power.val : ℤ) else (r.power.val : ℤ))

/-- A request with a positive base and an exponent magnitude from 1 through 999999999 that
denotes `q` and carries the scale. -/
def Requests (r : PowerOperands) (q : ℚ) (scale : DecimalScale) : Prop :=
  0 < valueOf r.base ∧ 1 ≤ r.power.val ∧ r.power.val ≤ 999999999 ∧ r.scale = scale ∧
    requested r = q

def DirectValue (n : Number) (q : ℚ) : Prop :=
  ∃ v classification, SelectsNarrow v ∧ IsNarrow n ∧
    feelite.number.decimal_text.classify_number v.coefficient v.exponent = .ok classification ∧
    n = RestatementView.encode (v, classification) ∧
    coefficientValue (stored n).1.coefficient % 10 ≠ 0 ∧ holdsNumber n q

def DirectCompletion (run : SlotOutcome PowerRequest) (slots : WideSlots)
    (span : Span) (s : ℕ) (q : ℚ) : Prop :=
  RoundedPowerDriver.Rounded s q q ∧
    ((RoundedPowerDriver.Overflows s q ∧
      run = failedAt slots (feelite.eval.numeric.range_overflow span (toStr "**"))) ∨
     (¬ RoundedPowerDriver.Overflows s q ∧
      ∃ n, run = .ok (.Ok (.Ready (some n)), slots) ∧ DirectValue n q))

def PowerTarget
    (f : WideSlots → Span → Option Number → Option Number → DecimalScale → SlotOutcome PowerRequest) :
    Prop :=
  ∀ slots span base exponent scale,
    let run := f slots span base exponent scale
    let rejected : PowerDomainError → SlotOutcome PowerRequest := fun error =>
      failedAt slots (feelite.eval.numeric.PowerDomainError.failure error span)
    (exponent = none → run = .ok (.Ok (.Ready none), slots)) ∧
    ∀ e, exponent = some e → (IsNarrow e ∨ WideReads) →
      let y := numberValue (stored e)
      ((∀ k : ℤ, y ≠ k) → run = rejected .InvalidExponent) ∧
      (∀ k : ℤ, y = k → 999999999 < |k| → run = rejected .InvalidExponent) ∧
      ∀ k : ℤ, y = k → |k| ≤ 999999999 →
        (base = none → run = .ok (.Ok (.Ready none), slots)) ∧
        ∀ b, base = some b → (IsNarrow b ∨ WideReads) →
          let x := numberValue (stored b)
          (x = 0 → k = 0 → run = rejected .ZeroZero) ∧
          (x = 0 → k < 0 → run = rejected .ZeroNegative) ∧
          (x = 0 → 0 < k → ∃ n, run = .ok (.Ok (.Ready (some n)), slots) ∧ holdsNumber n 0) ∧
          (x ≠ 0 → k = 0 → ∃ n, run = .ok (.Ok (.Ready (some n)), slots) ∧ holdsNumber n 1) ∧
          (x ≠ 0 → k ≠ 0 → scale.val ≤ 38 →
            (∃ r, run = .ok (.Ok (.Certify r), slots) ∧ Requests r (x ^ k) scale) ∨
            (0 < k ∧ DirectCompletion run slots span scale.val (x ^ k)))

/-! ## After the power kernel -/

open feelite.feelite_decnum (Uint256)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open feelite.feelite_decnum.rounded_power (PowerWorkspace)

abbrev Finish := WideSlots → Span → PowerOperands → PowerPrecision → SlotOutcome PowerStage
abbrev Stage := feelite.feelite_decnum.positive_decimal.PositiveDecimal →
  feelite.feelite_decnum.rounded_power.PowerExponent → DecimalScale → Bool →
  PowerWorkspace → Result (RoundedPower × PowerWorkspace)

def Finished (run : SlotOutcome PowerStage) (slots : WideSlots)
    (span : Span) (negative : Bool) : RoundedPower → Prop
  | .Value coefficient exponent =>
    let q := (if negative then -1 else 1) *
      ((coefficientValue coefficient : ℚ) * (10 : ℚ) ^ exponent.val)
    ∃ n out, run = .ok (.Ok (.Complete n), out) ∧ holdsNumber n q
  | .Overflow =>
    run = (do
      let e ← feelite.eval.numeric.range_overflow span (toStr "**")
      .ok (.Err e, slots))
  | .NeedsMorePrecision => run = .ok (.Ok .Refine, slots)

def AllNarrow (negative : Bool) : RoundedPower → Prop
  | .Value coefficient exponent =>
    ∀ f, FixedExactDecimal.from_parts coefficient exponent negative = .ok f →
      SelectsNarrow f
  | .Overflow | .NeedsMorePrecision => True

def StageReturns (kernel : Stage) (request : PowerOperands)
    (precision : PowerPrecision) (report : RoundedPower) : Prop :=
  ∃ workspace rest,
    PowerWorkspace.new precision = .ok workspace ∧
    kernel request.base request.power request.scale request.inverse workspace = .ok (report, rest)


def FinishTarget (f : Finish) (kernel : Stage) : Prop :=
  ∀ slots span request precision report workspace rest,
    PowerWorkspace.new precision = .ok workspace →
    kernel request.base request.power request.scale request.inverse workspace = .ok (report, rest) →
    let run := f slots span request precision
    match report with
    | .Overflow => Finished run slots span request.negative .Overflow
    | .NeedsMorePrecision => run = .ok (.Ok .Refine, slots)
    | .Value c e =>
      PublicClassificationSpec.I64ToI32Contract → ValidSlots slots →
      ∀ v classification,
        FixedExactDecimal.from_parts c e request.negative = .ok v →
        feelite.number.decimal_text.classify_number v.coefficient v.exponent = .ok classification →
        (¬ SelectsNarrow v → StoreValue) →
        Run (SelectsNarrow v ∨ StoreReturnsAt slots ⟨v, classification⟩) run
          (fun (result, out) =>
            ValidSlots out ∧ (SelectsNarrow v → out = slots) ∧
              ((SelectsNarrow v ∨ StoreValue) → ∃ n, result = .Ok (.Complete n) ∧
              n = RestatementView.encode (v, classification) ∧ holdsNumber n
                ((if request.negative then -1 else 1) *
                  (coefficientValue c : ℚ) * (10 : ℚ) ^ e.val)))

/-! ## Division kind of the environment mode -/

/-- `Div` is exact, `DivRound` rounds half-even at the scale, and `Floor` and `Ceil` round the
quotient to an integer. -/
def KindTarget (f : DivisionMode → DecimalScale → Result DivisionKind) : Prop :=
  ∀ scale, f .Div scale = .ok .Exact ∧ f .DivRound scale = .ok (.HalfEven scale) ∧
    f .Floor scale = .ok .Floor ∧ f .Ceil scale = .ok .Ceil

end Feelite.BoundaryPowerSpec
