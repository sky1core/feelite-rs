import BoundaryPowerSpec
import RoundedPowerDriverCallees
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The loop of `eval::operate_binary` that computes `**` for a kernel request, and what it must
return.

Aeneas does not translate `eval::operate_binary`. `pass`, `settle` and `drive` are the loop
written by hand. They call the extracted `PowerOperands::stage_bound`, `eval::wide_work_units`,
`eval::numeric::finish_integer_power` and `PowerPrecision::doubled`. `spend` is `account_data`
with `Evaluation::spend_data` written by hand: the
evaluation state is the units that remain, and the result of `EvaluationContext::is_cancelled` is the
value of `stops` at the stage. The cancellation error and the data limit diagnostic and the
conversion of an `EvaluationFailure` by `?` are not modeled; `Ended` keeps which of them ends
the loop.

`fixed_integer_power_stage` has no body in this model. `KernelStage` states for that
declaration the conclusion of `RoundedPowerExtractedProof.stage_target`, which is proved for
the extraction of the same function from `feelite-decnum`, with rounding and overflow in the
definitions of this file. No theorem connects the two declarations or the two sets of
definitions.
-/

namespace Feelite.RoundedPowerDriver

open Aeneas Aeneas.Std Result ControlFlow
open BoundaryPowerSpec
open PublicClassificationSpec (coefficientValue valueOf)
open RestatementView (ValidSlots StoreValue StoreReturnsAt SelectsNarrow withSlots Run)
open feelite.number (WideSlots)

abbrev PowerWorkspace := feelite.feelite_decnum.rounded_power.PowerWorkspace
abbrev PositiveDecimal := feelite.feelite_decnum.positive_decimal.PositiveDecimal

/-- How the loop ends: with the number of a completed stage, with the failure that
`finish_integer_power` returns, at a stop, or at the data limit. -/
inductive Ended where
  | value (n : Number)
  | failure (f : Failure)
  | stopped
  | limit

/-- `account_data`: zero units are not charged and do not check for a stop. Other units check
for a stop and then leave `remaining - units`, or reach the limit when fewer units remain. -/
def spend (stop : Bool) (remaining units : Usize) : Usize ⊕ Ended :=
  if units = 0#usize then .inl remaining
  else if stop then .inr .stopped
  else
    match Usize.checked_sub remaining units with
    | some left => .inl left
    | none => .inr .limit

abbrev LoopState := ℕ × Usize × PowerPrecision × WideSlots
abbrev DriverResult := Result ((Ended × Usize) × WideSlots)

noncomputable def settleWith (finish : Finish) (span : Span) (operands : PowerOperands)
    (index : ℕ) (precision : PowerPrecision) (left : Usize) (slots : WideSlots) :
    Result (ControlFlow LoopState ((Ended × Usize) × WideSlots)) := do
  let (stage, slots') ← finish slots span operands precision
  match stage with
  | .Ok (.Complete n) => ok (done ((.value n, left), slots'))
  | .Ok .Refine => do
    let next ← feelite.feelite_decnum.rounded_power.PowerPrecision.doubled precision
    ok (cont (index + 1, left, next, slots'))
  | .Err f => ok (done ((.failure f, left), slots'))

noncomputable def passWith (finish : Finish) (stops : ℕ → Bool) (span : Span)
    (operands : PowerOperands) (state : LoopState) :
    Result (ControlFlow LoopState ((Ended × Usize) × WideSlots)) := do
  let (index, remaining, precision, slots) := state
  let (operations, wide) ← feelite.eval.numeric.PowerOperands.stage_bound operands precision
  let blocks ← feelite.eval.wide_work_units wide
  let units ← feelite.core.num.Usize.saturating_mul operations blocks
  match spend (stops index) remaining units with
  | .inr ended => ok (done ((ended, remaining), slots))
  | .inl left => settleWith finish span operands index precision left slots

noncomputable def driveWith (finish : Finish) (slots : WideSlots) (stops : ℕ → Bool)
    (span : Span) (operands : PowerOperands) (remaining : Usize) : DriverResult :=
  loop (passWith finish stops span operands)
    (0, remaining, feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL, slots)

noncomputable abbrev settle := settleWith feelite.eval.numeric.finish_integer_power
noncomputable abbrev pass := passWith feelite.eval.numeric.finish_integer_power
noncomputable abbrev drive := driveWith feelite.eval.numeric.finish_integer_power

inductive BeforeStorage where
  | stage (report : RoundedPower)
  | stopped
  | limit

open feelite.feelite_decnum.rounded_power (PowerWorkspace PowerPrecision.doubled PowerPrecision.INITIAL)

noncomputable def passBeforeStorage (kernel : Stage) (stops : ℕ → Bool) (operands : PowerOperands)
    (state : ℕ × Usize × PowerPrecision) :
    Result (ControlFlow (ℕ × Usize × PowerPrecision) (BeforeStorage × Usize)) := do
  let (index, remaining, precision) := state
  let (operations, wide) ← feelite.eval.numeric.PowerOperands.stage_bound operands precision
  let blocks ← feelite.eval.wide_work_units wide
  let units ← feelite.core.num.Usize.saturating_mul operations blocks
  if units ≠ 0#usize ∧ stops index = true then
    ok (done (.stopped, remaining))
  else
    let left := Usize.checked_sub remaining units
    match left with
    | none => ok (done (.limit, remaining))
    | some left =>
      let workspace ← PowerWorkspace.new precision
      let (report, _) ← kernel operands.base operands.power operands.scale operands.inverse workspace
      match report with
      | .NeedsMorePrecision =>
        let next ← PowerPrecision.doubled precision
        ok (cont (index + 1, left, next))
      | _ => ok (done (.stage report, left))

noncomputable def driveBeforeStorage (kernel : Stage) (stops : ℕ → Bool)
    (operands : PowerOperands) (remaining : Usize) : Result (BeforeStorage × Usize) :=
  loop (passBeforeStorage kernel stops operands)
    (0, remaining, PowerPrecision.INITIAL)

def NoWideStorage (run : Result (BeforeStorage × Usize)) (negative : Bool) : Prop :=
  ∀ c e left, run = .ok (.stage (.Value c e), left) → AllNarrow negative (.Value c e)

/-! ## Rounding and overflow of `**` -/

/-- `r` is `q` rounded half-even to a multiple of `10^-s`. -/
def Rounded (s : ℕ) (q r : ℚ) : Prop :=
  ∃ n : ℤ, (|q * (10 : ℚ) ^ s - (n : ℚ)| < 1 / 2 ∨
      (|q * (10 : ℚ) ^ s - (n : ℚ)| = 1 / 2 ∧ Even n)) ∧ r = (n : ℚ) / (10 : ℚ) ^ s

/-- The magnitude before rounding or the magnitude of the value rounded at `s` is at least
`10^38`. -/
def Overflows (s : ℕ) (q : ℚ) : Prop :=
  (10 : ℚ) ^ 38 ≤ |q| ∨ ∃ r, Rounded s q r ∧ (10 : ℚ) ^ 38 ≤ |r|

/-- The number of decimal digits of a positive coefficient. -/
def width (c : ℕ) : ℕ := Nat.log 10 c + 1

/-! ## Premises -/

/-- What a stage result must be for the exact power `q` at scale `s`: a value is `q` rounded
half-even at the scale and the operation does not overflow, an overflow is an overflow of the
operation, and a request for more precision is not constrained. -/
def Meets (s : ℕ) (q : ℚ) : RoundedPower → Prop
  | .Value c x => ¬ Overflows s q ∧ Rounded s q ((coefficientValue c : ℚ) * (10 : ℚ) ^ x.val)
  | .Overflow => Overflows s q
  | .NeedsMorePrecision => True

/-- The exact power of the magnitude of the base, or its reciprocal. -/
def exactPower (base : PositiveDecimal) (power : U32) (inverse : Bool) : ℚ :=
  if inverse = true then
    (((coefficientValue base.coefficient : ℚ) * (10 : ℚ) ^ base.exponent.val) ^ power.val)⁻¹
  else ((coefficientValue base.coefficient : ℚ) * (10 : ℚ) ^ base.exponent.val) ^ power.val

/-- Premise on the product function `fixed_integer_power_stage`: for a nonzero coefficient, a
positive power, a scale of at most 38 and a workspace of a precision of at least 78 digits, it
returns what the exact power requires, and it returns a value or an overflow when the precision
holds every digit of the exact power of the coefficient without its trailing zeros. -/
def KernelStage : Prop :=
  ∀ (base : PositiveDecimal) (power : U32) (scale : U8) (inverse : Bool)
    (workspace : PowerWorkspace),
    0 < coefficientValue base.coefficient → 0 < power.val → scale.val ≤ 38 →
    78 ≤ workspace.precision.val → 90 * workspace.precision.val ≤ U64.max →
    workspace.storage.val.length = 5 * (workspace.precision.val + 1) →
    ∃ rp rest,
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage base power scale inverse
        workspace = .ok (rp, rest) ∧
      Meets scale.val (exactPower base power inverse) rp ∧
      (∀ c t : ℕ, coefficientValue base.coefficient = c * 10 ^ t → ¬ 10 ∣ c →
        width c * power.val ≤ workspace.precision.val → rp ≠ .NeedsMorePrecision)

/-- Premise on the product function `PowerOperands::stage_bound`: the width is the smaller of
the precision and the digits of the coefficient without its trailing zeros times the power,
and a power of at least 2 has at least four operations. The premise is not derived from
contracts of the `core` operations that the body calls or from a premise on
`coefficient_into_decimal`. -/
def StageBound : Prop :=
  ∀ (operands : PowerOperands) (precision : PowerPrecision) (c t : ℕ),
    coefficientValue operands.base.coefficient = c * 10 ^ t → ¬ 10 ∣ c → 0 < c →
    0 < operands.power.val →
    ∃ operations wide,
      feelite.eval.numeric.PowerOperands.stage_bound operands precision =
        .ok (operations, wide) ∧
      wide.val = min precision.val (width c * operands.power.val) ∧
      (2 ≤ operands.power.val → 4 ≤ operations.val)

/-- Contract of `core` for `usize::saturating_mul`: the product, or `usize::MAX` when the
product exceeds it. -/
def SaturatingMulFor (mul : Usize → Usize → Result Usize) : Prop :=
  ∀ a b : Usize, ∃ r, mul a b = .ok r ∧ r.val = min (a.val * b.val) Usize.max

/-- Contract of `core` for `usize::try_from(u128)`: the same value when it fits. -/
def NarrowFor
    (narrow : U128 → Result (core.result.Result Usize core.num.error.TryFromIntError)) : Prop :=
  ∀ v : U128,
    (v.val ≤ Usize.max → ∃ n : Usize, narrow v = .ok (.Ok n) ∧ n.val = v.val) ∧
    (Usize.max < v.val → ∃ error, narrow v = .ok (.Err error))

/-- The contracts of `core` that the charge of a stage uses. -/
structure CoreUnitsFor (mul : Usize → Usize → Result Usize)
    (narrow : U128 → Result (core.result.Result Usize core.num.error.TryFromIntError)) :
    Prop where
  mul : SaturatingMulFor mul
  narrow : NarrowFor narrow

def CoreUnits : Prop :=
  CoreUnitsFor feelite.core.num.Usize.saturating_mul
    feelite.Usize.Insts.CoreConvertTryFromU128TryFromIntError.try_from

theorem usize_bound {x : ℕ} (h : x ≤ Usize.max) : x < 2 ^ UScalarTy.Usize.numBits := by
  have : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
    simp [Usize.max, Usize.numBits, UScalarTy.numBits]
  have : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.pow_pos (by norm_num)
  omega

theorem core_units_model :
    CoreUnitsFor
      (fun a b => .ok (UScalar.ofNatCore (min (a.val * b.val) Usize.max)
        (usize_bound (Nat.min_le_right _ _))))
      (fun v => if h : v.val ≤ Usize.max then .ok (.Ok (UScalar.ofNatCore v.val (usize_bound h)))
        else .ok (.Err ())) := by
  refine ⟨fun a b => ⟨_, rfl, UScalar.ofNatCore_val_eq _⟩, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨_, dite_eq_left h, UScalar.ofNatCore_val_eq _⟩
  · exact ⟨(), dite_eq_right (by omega)⟩

/-! ## Required result -/

/-- The units that the product computes as the charge of a stage at a precision. -/
def Charged (operands : PowerOperands) (precision units : Usize) : Prop :=
  ∃ operations wide blocks,
    feelite.eval.numeric.PowerOperands.stage_bound operands precision = .ok (operations, wide) ∧
    feelite.eval.wide_work_units wide = .ok blocks ∧
    feelite.core.num.Usize.saturating_mul operations blocks = .ok units

def EndObservation (stops : ℕ → Bool) (span : Span) (operands : PowerOperands)
    (s : ℕ) (q : ℚ) (remaining : Usize) (result : Ended × Usize) : Prop :=
  let (outcome, left) := result
  left.val ≤ remaining.val ∧
    match outcome with
    | .value n => ∃ r, ¬ Overflows s q ∧ Rounded s q r ∧ holdsNumber n r
    | .failure f => Overflows s q ∧
        feelite.eval.numeric.range_overflow span (toStr "**") = .ok f
    | .stopped => ∃ index, stops index = true
    | .limit => ∃ precision units : Usize,
        Charged operands precision units ∧ units.val ≠ 0 ∧ left.val ≤ units.val

def Ends (stops : ℕ → Bool) (span : Span) (operands : PowerOperands) (s : ℕ) (q : ℚ)
    (remaining : Usize) (run : DriverResult) : Prop :=
  (∃ result slots, run = .ok (result, slots) ∧ EndObservation stops span operands s q remaining result) ∨
  (Overflows s q ∧ ∃ left slots, left.val ≤ remaining.val ∧
    run = (do
      let f ← feelite.eval.numeric.range_overflow span (toStr "**")
      .ok ((.failure f, left), slots)))

def DriverReturns (returns : feelite.number.WideNumber → Prop)
    (run : Result (BeforeStorage × Usize)) (negative : Bool) : Prop :=
  ∀ c e left, run = .ok (.stage (.Value c e), left) →
    ∀ v classification,
      feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts c e negative = .ok v →
      feelite.number.decimal_text.classify_number v.coefficient v.exponent = .ok classification →
      SelectsNarrow v ∨ returns ⟨v, classification⟩

def DriveTargets (finish : Finish) (kernel : Stage) : Prop :=
  ∀ slots stops span operands q scale remaining,
    ValidSlots slots → Requests operands q scale → scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    let before := driveBeforeStorage kernel stops operands remaining
    let run := driveWith finish slots stops span operands remaining
    (NoWideStorage before operands.negative ∨ StoreValue) →
    (∀ result out, run = .ok (result, out) →
      ValidSlots out ∧ EndObservation stops span operands scale.val q remaining result) ∧
    (DriverReturns (StoreReturnsAt slots) before operands.negative →
      Ends stops span operands scale.val q remaining run)

def workspace_spec : Prop :=
  ∀ (p : PowerPrecision), 5 * (p.val + 1) ≤ Usize.max →
    ∃ w, PowerWorkspace.new p = .ok w ∧
      w.precision = p ∧ w.storage.val.length = 5 * (p.val + 1)

def DriveTarget : Prop :=
  DriveTargets feelite.eval.numeric.finish_integer_power
    feelite.feelite_decnum.rounded_power.fixed_integer_power_stage

end Feelite.RoundedPowerDriver
