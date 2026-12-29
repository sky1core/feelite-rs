import RoundedPowerDriverSpec

namespace Feelite.PowerOperation

open Aeneas Aeneas.Std Result
open feelite.eval.numeric (PowerDomainError)
open BoundaryPowerSpec
open RoundedPowerDriver (drive driveWith DriverResult Ends EndObservation NoWideStorage driveBeforeStorage DriverReturns DriveTargets)
open RestatementView (stored IsNarrow ValidSlots WideReads StoreValue StoreReturns StoreReturnsAt withSlots)
open feelite.number (WideSlots)

inductive Ended where
  | value (v : Option Number)
  | failure (f : Failure)
  | stopped
  | limit

def ended : RoundedPowerDriver.Ended → Ended
  | .value n => .value (some n)
  | .failure f => .failure f
  | .stopped => .stopped
  | .limit => .limit

def lifted (loop : Result ((RoundedPowerDriver.Ended × Usize) × WideSlots)) : Result ((Ended × Usize) × WideSlots) := do
  let ((e, left), slots) ← loop
  ok ((ended e, left), slots)

noncomputable def operateWith (finish : Finish) (slots : WideSlots) (stops : ℕ → Bool) (span : Span) (base exponent : Option Number)
    (scale : DecimalScale) (remaining : Usize) : Result ((Ended × Usize) × WideSlots) := do
  let request ← feelite.eval.numeric.prepare_power span base exponent scale
  match request with
  | .Err f => ok ((.failure f, remaining), slots)
  | .Ok (.Ready v) => ok ((.value v, remaining), slots)
  | .Ok (.Certify operands) => lifted (driveWith finish slots stops span operands remaining)

noncomputable abbrev operate := operateWith feelite.eval.numeric.finish_integer_power

def OperationCases (finish : Finish) (read : Number → Prop)
    (certified : WideSlots → (ℕ → Bool) → Span → PowerOperands → ℕ → ℚ → Usize → Prop) :
    Prop :=
  ∀ slots stops span base exponent scale remaining,
    scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    let run := operateWith finish slots stops span base exponent scale remaining
    let rejected := fun error => feelite.eval.numeric.PowerDomainError.failure error span
    let reject := fun error => run = (do
      let f ← rejected error
      .ok ((.failure f, remaining), slots))
    (exponent = none → run = .ok ((.value none, remaining), slots)) ∧
    ∀ e, exponent = some e → read e →
      let y := numberValue (stored e)
      ((∀ k : ℤ, y ≠ k) → reject .InvalidExponent) ∧
      (∀ k : ℤ, y = k → 999999999 < |k| → reject .InvalidExponent) ∧
      ∀ k : ℤ, y = k → |k| ≤ 999999999 →
        (base = none → run = .ok ((.value none, remaining), slots)) ∧
        ∀ b, base = some b → read b →
          let x := numberValue (stored b)
          (x = 0 → k = 0 → reject .ZeroZero) ∧
          (x = 0 → k < 0 → reject .ZeroNegative) ∧
          (x = 0 → 0 < k → ∃ n, run = .ok ((.value (some n), remaining), slots) ∧ holdsNumber n 0) ∧
          (x ≠ 0 → k = 0 → ∃ n, run = .ok ((.value (some n), remaining), slots) ∧ holdsNumber n 1) ∧
          (x ≠ 0 → k ≠ 0 → ∃ operands, Requests operands (x ^ k) scale ∧
            run = lifted (driveWith finish slots stops span operands remaining) ∧
            (ValidSlots slots → certified slots stops span operands scale.val (x ^ k) remaining))


def OperationTargets (finish : Finish) : Prop :=
  OperationCases finish (fun _ => True) (fun slots stops span operands s q remaining =>
    Ends stops span operands s q remaining (driveWith finish slots stops span operands remaining))


def OperationExecutionTarget (finish : Finish) (kernel : Stage) : Prop :=
  OperationCases finish (fun n => IsNarrow n ∨ WideReads)
    (fun slots stops span operands s q remaining =>
    let before := driveBeforeStorage kernel stops operands remaining
    let run := driveWith finish slots stops span operands remaining
    (NoWideStorage before operands.negative ∨ StoreValue) →
    (∀ r out, run = .ok (r, out) →
      ValidSlots out ∧ EndObservation stops span operands s q remaining r) ∧
    (DriverReturns (StoreReturnsAt slots) before operands.negative → Ends stops span operands s q remaining run))

def OperationTarget : Prop :=
  OperationTargets feelite.eval.numeric.finish_integer_power

def operation_execution_to_target (finish : Finish) (kernel : Stage) : Prop :=
  StoreValue → WideReads → StoreReturns → OperationExecutionTarget finish kernel → OperationTargets finish

theorem execution_of_prepare_and_drive {finish : Finish} {kernel : Stage}
    (prepared : PowerTarget feelite.eval.numeric.prepare_power)
    (drives : DriveTargets finish kernel) : OperationExecutionTarget finish kernel := by
  intro slots stops span base exponent scale remaining hs hr
  dsimp only
  have rejected (error : PowerDomainError)
      (run : feelite.eval.numeric.prepare_power span base exponent scale = (do
        let f ← feelite.eval.numeric.PowerDomainError.failure error span
        .ok (.Err f))) :
      operateWith finish slots stops span base exponent scale remaining = (do
        let f ← feelite.eval.numeric.PowerDomainError.failure error span
        .ok ((.failure f, remaining), slots)) := by
    rw [operateWith, run]
    simp only [Std.bind_assoc, Std.bind_ok]
  have ready (v : Option Number)
      (run : feelite.eval.numeric.prepare_power span base exponent scale = .ok (.Ok (.Ready v))) :
      operateWith finish slots stops span base exponent scale remaining =
        .ok ((.value v, remaining), slots) := by
    simp only [operateWith, run, Std.bind_ok]
  obtain ⟨noExponent, exponentCases⟩ := prepared span base exponent scale
  refine ⟨fun hx => ready none (noExponent hx), fun e he hread => ?_⟩
  obtain ⟨fractional, tooLarge, validExponent⟩ := exponentCases e he hread
  refine ⟨fun h => rejected _ (fractional h), fun k eq big => rejected _ (tooLarge k eq big),
    fun k eq small => ?_⟩
  obtain ⟨noBase, baseCases⟩ := validExponent k eq small
  refine ⟨fun hx => ready none (noBase hx), fun b hb bread => ?_⟩
  obtain ⟨zz, zn, zp, one, request⟩ := baseCases b hb bread
  refine ⟨fun hz hk => rejected _ (zz hz hk), fun hz hk => rejected _ (zn hz hk),
    fun hz hk => ?_, fun hz hk => ?_, fun hz hk => ?_⟩
  · obtain ⟨n, run, holds⟩ := zp hz hk
    exact ⟨n, ready _ run, holds⟩
  · obtain ⟨n, run, holds⟩ := one hz hk
    exact ⟨n, ready _ run, holds⟩
  · obtain ⟨operands, run, requests⟩ := request hz hk
    refine ⟨operands, requests, ?_, fun valid => drives slots stops span operands _ scale remaining valid requests hs hr⟩
    simp only [operateWith, run, Std.bind_ok]

theorem target_of_execution (finish : Finish) (kernel : Stage) :
    operation_execution_to_target finish kernel := by
  intro content read returns execution slots stops span base exponent scale remaining hs hr
  obtain ⟨none, exponentCases⟩ := execution slots stops span base exponent scale remaining hs hr
  refine ⟨none, fun e he _ => ?_⟩
  obtain ⟨fractional, tooLarge, validExponent⟩ := exponentCases e he (Or.inr read)
  refine ⟨fractional, tooLarge, fun k eq small => ?_⟩
  obtain ⟨noBase, baseCases⟩ := validExponent k eq small
  refine ⟨noBase, fun b hb _ => ?_⟩
  obtain ⟨zz, zn, zp, one, request⟩ := baseCases b hb (Or.inr read)
  refine ⟨zz, zn, zp, one, fun hz hk => ?_⟩
  obtain ⟨operands, requests, run, certified⟩ := request hz hk
  refine ⟨operands, requests, run, fun valid => (certified valid (Or.inr content)).2 ?_⟩
  intro c e left returned v classification parts classified
  exact Or.inr ⟨returns.2 _, fun _ => returns.1 _⟩

def NullInputs (base exponent : Option Number) : Prop :=
  exponent = none ∨ ∃ (e : Number) (v : RestatementView.StoredValue) (k : ℤ), base = none ∧ exponent = some e ∧ RestatementView.stored e = v ∧
    numberValue v = k ∧ |k| ≤ 999999999

def Settled : Ended → Prop
  | .stopped | .limit => False
  | _ => True

def OptionReads (a : Option Number) (q : Option ℚ) : Prop :=
  a.map (fun n => numberValue (stored n)) = q

def SameOptionValue (a b : Option Number) : Prop :=
  a.map (fun n => numberValue (stored n)) = b.map (fun n => numberValue (stored n))

end Feelite.PowerOperation
