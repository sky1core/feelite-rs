import LinkedPowerCalls
import RoundedPowerComposition
import RoundedPowerStageBoundProof
import RoundedPowerWriterContractBridge
import BoundaryPowerProof
import DecimalPower

namespace Feelite.LinkedPower

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open PublicClassificationSpec (coefficientValue)
open RestatementView (stored ValidSlots IsNarrow WideReads StoreValue)
open feelite.number (WideSlots)
open feelite.eval.numeric (IntegerExponent)
open RoundedPowerDriver (StageBound CoreUnits NoWideStorage driveBeforeStorage)
open PowerOperation (SameOptionValue)
open DecimalStorage (Fits)
open private Feelite.PowerOperation.returned_after_stage Feelite.PowerOperation.returned_narrow_from_fixed from RoundedPowerOperationCoherence
open private nonzero nonzero_spec from BoundaryExponentProof
open private unsigned magnitude_eq rejected_eq from BoundaryPowerProof
open BoundaryCallerPremises BoundaryPowerPremises feelite.Feelite
open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)
open RoundedPowerKernelBridge (base buffer report)

theorem kernel (p : RoundedPowerComposition.Premises)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) :
    KernelStage := by
  intro b n s inv w hb hn hs hp hcol hmem
  obtain ⟨outcome, rest, call, meets, final⟩ :=
    RoundedPowerComposition.stage p gap (base b) n s inv (buffer w) ⟨hb, hn, hs, hp, hcol, hmem⟩
  refine ⟨report outcome, PowerStageLink.workspace rest,
    PowerStageLink.stage_ok b n s inv w outcome rest call, ?_, ?_⟩
  · rw [RoundedPowerStageHalfEven.meets_iff] at meets
    cases outcome <;> exact meets
  · intro c t split canonical room refineAgain
    apply final c t split canonical room
    cases outcome <;> simp_all [report]

private theorem returned_magnitude (exponents : ExponentContracts) {e : Number} {p : U32} {inv : Bool}
    (returned : feelite.eval.numeric.integer_power_exponent e = .ok (.Ok (.Nonzero p inv))) :
    1 ≤ p.val ∧ p.val ≤ 999999999 := by
  unfold feelite.eval.numeric.integer_power_exponent at returned
  obtain ⟨_, _, next⟩ := NumberStorageProof.bind_returned returned
  obtain ⟨fixed, _, next⟩ := NumberStorageProof.bind_returned next
  cases fixed with
  | Fractional => cases Result.ok_injective next
  | Range => cases Result.ok_injective next
  | Integer v =>
    change (match v with
      | 0#iscalar => Result.ok (core.result.Result.Ok IntegerExponent.Zero)
      | _ => nonzero v) = .ok (.Ok (.Nonzero p inv)) at next
    split at next
    · cases Result.ok_injective next
    · change nonzero v = .ok (.Ok (.Nonzero p inv)) at next
      have spec := nonzero_spec exponents v
      by_cases enough : 1 ≤ v.val.natAbs ∧ v.val.natAbs ≤ 999999999
      · obtain ⟨m, ran, value⟩ := spec.1 enough
        cases Result.ok_injective (ran.symm.trans next)
        exact value.symm ▸ enough
      · rw [spec.2 enough] at next
        cases Result.ok_injective next

private theorem returned_preparation (exponents : ExponentContracts)
    {span : Span} {base exponent : Option Number} {scale : DecimalScale} {req : PowerRequest}
    (ret : feelite.eval.numeric.prepare_power span base exponent scale = .ok (.Ok req)) :
    match req with
    | .Ready none => base = none ∨ exponent = none
    | .Ready (some n) => holdsNumber n 0 ∨ holdsNumber n 1
    | .Certify operands => Requests operands (requested operands) scale := by
  have power : BoundaryPowerPremises.PowerContracts := by
    intro v
    unfold feelite.feelite_decnum.positive_decimal.PositiveDecimal.new
    rw [NumberInputs.zero, ← PublicClassificationSpecIndependent.coefficientValue_eq]
    cases v.negative <;>
      simp [bind_ok, exponents.thenSomeHolds, BoundaryCallerPremises.thenSomeModel]
  cases exponent with
  | none => cases Result.ok_injective ret; exact Or.inr rfl
  | some e =>
    have observed := ret
    unfold feelite.eval.numeric.prepare_power at observed
    obtain ⟨decoded, expRun, observed⟩ := NumberStorageProof.bind_returned observed
    cases decoded with
    | Err error =>
      have bad := (rejected_eq span base e scale error expRun).symm.trans ret
      obtain ⟨_, _, bad⟩ := NumberStorageProof.bind_returned bad
      cases Result.ok_injective bad
    | Ok exp =>
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at observed
      cases base with
      | none => cases Result.ok_injective observed; exact Or.inl rfl
      | some b =>
        obtain ⟨d, _, observed⟩ := NumberStorageProof.bind_returned observed
        rw [magnitude_eq power] at observed
        by_cases zero : coefficientValue d.coefficient = 0
        · simp only [zero, ne_eq, not_true_eq_false, ↓reduceIte, Std.bind_ok] at observed
          cases exp with
          | Zero =>
            obtain ⟨_, _, bad⟩ := NumberStorageProof.bind_returned observed
            cases Result.ok_injective bad
          | Nonzero m inv =>
            cases inv with
            | true =>
              obtain ⟨_, _, bad⟩ := NumberStorageProof.bind_returned observed
              cases Result.ok_injective bad
            | false =>
              obtain ⟨n, ready, holds⟩ := unsigned 0#u64
              rw [ready, Std.bind_ok] at observed
              cases Result.ok_injective observed
              exact Or.inl holds
        · simp only [zero, ne_eq, not_false_eq_true, ↓reduceIte, Std.bind_ok] at observed
          cases exp with
          | Zero =>
            obtain ⟨n, ready, holds⟩ := unsigned 1#u64
            rw [ready, Std.bind_ok] at observed
            cases Result.ok_injective observed
            exact Or.inr holds
          | Nonzero m inv =>
            have range := returned_magnitude exponents expRun
            have positive : 0 < PublicClassificationSpec.valueOf { d with negative := false } := by
              rw [BoundaryCommon.valueOf_eq]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero zero) (by positivity)
            cases negative : d.negative <;>
              simp only [negative, Bool.false_eq_true, ↓reduceIte,
                feelite.feelite_decnum.rounded_power.PowerExponent.get, Std.lift, Std.bind_ok] at observed <;>
              cases Result.ok_injective observed <;>
              exact ⟨positive, range.1, range.2, rfl, rfl⟩

private theorem stored_execution (stage : KernelStage) (bound : StageBound) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract)
    (exponents : ExponentContracts) : StoredExecutionResults := by
  intro slots stops span base exponent scale remaining left n out validSlots hs hr returned content
  unfold operate PowerOperation.operateWith at returned
  obtain ⟨request, prepared, returned⟩ := NumberStorageProof.bind_returned returned
  cases request with
  | Err _ => cases Result.ok_injective returned
  | Ok request =>
    have preparation := returned_preparation exponents prepared
    cases request with
    | Ready result =>
      cases Result.ok_injective returned
      have fits {q : ℚ} (facts : holdsNumber n q) (fit : Fits 76 q) :
          Fits 76 (value (stored n)) ∧ Classified (stored n) := by
        refine ⟨?_, facts.2⟩
        change Fits 76 (numberValue (stored n))
        rwa [facts.1]
      rcases preparation with zero | one
      · obtain ⟨fits, classified⟩ := fits zero ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
        exact ⟨stored n, rfl, fits, classified, validSlots⟩
      · obtain ⟨fits, classified⟩ := fits one ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
        exact ⟨stored n, rfl, fits, classified, validSlots⟩
    | Certify operands =>
      have run := PowerOperation.lifted_number returned
      have stageContent : NoWideStorage (driveBeforeStorage PowerStageLink.stage stops operands remaining)
          operands.negative ∨ StoreValue := by
        rcases content with narrow | store
        · left
          intro c e beforeLeft beforeRun
          obtain ⟨number, same, fixed⟩ := Feelite.PowerOperation.returned_after_stage (fun _ _ _ _ => rfl) run beforeRun
          cases RoundedPowerDriver.Ended.value.inj same
          exact Feelite.PowerOperation.returned_narrow_from_fixed domain.2 fixed narrow
        · exact Or.inr store
      obtain ⟨validOut, _, r, within, rounds, holds⟩ :=
        (drive_holds stage bound std domain slots stops span operands _ scale remaining
          validSlots preparation hs hr stageContent).1 (.value n, left) out run
      refine ⟨stored n, rfl, ?_, holds.2, validOut⟩
      change Fits 76 (numberValue (stored n))
      rw [holds.1]
      exact DecimalPower.rounded_fits hs within rounds

theorem operation (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (p : RoundedPowerComposition.Premises)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff)
    (std : RoundedPowerDriver.CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract)
    (stageStd : RoundedPowerStageBoundProof.CoreContracts)
    (rpos : RPositionFor extractedRightmost) :
    PowerOperation.OperationExecutionTarget feelite.LinkedPower.eval.numeric.finish_integer_power
      PowerStageLink.stage ∧ StoredExecutionResults := by
  have divide := WordDivisionModel.powerWriter_of_correspondence p.divideWriter
  have writer : RoundedPowerWriterContractBridge.SameExtractedWriter := rfl
  have bound := RoundedPowerWriterContractBridge.stage_bound_of_provider stageStd rpos p.trim
    divide p.writer writer
  exact ⟨PowerOperation.execution_of_prepare_and_drive (BoundaryPowerProof.holds integers exponents)
    (drive_holds (kernel p gap) bound std domain), stored_execution (kernel p gap) bound std domain exponents⟩

theorem operate_representation_publication :
  OperationTarget →
  ∀ slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ a b out₁ out₂,
    ValidSlots slots₁ → ValidSlots slots₂ →
    scale₁.val ≤ 38 → scale₂.val ≤ 38 →
    remaining₁.val ≤ 2 ^ 20 → remaining₂.val ≤ 2 ^ 20 →
    SameOptionValue base₁ base₂ → SameOptionValue exponent₁ exponent₂ →
    scale₁.val = scale₂.val →
    operate slots₁ stops₁ span base₁ exponent₁ scale₁ remaining₁ = .ok ((.value (some a), left₁), out₁) →
    operate slots₂ stops₂ span base₂ exponent₂ scale₂ remaining₂ = .ok ((.value (some b), left₂), out₂) →
    ∃ v w, RestatementView.stored a = v ∧ RestatementView.stored b = w ∧ ValidSlots out₁ ∧ ValidSlots out₂ ∧
      value v = value w ∧ (v.2 = .Ok () ↔ w.2 = .Ok ()) := by
  intro target slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ a b out₁ out₂ valid₁ valid₂ hs₁ hs₂ hr₁ hr₂
    base exponent scale run₁ run₂
  have agreement := operate_representation_agreement target slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂
    scale₁ scale₂ remaining₁ remaining₂ left₁ left₂ (.value (some a)) (.value (some b)) out₁ out₂
    valid₁ valid₂ hs₁ hs₂ hr₁ hr₂ base exponent scale run₁ run₂ trivial trivial
  have same : value (stored a) = value (stored b) := by
    simpa [PowerOperation.RepresentationAgreement, BoundaryPowerSpec.numberValue, BoundarySpec.value] using agreement
  obtain ⟨validOut₁, validOut₂, publication⟩ :=
    returned_number_publication_equiv target slots₁ slots₂ stops₁ stops₂ span span base₁ base₂ exponent₁ exponent₂
      scale₁ scale₂ remaining₁ remaining₂ left₁ left₂ a b out₁ out₂
      valid₁ valid₂ hs₁ hs₂ hr₁ hr₂ run₁ run₂
  exact ⟨stored a, stored b, rfl, rfl, validOut₁, validOut₂, same, publication same⟩

end Feelite.LinkedPower

#print axioms Feelite.PowerStageLink.fields
#print axioms Feelite.PowerStageLink.stage_ok
#print axioms Feelite.LinkedPower.finish_holds
#print axioms Feelite.LinkedPower.kernel
#print axioms Feelite.LinkedPower.drive_holds
#print axioms Feelite.LinkedPower.operation
#print axioms Feelite.LinkedPower.operate_returned_number
#print axioms Feelite.LinkedPower.operate_returned_equal
#print axioms Feelite.LinkedPower.operate_observed_outcomes
#print axioms Feelite.LinkedPower.operate_number_publication
#print axioms Feelite.LinkedPower.operate_precision_witness_if_numeric
#print axioms Feelite.LinkedPower.operate_representation_agreement
#print axioms Feelite.LinkedPower.returned_number_publication_equiv
#print axioms Feelite.LinkedPower.operate_representation_publication
