import PowerStageLink
import CoefficientWriterAgreement
import RoundedPowerComposition
import RoundedPowerStageHalfEven
import PowerOperationWriterBridge
import DecimalPower

namespace Feelite.RoundedPowerKernelBridge

open Aeneas Aeneas.Std Result
open BoundaryCallerPremises BoundaryPowerPremises feelite.Feelite
open PowerStage.feelite_decnum.rounded_power (RoundedPower)
open RoundedPowerDriver (PositiveDecimal PowerWorkspace)
open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)

def SameStageReport : Prop :=
  ∀ (b : PositiveDecimal) (n : U32) (s : U8) (inv : Bool) (w : PowerWorkspace),
    RoundedPowerExtracted.StageInputs (base b) n s (buffer w) →
    ∀ outcome rest, PowerStage.feelite_decnum.rounded_power.fixed_integer_power_stage
      (base b) n s inv (buffer w) = .ok (outcome, rest) →
    ∃ out, feelite.feelite_decnum.rounded_power.fixed_integer_power_stage b n s inv w =
      .ok (report outcome, out)

theorem meets_report (s : ℕ) (q : ℚ) (outcome : RoundedPower) :
    RoundedPowerExtracted.Meets s q outcome ↔ RoundedPowerDriver.Meets s q (report outcome) := by
  rw [RoundedPowerStageHalfEven.meets_iff]
  cases outcome <;> rfl

theorem kernel (p : RoundedPowerComposition.Premises) (same : SameStageReport)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) :
    RoundedPowerDriver.KernelStage := by
  intro b n s inv w hb hn hs hp hcol hmem
  have inputs : RoundedPowerExtracted.StageInputs (base b) n s (buffer w) :=
    ⟨hb, hn, hs, hp, hcol, hmem⟩
  obtain ⟨outcome, rest, call, meets, final⟩ :=
    RoundedPowerComposition.stage p gap (base b) n s inv (buffer w) inputs
  obtain ⟨out, run⟩ := same b n s inv w inputs outcome rest call
  refine ⟨report outcome, out, run, (meets_report _ _ _).mp meets, ?_⟩
  intro c t split canonical room refineAgain
  apply final c t split canonical room
  cases outcome <;> simp_all [report]

theorem positive_new (std : ExponentContracts) : PowerContracts := by
  intro x
  have choose : ∀ flag : Bool, feelite.core.bool.Bool.then_some flag x =
      thenSomeModel flag x := fun flag => std.thenSomeHolds flag x
  cases h : x.negative <;>
    simp [feelite.feelite_decnum.positive_decimal.PositiveDecimal.new, h,
      PublicClassificationProof.is_zero_eq_decide, choose, thenSomeModel]

theorem writer_agreement
    (writer : PublicClassificationPremises.CoefficientDigitsPremise
      feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal)
    (provider : RoundedPowerDigitWriter.WriterResult
      PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal) :
    RoundedPowerWriterContractBridge.SameExtractedWriter :=
  CoefficientWriterAgreement.writer_eq writer provider

open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (stored ValidSlots IsNarrow StoreValue)
open PublicClassificationSpec (coefficientValue)
open feelite.eval.numeric (IntegerExponent)
open RoundedPowerDriver (NoWideStorage driveBeforeStorage)
open DecimalStorage (Fits)
open private Feelite.PowerOperation.returned_after_stage Feelite.PowerOperation.returned_narrow_from_fixed from RoundedPowerOperationCoherence
open private nonzero nonzero_spec from BoundaryExponentProof
open private unsigned magnitude_eq rejected_eq from BoundaryPowerProof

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
        rw [magnitude_eq (positive_new exponents)] at observed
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

private theorem stored_execution (drive : RoundedPowerDriver.DriveTarget)
    (convert : PublicClassificationSpec.I64ToI32Contract) (exponents : ExponentContracts) :
    DecimalPower.StoredExecutionResults := by
  intro slots stops span base exponent scale remaining left n out validSlots hs hr returned content
  unfold PowerOperation.operate PowerOperation.operateWith at returned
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
        exact ⟨fits, classified, validSlots⟩
      · obtain ⟨fits, classified⟩ := fits one ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
        exact ⟨fits, classified, validSlots⟩
    | Certify operands =>
      have run := PowerOperation.lifted_number returned
      have stageContent : NoWideStorage
          (driveBeforeStorage feelite.feelite_decnum.rounded_power.fixed_integer_power_stage
            stops operands remaining) operands.negative ∨ StoreValue := by
        rcases content with narrow | store
        · left
          intro c e beforeLeft beforeRun
          obtain ⟨_, same, fixed⟩ :=
            Feelite.PowerOperation.returned_after_stage (fun _ _ _ _ => rfl) run beforeRun
          cases RoundedPowerDriver.Ended.value.inj same
          exact Feelite.PowerOperation.returned_narrow_from_fixed convert fixed narrow
        · exact Or.inr store
      obtain ⟨validOut, _, r, within, rounds, holds⟩ :=
        (drive slots stops span operands _ scale remaining
          validSlots preparation hs hr stageContent).1 (.value n, left) out run
      refine ⟨?_, holds.2, validOut⟩
      rw [holds.1]
      exact DecimalPower.rounded_fits hs within rounds

theorem operation (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (p : RoundedPowerComposition.Premises) (same : SameStageReport)
    (std : RoundedPowerDriver.CoreUnits) (domain : (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract))
    (stageStd : RoundedPowerStageBoundProof.CoreContracts) (rpos : RPositionFor extractedRightmost)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) :
    PowerOperation.OperationExecutionTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage ∧
    DecimalPower.StoredExecutionResults := by
  have stage := kernel p same gap
  have divide := WordDivisionModel.powerWriter_of_correspondence p.divideWriter
  have writer : RoundedPowerWriterContractBridge.SameExtractedWriter := rfl
  have drive := PowerOperation.drive_holds_with_writer_provider stage std domain stageStd rpos
    p.trim divide p.writer writer
  exact ⟨PowerOperation.operation_holds_with_writer_provider integers exponents stage std domain
    stageStd rpos p.trim divide p.writer writer, stored_execution drive domain.2 exponents⟩

#print axioms kernel
#print axioms positive_new
#print axioms writer_agreement
#print axioms operation

end Feelite.RoundedPowerKernelBridge
