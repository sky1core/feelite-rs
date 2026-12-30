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
open feelite.number (WideSlots)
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

open BoundaryFinalStatementTypes (PowerLibraryContracts)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal ExactDecimalRef)
open feelite.feelite_decnum.rounded_power (narrow_positive_integer_power)
open private fits_narrow narrow_empty from BoundaryPowerProof
open private narrow_value from DecimalStoredNumber
open PowerOperation (certifyOrZero)

theorem prepare_ready_none {slots next : WideSlots}
    {span : Span} {base exponent : Option Number} {scale : DecimalScale}
    (ret : feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (.Ok (.Ready none), next)) :
    base = none ∨ exponent = none := by
  cases base with
  | none => exact Or.inl rfl
  | some b =>
    cases exponent with
    | none => exact Or.inr rfl
    | some e =>
      exfalso
      have original := ret
      unfold feelite.eval.numeric.prepare_power at ret
      obtain ⟨decoded, expRun, ret⟩ := NumberStorageProof.bind_returned ret
      cases decoded with
      | Err error =>
        have impossible := (rejected_eq slots span (some b) e scale error expRun).symm.trans original
        obtain ⟨_, _, impossible⟩ := NumberStorageProof.bind_returned impossible
        cases Result.ok_injective impossible
      | Ok exp =>
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ret
        have impossible {operand : FixedExactDecimal} {m : U32} {inv : Bool}
            (ret : certifyOrZero span scale slots operand m inv = .ok (.Ok (.Ready none), next)) : False := by
          unfold certifyOrZero at ret
          obtain ⟨positive, _, ret⟩ := NumberStorageProof.bind_returned ret
          cases positive with
          | none =>
            cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at ret <;>
              obtain ⟨_, _, ret⟩ := NumberStorageProof.bind_returned ret <;>
              cases Result.ok_injective ret
          | some _ =>
            cases neg : operand.negative <;> simp only [neg, Bool.false_eq_true, ↓reduceIte] at ret
            · cases Result.ok_injective ret
            · obtain ⟨_, _, ret⟩ := NumberStorageProof.bind_returned ret
              simp only [Std.lift, Std.bind_ok] at ret
              cases Result.ok_injective ret
        cases exp with
        | Zero =>
          obtain ⟨_, _, ret⟩ := NumberStorageProof.bind_returned ret
          obtain ⟨zero, _, ret⟩ := NumberStorageProof.bind_returned ret
          cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte] at ret <;>
            obtain ⟨_, _, ret⟩ := NumberStorageProof.bind_returned ret <;>
            cases Result.ok_injective ret
        | Nonzero m inv =>
          cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at ret
          · obtain ⟨_, _, ret⟩ := NumberStorageProof.bind_returned ret
            obtain ⟨trial, _, ret⟩ := NumberStorageProof.bind_returned ret
            cases trial with
            | none =>
              obtain ⟨operand, _, ret⟩ := NumberStorageProof.bind_returned ret
              exact impossible (operand := operand) (m := m) (inv := false) ret
            | some result =>
              cases result with
              | Err _ =>
                obtain ⟨_, _, ret⟩ := NumberStorageProof.bind_returned ret
                cases Result.ok_injective ret
              | Ok _ =>
                obtain ⟨⟨r, _⟩, _, ret⟩ := NumberStorageProof.bind_returned ret
                cases r <;> simp only [Std.uncurry_apply_pair, Std.bind_ok] at ret
                · cases Result.ok_injective ret
                · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from, Std.bind_tc_ok, Std.bind_ok] at ret
                  cases Result.ok_injective ret
          · obtain ⟨operand, _, ret⟩ := NumberStorageProof.bind_returned ret
            exact impossible (operand := operand) (m := m) (inv := true) ret

private def returned_number (n : Number) : Prop :=
  IsNarrow n ∧ Fits 76 (value (stored n)) ∧ Classified (stored n)

private def Prepared (scale : DecimalScale) (slots next : WideSlots) : PowerRequest → Prop
  | .Ready none => True
  | .Ready (some n) => next = slots ∧ returned_number n
  | .Certify operands => next = slots ∧ Requests operands (requested operands) scale

private theorem unsigned_returned (x : U64) {n : Number}
    (ret : feelite.number.Number.from_u64 x = .ok n) (fits : Fits 76 (x.val : ℚ)) :
    returned_number n := by
  obtain ⟨v, run, holds⟩ := unsigned x
  cases Result.ok_injective (run.symm.trans ret)
  refine ⟨?_, ?_, holds.2⟩
  · obtain ⟨_, parsed, narrow⟩ := NumberInputs.parsed_is_narrow (core.convert.num.FromU128U64.from x) 0#i32 false
    simp only [feelite.number.Number.from_u64, Std.lift, Std.bind_ok] at run
    exact Result.ok_injective (parsed.symm.trans run) ▸ narrow
  · change Fits 76 (numberValue (stored n))
    rwa [holds.1]

private theorem returned_certify_or_zero (exponents : ExponentContracts) {span scale slots next operand m inv req}
    (range : 1 ≤ m.val ∧ m.val ≤ 999999999)
    (ret : certifyOrZero span scale slots operand m inv = .ok (.Ok req, next)) :
    Prepared scale slots next req := by
  unfold certifyOrZero at ret
  rw [magnitude_eq (positive_new exponents)] at ret
  by_cases zero : coefficientValue operand.coefficient = 0
  · simp only [zero, ne_eq, not_true_eq_false, ↓reduceIte, Std.bind_ok] at ret
    cases inv with
    | false =>
      obtain ⟨n, run, ret⟩ := NumberStorageProof.bind_returned ret
      cases Result.ok_injective ret
      exact ⟨rfl, unsigned_returned 0#u64 run (DecimalStorage.zero 76)⟩
    | true =>
      obtain ⟨_, _, ret⟩ := NumberStorageProof.bind_returned ret
      cases Result.ok_injective ret
  · simp only [zero, ne_eq, not_false_eq_true, ↓reduceIte, Std.bind_ok] at ret
    have positive : 0 < PublicClassificationSpec.valueOf { operand with negative := false } := by
      rw [BoundaryCommon.valueOf_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero zero) (by positivity)
    cases neg : operand.negative <;>
      simp only [neg, Bool.false_eq_true, ↓reduceIte,
        feelite.feelite_decnum.rounded_power.PowerExponent.get, Std.lift, Std.bind_ok] at ret <;>
      cases Result.ok_injective ret <;>
      exact ⟨rfl, positive, range.1, range.2, rfl, rfl⟩

private theorem returned_operand_fields (search : BoundaryFinalStatementTypes.OperandSearch)
    {b : Number} {ref : ExactDecimalRef}
    (ret : feelite.number.Number.exact_operand_ref b = .ok ref) :
    ∃ d : FixedExactDecimal, RestatementView.operand d = .ok ref := by
  cases b with
  | Narrow n =>
    exact ⟨(stored (.Narrow n)).1,
      (BoundaryFinalStatementTypes.operand_of_search search (.Narrow n) (fun no => (no trivial).elim)).symm.trans ret⟩
  | Wide p =>
    unfold feelite.number.Number.exact_operand_ref at ret
    obtain ⟨w, _, ret⟩ := NumberStorageProof.bind_returned ret
    exact ⟨w.numeric, ret⟩

private theorem direct_store_returned (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (lib : PowerLibraryContracts) {slots : WideSlots} {span : Span}
    {b : Number} {ref : ExactDecimalRef} {m : U32} {scale : DecimalScale}
    {d : feelite.feelite_decnum.fixed_exact.normalized.NarrowDecimal}
    (hs : scale.val ≤ 38) (positive : 0 < m.val)
    (operand : feelite.number.Number.exact_operand_ref b = .ok ref)
    (trial : narrow_positive_integer_power ref m scale = .ok (some (.Ok d))) :
    ∃ n, feelite.eval.numeric.store_exact slots span (toStr "**") (.Narrow d) = .ok (.Ok n, slots) ∧
      returned_number n := by
  have search : BoundaryFinalStatementTypes.OperandSearch := integers.rPositionHolds
  obtain ⟨input, read⟩ := returned_operand_fields search operand
  have rawSearch : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition := by
    intro it start _ index rest found
    exact feelite.Feelite.DivisionWordSearch.premise search it start index rest found
  obtain ⟨r, rr, _, _, coefficient, empty⟩ := NarrowPower.operand_fields rawSearch input
  cases Result.ok_injective (rr.symm.trans read)
  have wordPositive (nonempty : ref.coefficient.val ≠ []) :
      0 < feelite.Feelite.DivisionCorePremises.wordsValue ref.coefficient.val :=
    Nat.pos_of_ne_zero (fun zero => nonempty (empty.mpr (coefficient.symm.trans zero)))
  have nonempty : ref.coefficient.val ≠ [] := by
    intro e
    have impossible := Result.ok_injective (trial.symm.trans (narrow_empty ref m scale e))
    cases impossible
  obtain ⟨out, compute, report⟩ := NarrowPower.narrow lib.trailingZeros lib.scale ref m scale positive wordPositive
  cases Result.ok_injective (compute.symm.trans trial)
  obtain ⟨reduced, padding, reduce, onGrid, coeff, exp, _, normalized, within⟩ := report
  have lower : -38 ≤ d.exponent.val := by omega
  have reducedPositive : 0 < reduced := by
    by_contra! zero
    have impossible := wordPositive nonempty
    rw [reduce, Nat.eq_zero_of_le_zero zero, zero_mul] at impossible
    omega
  have inRange : |PublicClassificationSpec.valueOf (RestatementView.toFixed (.Narrow d))| < (10 : ℚ) ^ 38 := by
    rw [BoundaryCommon.valueOf_eq, narrow_value]
    change |((if d.negative then -(d.coefficient.val : ℤ) else d.coefficient.val : ℤ) : ℚ) *
      10 ^ d.exponent.val| < (10 : ℚ) ^ 38
    rw [abs_mul, abs_of_pos (by positivity : 0 < (10 : ℚ) ^ d.exponent.val), coeff, exp]
    cases d.negative <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, abs_neg] <;>
      rw [abs_of_nonneg (by positivity)] <;>
      exact_mod_cast within
  obtain ⟨n, stored, _, _, _, narrow, _, _, _, holds⟩ :=
    BoundaryPowerProof.direct_store lib slots span d lower (coeff.symm ▸ pow_pos reducedPositive _) normalized inRange
  refine ⟨n, stored, narrow, ?_, holds.2⟩
  change Fits 76 (numberValue (RestatementView.stored n))
  rw [holds.1, ← BoundaryFinalStatementTypes.storage_value_eq]
  exact fits_narrow d lower inRange

theorem returned_preparation (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (lib : PowerLibraryContracts) {slots next : WideSlots}
    {span : Span} {base exponent : Option Number} {scale : DecimalScale} {req : PowerRequest}
    (hs : scale.val ≤ 38)
    (ret : feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (.Ok req, next)) :
    Prepared scale slots next req := by
  cases exponent with
  | none => cases Result.ok_injective ret; trivial
  | some e =>
    have observed := ret
    unfold feelite.eval.numeric.prepare_power at observed
    obtain ⟨decoded, expRun, observed⟩ := NumberStorageProof.bind_returned observed
    cases decoded with
    | Err error =>
      have bad := (rejected_eq slots span base e scale error expRun).symm.trans ret
      obtain ⟨_, _, bad⟩ := NumberStorageProof.bind_returned bad
      cases Result.ok_injective bad
    | Ok exp =>
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at observed
      cases base with
      | none => cases Result.ok_injective observed; trivial
      | some b =>
        cases exp with
        | Zero =>
          obtain ⟨_, _, observed⟩ := NumberStorageProof.bind_returned observed
          obtain ⟨zero, _, observed⟩ := NumberStorageProof.bind_returned observed
          cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte] at observed
          · obtain ⟨n, run, observed⟩ := NumberStorageProof.bind_returned observed
            cases Result.ok_injective observed
            exact ⟨rfl, unsigned_returned 1#u64 run ⟨1, 0, by norm_num, by norm_num, by norm_num⟩⟩
          · obtain ⟨_, _, bad⟩ := NumberStorageProof.bind_returned observed
            cases Result.ok_injective bad
        | Nonzero m inv =>
          have range := returned_magnitude exponents expRun
          cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at observed
          · obtain ⟨ref, operand, observed⟩ := NumberStorageProof.bind_returned observed
            obtain ⟨trial, compute, observed⟩ := NumberStorageProof.bind_returned observed
            cases trial with
            | none =>
              obtain ⟨operand, _, observed⟩ := NumberStorageProof.bind_returned observed
              exact returned_certify_or_zero exponents (span := span) (operand := operand) (inv := false) range observed
            | some result =>
              cases result with
              | Err _ =>
                obtain ⟨_, _, bad⟩ := NumberStorageProof.bind_returned observed
                cases Result.ok_injective bad
              | Ok d =>
                obtain ⟨n, stored, facts⟩ := direct_store_returned integers lib
                  (slots := slots) (span := span) hs (by omega) operand compute
                simp only [stored, Std.bind_ok, Std.uncurry_apply_pair] at observed
                cases Result.ok_injective observed
                exact ⟨rfl, facts⟩
          · obtain ⟨operand, _, observed⟩ := NumberStorageProof.bind_returned observed
            exact returned_certify_or_zero exponents (span := span) (operand := operand) (inv := true) range observed

theorem prepare_ready_narrow (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (lib : PowerLibraryContracts) {slots next : WideSlots}
    {span : Span} {base exponent : Option Number} {scale : DecimalScale} {n : Number}
    (hs : scale.val ≤ 38)
    (ret : feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (.Ok (.Ready (some n)), next)) :
    IsNarrow n :=
  (returned_preparation integers exponents lib hs ret).2.1

private theorem stored_execution (drive : RoundedPowerDriver.DriveTarget)
    (convert : PublicClassificationSpec.I64ToI32Contract) (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponents : ExponentContracts) (lib : PowerLibraryContracts) :
    DecimalPower.StoredExecutionResults := by
  intro slots stops span base exponent scale remaining left n out validSlots hs hr returned content
  unfold PowerOperation.operate PowerOperation.operateWith at returned
  obtain ⟨⟨request, next⟩, prepared, returned⟩ := NumberStorageProof.bind_returned returned
  simp only [Std.uncurry_apply_pair] at returned
  cases request with
  | Err _ => cases Result.ok_injective returned
  | Ok request =>
    have preparation := returned_preparation integers exponents lib hs prepared
    cases request with
    | Ready result =>
      cases Result.ok_injective returned
      obtain ⟨rfl, _, fits, classified⟩ := preparation
      exact ⟨fits, classified, validSlots⟩
    | Certify operands =>
      have run := PowerOperation.lifted_number returned
      have requests := preparation.2
      have sameSlots := preparation.1
      subst next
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
          validSlots requests hs hr stageContent).1 (.value n, left) out run
      refine ⟨?_, holds.2, validOut⟩
      rw [holds.1]
      exact DecimalPower.rounded_fits hs within rounds

theorem operation (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (lib : PowerLibraryContracts) (p : RoundedPowerComposition.Premises) (same : SameStageReport)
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
  exact ⟨PowerOperation.operation_holds_with_writer_provider integers exponents lib stage std domain
    stageStd rpos p.trim divide p.writer writer, stored_execution drive domain.2 integers exponents lib⟩

#print axioms kernel
#print axioms positive_new
#print axioms writer_agreement
#print axioms operation

end Feelite.RoundedPowerKernelBridge
