import BoundaryFinalStatementTypes
import CoreWorld.FixedDecimalModuloProof
import CoreWorld.DecimalModuloSpecEquivalence

namespace Feelite.BoundaryModuloProof

open Aeneas Aeneas.Std
open BoundarySpec
open BoundaryCommon (valueOf_eq toStr_ne not_other)
open PublicClassificationSpec (FixedExactDecimal valueOf)
open feelite.Feelite

open feelite.number (WideSlots)
open RestatementView (stored ValidSlots resultView toFixed IsNarrow WideReads)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)

theorem value_eq (x : FixedExactDecimal) : DecimalModuloSpec.exactValue x = valueOf x := by
  unfold DecimalModuloSpec.exactValue DecimalModuloSpec.decimalValue
  rw [valueOf_eq]
  rfl

theorem remainder_eq (x y : ℚ) : DecimalModuloSpec.requiredRemainder x y = remainder x y :=
  DecimalModuloEquivalence.requiredRemainder_eq x y

theorem fits_iff (q : ℚ) : DecimalModuloSpec.FitsCoefficient q ↔ CoefficientFits q :=
  DecimalModuloEquivalence.fitsCoefficient_iff q

private noncomputable abbrev closure :=
  feelite.eval.builtin_scalar.modulo.closure.Insts.CoreOpsFunctionFnOnceTupleFixedModuloErrorEvaluationFailure

private theorem kept (stored : ExactDecimal) (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Ok stored) (span, operation) =
      .ok (.Ok stored : core.result.Result ExactDecimal Failure) := rfl

private theorem mapped_zero (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err .DivisionByZero) (span, operation) = (do
      let built ← feelite.eval.builtin_scalar.issue span operation
        (toStr "DIVISION_BY_ZERO") (toStr "modulo is undefined for a zero divisor")
      .ok (.Err built : core.result.Result ExactDecimal Failure)) := rfl

private theorem mapped_overflow (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err .CoefficientOverflow) (span, operation) = (do
      let built ← feelite.eval.numeric.range_overflow span operation
      .ok (.Err built : core.result.Result ExactDecimal Failure)) := rfl

theorem unfolded :
  ∀ (slots : WideSlots) (span : Span) (operation : Str) (a b : Number),
    feelite.eval.builtin_scalar.modulo slots span operation a b = (do
      let x ← feelite.number.Number.exact_operand_ref a
      let y ← feelite.number.Number.exact_operand_ref b
      let result ← feelite.feelite_decnum.fixed_modulo.decimal_modulo x y
      match result with
      | .Ok d => feelite.eval.numeric.store_exact slots span operation d
      | .Err .DivisionByZero => failedWithSlots slots (feelite.eval.builtin_scalar.modulo_zero_divisor span operation)
      | .Err .CoefficientOverflow => failedWithSlots slots (feelite.eval.numeric.range_overflow span operation)) := by
  intro slots span operation a b
  unfold feelite.eval.builtin_scalar.modulo
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext result
  cases result with
  | Ok d => simp only [kept, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  | Err error =>
    cases error <;>
      (first | rw [mapped_zero, Std.bind_assoc] | rw [mapped_overflow, Std.bind_assoc]) <;>
      simp only [feelite.eval.builtin_scalar.modulo_zero_divisor, failedWithSlots, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_eq]

theorem coefficient_of_storable {r : ℚ} (h : Storable r) : CoefficientFits r := by
  obtain ⟨c, e, hc, _, _, rfl⟩ := h
  refine ⟨c.natAbs, hc, e, ?_⟩
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) e),
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem with_checked_kernel :
  DecimalModuloSpec.Target DecimalModuloSpec.run → DecimalModuloPremises.Contracts →
    LimbDigitCount.BitWidth feelite.core.num.U64.bit_width →
    NumberStorageSpec.StoreExact →
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.ModuloExecutionTarget (DecimalStorage.Fits 76) feelite.eval.builtin_scalar.modulo := by
  intro checked modulo _ storage library slots span operation a b reads
  let lhs := (stored a).1
  let rhs := (stored b).1
  have search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition :=
    modulo.rPositionHolds
  have aRead := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search a
    (fun wide => reads.resolve_left (fun narrow => wide narrow.1))
  have bRead := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search b
    (fun wide => reads.resolve_left (fun narrow => wide narrow.2))
  obtain ⟨x, hx⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    lhs.coefficient lhs.exponent lhs.negative
  obtain ⟨y, hy⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    rhs.coefficient rhs.exponent rhs.negative
  obtain ⟨result, run, allowed⟩ := checked lhs rhs
  have kernel : feelite.feelite_decnum.fixed_modulo.decimal_modulo x y = .ok result := by
    have hx' : DecimalModuloSpec.operand lhs = .ok x := hx
    have hy' : DecimalModuloSpec.operand rhs = .ok y := hy
    simpa only [DecimalModuloSpec.run, DecimalModuloSpec.withOperands, hx', hy', Std.bind_ok] using run
  rw [unfolded]
  simp only [aRead.trans hx, bRead.trans hy, kernel, Std.bind_ok]
  cases result with
  | Ok d =>
    obtain ⟨nz, same⟩ := allowed
    change DecimalModuloSpec.exactValue (DecimalModuloSpec.toFixed d) = _ at same
    have equal : DecimalModuloSpec.toFixed d = toFixed d := by cases d <;> rfl
    rw [equal, value_eq, value_eq, value_eq, remainder_eq] at same
    change valueOf (toFixed d) = remainder (value (stored a)) (value (stored b)) at same
    rw [value_eq] at nz
    refine ⟨fun zero => absurd zero nz, ?_, ?_⟩
    · intro _ fit
      rw [← same] at fit ⊢
      exact BoundaryFinalStatementTypes.store_success storage library slots span operation d _
        (by simp only [BoundaryResults.moduloInput, aRead.trans hx, bRead.trans hy, kernel, Std.bind_ok])
        (BoundaryFinalStatementTypes.storage_value_eq _ ▸ fit)
    · intro _ outside
      rw [← same] at outside
      exact (storage library.2 slots span operation d (library.1 _)).2
        (BoundaryFinalStatementTypes.storage_value_eq _ ▸ outside)
  | Err error =>
    cases error with
    | DivisionByZero =>
      have zero : value (stored b) = 0 := by
        change DecimalModuloSpec.exactValue rhs = 0 at allowed
        rwa [value_eq] at allowed
      exact ⟨fun _ => ⟨_, toStr_ne _ _ (by decide +kernel),
          not_other _ (by decide +kernel) (by decide +kernel), _, rfl⟩,
        fun nz => absurd zero nz, fun nz => absurd zero nz⟩
    | CoefficientOverflow =>
      obtain ⟨nz, outside⟩ := allowed
      rw [value_eq] at nz
      rw [value_eq, value_eq, remainder_eq, fits_iff] at outside
      refine ⟨fun zero => absurd zero nz, fun _ fit => ?_, fun _ _ => rfl⟩
      exact (outside (coefficient_of_storable (DecimalStorage.capacity fit))).elim

theorem with_storage :
  DecimalModuloPremises.Contracts → LimbDigitCount.BitWidth feelite.core.num.U64.bit_width →
    NumberStorageSpec.StoreExact → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.ModuloExecutionTarget (DecimalStorage.Fits 76) feelite.eval.builtin_scalar.modulo := by
  intro contracts
  exact with_checked_kernel (feelite.decimalModulo_holds contracts) contracts

theorem holds : BoundaryFinalStatementTypes.modulo := by
  intro modulo width
  exact with_storage modulo width BoundaryCommon.store_exact

end Feelite.BoundaryModuloProof
