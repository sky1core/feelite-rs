import BoundaryModuloProof
import CorePadding
import DecimalClassificationProved
import DecimalQuantize
import ExactArithmeticStd
import CoreWorld.ExactCombineModular
import CoreWorld.ExactArithmeticActiveMultiply
import PowerDiagnostics
import CoreWorld.ModuloWordOrder
import CoreWorld.ModuloWordSearch

namespace Feelite.ModuloStorage

open Aeneas Aeneas.Std
open feelite.Feelite.DecimalModuloPremises
open feelite.Feelite.RadixCombineChecked (BorrowWord)

theorem multiply (mac : feelite.feelite_decnum.MulCarryContract) :
    MulActivePremise feelite.feelite_decnum.fixed_exact.normalized.mul_active :=
  feelite.feelite_decnum.mulActiveExactArithmetic mac

structure Calls : Prop where
  distance : AbsDiffPremise feelite.core.num.I64.abs_diff
  first : feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut
  subtract : BorrowWord feelite.core.num.U64.borrowing_sub
  mac : feelite.feelite_decnum.MulCarryContract
  digits : DecimalClassificationProved.Calls

theorem contracts (c : Calls) : Contracts :=
  feelite.Feelite.DecimalModuloMapOrDischarged.complete {
    fromU32Holds := c.digits.widen
    widenU32Holds := c.digits.widening
    absDiffHolds := c.distance
    toI64Holds := fun e =>
      ⟨(ExactArithmeticStd.toI64 e).1, fun outside => ⟨(), (ExactArithmeticStd.toI64 e).2 outside⟩⟩
    carryingMulAddHolds := fun x factor carry => by
      obtain ⟨low, high, run, value⟩ := c.mac x factor carry 0#u64
      have zero : (0#u64).val = 0 := rfl
      exact ⟨low, high, run, by unfold radix; omega⟩
    firstMutHolds := fun words _ => c.first words
    refCmpHolds := c.digits.referenceOrd
    iterCmpHolds := feelite.Feelite.ModuloWordOrder.premise c.digits.iteratorCmp c.digits.referenceOrd
    rPositionHolds := feelite.Feelite.ModuloWordSearch.premise c.digits.search
    padding := CorePadding.padding c.digits.trailing c.digits.widening c.digits.search
    combineHolds := feelite.Feelite.RadixCombineChecked.subtractDerived c.subtract
    mulActiveHolds := multiply c.mac
    trailingZerosHolds := c.digits.trailing }

open RestatementView (stored IsNarrow WideReads StoreValue SelectsNarrow StoreReturnsAt ValidSlots toFixed Run)
open feelite.number (Number WideSlots)
open BoundarySpec (Span)
open DecimalStorage (Fits)
open private storage_return from DecimalQuantize

noncomputable section

noncomputable def kernel (a b : Number) := do
  let x ← feelite.number.Number.exact_operand_ref a
  let y ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_modulo.decimal_modulo x y

def Statement : Prop :=
  Calls →
  ∀ (slots : WideSlots) (span : Span) (operation : Str) (a b : Number),
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    let y := RestatementView.value (stored b).1
    let r := BoundarySpec.remainder (RestatementView.value (stored a).1) y
    let run := feelite.eval.builtin_scalar.modulo slots span operation a b
    (y = 0 → run = (do
      let e ← feelite.eval.builtin_scalar.modulo_zero_divisor span operation
      .ok (.Err e, slots))) ∧
    (y ≠ 0 → (∀ d, kernel a b = .ok (.Ok d) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls (Fits 76 r)) →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      (Fits 76 r → ValidSlots slots →
        ∃ d, kernel a b = .ok (.Ok d) ∧
          let choice := match d with
            | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
            | .Wide f => feelite.number.decimal_text.stored_number f
          (¬ SelectsNarrow (toFixed d) → StoreValue) →
          Run (SelectsNarrow (toFixed d) ∨
            ∀ w, choice = .ok (some (.Wide w)) → StoreReturnsAt slots w) run
            (fun (result, out) => ValidSlots out ∧ ∃ n, result = .Ok n ∧
              RestatementView.value (stored n).1 = r ∧
              Feelite.PublicClassificationSpec.allowedResult
                (Feelite.PublicClassificationSpec.coefficientValue (stored n).1.coefficient)
                (stored n).1.exponent.val (stored n).2)) ∧
      (¬ Fits 76 r → run = (do
        let e ← feelite.eval.numeric.range_overflow span operation
        .ok (.Err e, slots))))

theorem modulo : Statement := by
  intro c slots span operation a b reads
  dsimp only
  let lhs := (stored a).1
  let rhs := (stored b).1
  let r := BoundarySpec.remainder (RestatementView.value lhs) (RestatementView.value rhs)
  have search : feelite.Feelite.ExactComparisonPremiseModels.RPositionPremise
      feelite.Feelite.NumberMagnitude.extractedRPosition := (contracts c).rPositionHolds
  have readA := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search a
    (fun wide => reads.resolve_left (fun narrow => wide narrow.1))
  have readB := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search b
    (fun wide => reads.resolve_left (fun narrow => wide narrow.2))
  obtain ⟨x, hx⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    lhs.coefficient lhs.exponent lhs.negative
  obtain ⟨y, hy⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    rhs.coefficient rhs.exponent rhs.negative
  obtain ⟨result, run, allowed⟩ := feelite.decimalModulo_holds (contracts c) lhs rhs
  have resultRun : feelite.feelite_decnum.fixed_modulo.decimal_modulo x y = .ok result := by
    have left : feelite.Feelite.DecimalModuloSpec.operand lhs = .ok x := hx
    have right : feelite.Feelite.DecimalModuloSpec.operand rhs = .ok y := hy
    simpa only [feelite.Feelite.DecimalModuloSpec.run, feelite.Feelite.DecimalModuloSpec.withOperands, left, right, Std.bind_ok] using run
  have computed : kernel a b = .ok result := by
    simp only [kernel, readA.trans hx, readB.trans hy, Std.bind_tc_eq, Std.bind_ok, resultRun]
  rw [BoundaryModuloProof.unfolded]
  simp only [readA.trans hx, readB.trans hy, resultRun, Std.bind_ok]
  cases result with
  | Ok d =>
    obtain ⟨nonzero, same⟩ := allowed
    have toFixed_eq : feelite.Feelite.DecimalModuloSpec.toFixed d = toFixed d := by cases d <;> rfl
    rw [toFixed_eq, BoundaryModuloProof.value_eq, BoundaryModuloProof.value_eq,
      BoundaryModuloProof.value_eq, BoundaryModuloProof.remainder_eq] at same
    rw [BoundaryModuloProof.value_eq] at nonzero
    rw [← BoundaryFinalStatementTypes.storage_value_eq lhs,
      ← BoundaryFinalStatementTypes.storage_value_eq rhs] at same
    rw [← BoundaryFinalStatementTypes.storage_value_eq rhs] at nonzero
    have storedValue : RestatementView.value (toFixed d) = r :=
      (BoundaryFinalStatementTypes.storage_value_eq _).trans same
    have fitsSame : Fits 76 (RestatementView.value (toFixed d)) ↔ Fits 76 r := by
      rw [storedValue]
    refine ⟨fun zero => (nonzero zero).elim, ?_⟩
    intro _ storage option
    have base := storage d computed
    have base' : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
        (Fits 76 (RestatementView.value (toFixed d))) :=
      ⟨base.classification.contracts, fun fit => base.exponent (fitsSame.mp fit), base.branch, base.fromResidual⟩
    have store := BoundaryCommon.store_exact option slots span operation d base'
    refine ⟨?_, fun bad => store.2 (fun fit => bad (fitsSame.mp fit))⟩
    intro fit valid
    have physical := fitsSame.mpr fit
    refine ⟨d, computed, ?_⟩
    intro content
    obtain ⟨observes, returns⟩ := store.1 physical valid content
    refine ⟨?_, ?_⟩
    · rintro ⟨answer, out⟩ evaluated
      obtain ⟨n, answerEq, classification, fields, validOut, _, classified⟩ := observes _ evaluated
      have storedEq : stored n = (toFixed d, classification) := by
        change n = RestatementView.encode (toFixed d, classification) at fields
        rw [fields, NumberStorageProof.encoded_fields (base.exponent fit)]
      exact ⟨validOut, n, answerEq, (congrArg (fun v => RestatementView.value v.1) storedEq).trans storedValue,
        storedEq.symm ▸ classified⟩
    · intro choice
      exact returns (storage_return slots d
        ⟨base'.classification, fun _ => base.exponent fit, base.branch, base.fromResidual⟩ physical choice)
  | Err error =>
    cases error with
    | DivisionByZero =>
      change feelite.Feelite.DecimalModuloSpec.exactValue rhs = 0 at allowed
      rw [BoundaryModuloProof.value_eq, ← BoundaryFinalStatementTypes.storage_value_eq rhs] at allowed
      exact ⟨fun _ => rfl, fun nonzero => (nonzero allowed).elim⟩
    | CoefficientOverflow =>
      obtain ⟨nonzero, outside⟩ := allowed
      rw [BoundaryModuloProof.value_eq, ← BoundaryFinalStatementTypes.storage_value_eq rhs] at nonzero
      rw [BoundaryModuloProof.value_eq, BoundaryModuloProof.value_eq, BoundaryModuloProof.remainder_eq,
        BoundaryModuloProof.fits_iff, ← BoundaryFinalStatementTypes.storage_value_eq lhs,
        ← BoundaryFinalStatementTypes.storage_value_eq rhs] at outside
      refine ⟨fun zero => (nonzero zero).elim, fun _ _ _ => ⟨?_, fun _ => rfl⟩⟩
      intro fit
      exact (outside (BoundaryModuloProof.coefficient_of_storable (DecimalStorage.capacity fit))).elim

end

end Feelite.ModuloStorage

#print axioms Feelite.ModuloStorage.multiply
#print axioms Feelite.ModuloStorage.contracts
#print axioms Feelite.ModuloStorage.modulo
