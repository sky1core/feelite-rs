import ExactDecimalArithmeticProof
import ExactArithmeticRadixCombine
import ExactArithmeticActiveMultiply

namespace Feelite.ExactArithmeticFromWords
open Aeneas Aeneas.Std
open ExactDecimalArithmeticPremises ExactDecimalArithmeticSpec ExactDecimalArithmeticCanonical
open Feelite.RadixCombineChecked (CarryWord BorrowWord combine_contract)

structure RemainingPremises : Prop where
  fromU32Holds : FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from
  unsignedAbsHolds : UnsignedAbsPremise feelite_decnum.core.num.I128.unsigned_abs
  firstMutHolds : WorkspaceFirstMutPremise feelite_decnum.core.slice.Slice.first_mut
  iterCmpHolds : IterCmpPremise extractedIterCmp
  mapOrHolds : MapOrPremise extractedMapOr
  rPositionHolds : RPositionPremise extractedRPosition
  padding : Feelite.DecimalPadding.RemovesZeros Feelite.ExactDecimalArithmeticSpec.coefficientValue
    feelite_decnum.decimal_factors.Uint256.remove_decimal_padding
  normalizeWordHolds : NormalizePremise
    feelite_decnum.U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
    (fun n : U64 => n.val) (fun _ => True)
  normalizeDoubleWordHolds : NormalizePremise
    feelite_decnum.U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
    (fun n : U128 => n.val) (fun _ => True)
  normalizeWideHolds : NormalizePremise normalizeWorkspace workspaceMagnitude WorkspaceDomain
  addWords : CarryWord feelite_decnum.core.num.U64.carrying_add
  subtractWords : BorrowWord feelite_decnum.core.num.U64.borrowing_sub
  multiplyAddWords : feelite_decnum.MulCarryContract

theorem premiseSet (r : RemainingPremises) : Contracts := by
  refine ⟨r.fromU32Holds, r.unsignedAbsHolds, ?_, r.firstMutHolds, r.iterCmpHolds,
    r.mapOrHolds, r.rPositionHolds, r.padding, combine_contract r.addWords r.subtractWords,
    feelite_decnum.mulActiveExactArithmetic r.multiplyAddWords, r.normalizeWordHolds,
    r.normalizeDoubleWordHolds, r.normalizeWideHolds⟩
  intro x factor carry
  obtain ⟨low, high, eq, value⟩ := r.multiplyAddWords x factor carry 0#u64
  exact ⟨low, high, eq, by simpa [ExactDecimalArithmeticCanonical.Words.radix, Nat.mul_comm] using value⟩

theorem canonical (r : RemainingPremises) :
    ∀ op a b, ∃ result, run op a b = .ok result ∧
      Correct (requiredValue op a b) (resultView result) :=
  ExactDecimalArithmeticProof.canonical_holds (premiseSet r)

theorem independent (r : RemainingPremises) :
    ExactDecimalArithmeticSpecIndependent.target (ExactDecimalArithmeticSpecEquivalence.independentKernel (fun op a b => do
      let r ← run op a b
      .ok (resultView r))) :=
  ExactDecimalArithmeticProof.independent_holds (premiseSet r)

theorem success (r : RemainingPremises) :
    ∀ op a b, (∃ stored, run op a b = .ok (.Ok stored)) ↔
      FitsStorage (requiredValue op a b) :=
  ExactDecimalArithmeticProof.success_holds (premiseSet r)

theorem representation (r : RemainingPremises) :
    ∀ op a b op' a' b', requiredValue op a b = requiredValue op' a' b' →
      run op a b = run op' a' b' :=
  ExactDecimalArithmeticProof.representation_holds (premiseSet r)

theorem kernel_with_exchange (r : RemainingPremises) :
    let f : ExactDecimalArithmeticSpec.Kernel := fun op a b => do
      let result ← ExactDecimalArithmeticSpec.run op a b
      .ok (ExactDecimalArithmeticSpec.resultView result)
    ExactDecimalArithmeticSpec.Target f ∧ ExactDecimalArithmeticSpecIndependent.target f := by
  have independentTarget := independent r
  rw [ExactDecimalArithmeticSpecEquivalence.independentKernel_eq] at independentTarget
  refine ⟨?_, independentTarget⟩
  intro op a b
  obtain ⟨result, run_eq, correct⟩ := canonical r op a b
  exact ⟨resultView result, by simp only [run_eq, Std.bind_ok], correct.1⟩

#print axioms premiseSet
#print axioms canonical
#print axioms independent
#print axioms success
#print axioms representation
#print axioms kernel_with_exchange
end Feelite.ExactArithmeticFromWords
