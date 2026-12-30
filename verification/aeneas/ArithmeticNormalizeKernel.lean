import ArithmeticNormalizePadding
import ExactArithmeticFromWords
import ArithmeticWordOrder

namespace Feelite.ArithmeticNormalizeKernel

open Aeneas Aeneas.Std
open ExactDecimalArithmeticPremises
open Feelite.RadixCombineChecked (CarryWord BorrowWord)
open Feelite.NormalizeExtractedBridge (exactPrimitives)

structure StandardLibraryContractsFor
    (firstMut : FirstMutFn) (iteratorCmp : IteratorOrder.IteratorCmpFn)
    (referenceCmp : IteratorOrder.ReferenceOrdFn)
    (addWord subtractWord : U64 → U64 → Bool → Result (U64 × Bool))
    (multiplyAddWord : CarryingMulAddFn) (trailingZeros : U64 → Result U32)
    (find : SliceSearch.Find U64) : Prop where
  first : WorkspaceFirstMutPremise firstMut
  iterator : IteratorOrder.IteratorCmpPremise iteratorCmp
  reference : IteratorOrder.ReferenceOrdAt referenceCmp core.cmp.OrdU64
  add : CarryWord addWord
  subtract : BorrowWord subtractWord
  multiply : ∀ x y c w, ∃ lo hi, multiplyAddWord x y c w = .ok (lo, hi) ∧
    lo.val + (2 ^ 64 : Nat) * hi.val = x.val * y.val + c.val + w.val
  trailing : ∀ w, ∃ n, trailingZeros w = .ok n ∧
    n.val ≤ 64 ∧ ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ n.val
  search : SliceSearch.LastIndex find

abbrev StandardLibraryContracts := StandardLibraryContractsFor
  feelite_decnum.core.slice.Slice.first_mut
  @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
  @feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp
  feelite_decnum.core.num.U64.carrying_add
  feelite_decnum.core.num.U64.borrowing_sub
  feelite_decnum.core.num.U64.carrying_mul_add
  feelite_decnum.core.num.U64.trailing_zeros
  ArithmeticWordSearch.find

theorem premises (p : StandardLibraryContracts) : ExactArithmeticFromWords.RemainingPremises := by
  have mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add := by
    intro x factor carry
    obtain ⟨low, high, run, value⟩ := p.multiply x factor carry 0#u64
    exact ⟨low, high, run, by simpa [ExactDecimalArithmeticCanonical.Words.radix, Nat.mul_comm] using value⟩
  have first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut := fun s _ => p.first s
  let _ : DecimalNormalizeExtract.ExternalFunctions := exactPrimitives
  have outer : @DecimalNormalization.OuterContractsFor exactPrimitives 8 :=
    ⟨p.trailing, ExactArithmeticStd.fromU32,
      WordDivisionModel.separate_of_traversal 8 rfl,
      WordDivisionModel.normalizationWidth_of_correspondence 8 WordDivisionTraversal.agrees,
      DecimalNormalization.trim_contract_of_search
        (@NormalizeWordSearch.premiseFor exactPrimitives p.search 8) ⟨rfl, fun _ _ => rfl⟩⟩
  exact ⟨ExactArithmeticStd.fromU32, ExactArithmeticStd.unsignedAbs, p.first,
    ArithmeticWordOrder.premise p.iterator p.reference,
    ⟨rfl, fun _ _ => rfl⟩, ArithmeticWordSearch.premise p.search,
    ArithmeticNormalizePadding.paddingHolds p.trailing p.search,
    ArithmeticNormalizePadding.normalizeWordHolds mul first,
    ArithmeticNormalizePadding.normalizeDoubleWordHolds p.trailing mul first,
    ArithmeticNormalizePadding.normalizeWorkspaceHolds outer mul first,
    p.add, p.subtract, p.multiply⟩

theorem kernel_contracts (p : StandardLibraryContracts) :
    let f : ExactDecimalArithmeticSpec.Kernel := fun op a b => do
      let result ← ExactDecimalArithmeticSpec.run op a b
      .ok (ExactDecimalArithmeticSpec.resultView result)
    ExactDecimalArithmeticSpec.Target f ∧ ExactDecimalArithmeticSpecIndependent.target f :=
  ExactArithmeticFromWords.kernel_with_exchange (premises p)

#print axioms kernel_contracts
end Feelite.ArithmeticNormalizeKernel
