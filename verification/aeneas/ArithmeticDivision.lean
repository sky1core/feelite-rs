import ArithmeticExchange
import ArithmeticWordOrder
import ArithmeticWordSearch
import ExactArithmeticWithNormalization
import LinkedArithmetic
import NormalizeArithmeticPrimitives
import NormalizeDivisionReference.NormalizeWordDivision
import NormalizeDivisionReference.NormalizeWordSearch

namespace Feelite.ArithmeticDivision

open Aeneas Aeneas.Std
open NormalizeExtractedBridge (exactPrimitives)
open WordDivisionModel
open LinkedArithmetic (Primitives kernel stored LinkedContent LinkedReturns)
open DecimalArithmetic (Successful)
open RestatementView (IsNarrow WideReads ValidSlots Run resultView)
open BoundarySpec DecimalStorage
open feelite_decnum.div_word (div_word div_word_in_place)

theorem separate : @DecimalNormalization.SeparateDivContractFor exactPrimitives 8 :=
  separate_of_traversal (ext := exactPrimitives) 8 rfl

theorem inPlace : @DecimalNormalization.InPlaceDivContractFor exactPrimitives 8 :=
  normalizationWidth_of_correspondence (ext := exactPrimitives) 8 WordDivisionTraversal.agrees

theorem same_prefix (w out : Slice U64) (d : U64)
    (positive : 0 < d.val) (fit : w.val.length ≤ out.val.length) :
    ∃ r q written, div_word_in_place w d = .ok (r, q) ∧
      div_word w d out = .ok (r, written) ∧ q.val.length = w.val.length ∧
      written.val = q.val ++ out.val.drop w.val.length := by
  obtain ⟨r, q, written, run, model, len, frame, _, _⟩ :=
    SeparateTraversal.result w out d positive fit
  have bound : q.length ≤ Usize.max := len.trans_le w.property
  refine ⟨r, Slice.from q bound, written, ?_, run, ?_, ?_⟩
  · change WordDivisionInPlace.div_word.div_word_in_place w d = .ok (r, Slice.from q bound)
    rw [WordDivisionTraversal.result w d positive, divWordModel, model, Std.bind_ok]
    simp only [Std.uncurry_apply_pair, dite_eq_left bound]
  · simpa only [Slice.from_val] using len
  · simpa only [Slice.from_val] using frame

open NormalizeExchange (Swap Exchanges)
open ExactArithmeticWithNormalization (mapOrHolds)

theorem normalization (swap : Swap) (exchange : Exchanges swap)
    (first : ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite_decnum.core.slice.Slice.first_mut)
    (multiply : ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (trailing : @DecimalNormalization.TrailingZerosContract exactPrimitives)
    (search : SliceSearch.LastIndex ArithmeticWordSearch.find) :
    ExactDecimalArithmeticPremises.NormalizePremise
      (@feelite_decnum.WithExchange.ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
        ⟨swap⟩)
      (fun words => ExactDecimalArithmeticPremises.wordsValue words.val) (fun _ => True) := by
  rw [feelite_decnum.WithExchange.normalization swap exchange]
  have search8 := @NormalizeWordSearch.premiseFor exactPrimitives search 8
  have trim := @DecimalNormalization.trim_contract_of_search exactPrimitives 8 search8 mapOrHolds
  have normalized := NormalizeArithmeticContract.actualNormalization_fromPrimitives trailing
    ExactArithmeticStd.fromU32 separate inPlace search8 mapOrHolds multiply (fun words _ => first words)
  have observe (words : Array U64 8#usize) (e : I128) (negative : Bool)
      (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64) :
      ∃ r, feelite_decnum.ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
        words e negative = .ok r ∧
        ExactDecimalArithmeticPremises.Correct
          (ExactDecimalArithmeticPremises.normalizationValue (fun w : Array U64 8#usize => ExactDecimalArithmeticPremises.wordsValue w.val)
            words e negative) (ExactDecimalArithmeticSpec.resultView r) ∧ ExactDecimalArithmeticPremises.WidthCanonical r := by
    obtain ⟨used, found, trimmed⟩ := trim words.to_slice (by simp [words.property])
    change feelite_decnum.payload.integer_words words.to_slice = .ok used at found
    rw [ExactDecimalArithmeticProof.slice_array_val] at trimmed
    have capacity : (8#usize).val = 8 := rfl
    have domain : ExactDecimalArithmeticPremises.WorkspaceDomain ⟨words, used⟩ :=
      ⟨by simpa only [words.property, capacity] using trimmed.1, trimmed.2.2⟩
    have magnitude : ExactDecimalArithmeticPremises.workspaceMagnitude ⟨words, used⟩ =
        ExactDecimalArithmeticPremises.wordsValue words.val := trimmed.value
    obtain ⟨r, run, _⟩ := normalized.1 ⟨words, used⟩ e negative domain lo hi
    obtain ⟨value, width⟩ := normalized.observed domain lo hi run
    refine ⟨r, ?_, ?_, width⟩
    · simpa only [feelite_decnum.ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize,
        Std.lift, Std.bind_ok, found] using run
    · simpa only [ExactDecimalArithmeticPremises.normalizationValue, magnitude] using value
  constructor
  · intro words e negative _ lo hi
    obtain ⟨r, run, value, _⟩ := observe words e negative lo hi
    exact ⟨r, run, value⟩
  · intro words e negative r _ lo hi run
    obtain ⟨expected, returned, _, width⟩ := observe words e negative lo hi
    exact Result.ok_injective (returned.symm.trans run) ▸ width

variable (first : ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite_decnum.core.slice.Slice.first_mut)
    (iterator : IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (reference : IteratorOrder.ReferenceOrdAt @feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
    (add : RadixCombineChecked.CarryWord feelite_decnum.core.num.U64.carrying_add)
    (subtract : RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub)
    (multiply : feelite_decnum.MulCarryContract)
    (trailing : @DecimalNormalization.TrailingZerosContract exactPrimitives)

include first iterator reference add subtract multiply trailing

theorem primitives (search : SliceSearch.LastIndex ArithmeticWordSearch.find) : Primitives :=
  ⟨first, iterator, reference, add, subtract, multiply, trailing, search⟩

theorem canonical (search : SliceSearch.LastIndex ArithmeticWordSearch.find) :
    BoundaryFinalStatementTypes.OperandSearch →
    ∀ op a b, ∃ r, feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op a b = .ok r ∧
      feelite.Feelite.ExactDecimalArithmeticPremises.Correct (feelite.Feelite.ExactDecimalArithmeticSpec.requiredValue op a b) (resultView r) :=
  LinkedArithmetic.canonical (primitives first iterator reference add subtract multiply trailing search)

theorem success_iff (search : SliceSearch.LastIndex ArithmeticWordSearch.find) :
    BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    ∀ slots span label op a b,
      let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
      let run := stored slots span label op a b
      (Successful run q → (IsNarrow a ∧ IsNarrow b ∨ WideReads) → Fits 76 q) ∧
      (Fits 76 q → ValidSlots slots → (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        LinkedContent op a b →
        Run (LinkedReturns slots op a b) run (fun (out, next) =>
          ∃ n, out = .Ok n ∧ Holds (RestatementView.stored n) q ∧
            Canonical (RestatementView.stored n).1 ∧ ValidSlots next)) :=
  LinkedArithmetic.success_iff (primitives first iterator reference add subtract multiply trailing search)

open ExactDecimalArithmeticSpec (requiredValue FitsStorage)

theorem kernel_result (search : SliceSearch.LastIndex ArithmeticWordSearch.find) :
    let f : ExactDecimalArithmeticSpec.Kernel := fun op a b => do
      let r ← ExactDecimalArithmeticSpec.run op a b
      .ok (ExactDecimalArithmeticSpec.resultView r)
    ExactDecimalArithmeticSpec.Target f ∧
    ExactDecimalArithmeticSpecIndependent.target f ∧
    (∀ op a b, ∃ r, f op a b = .ok r ∧
      ExactDecimalArithmeticPremises.Correct (requiredValue op a b) r) ∧
    (∀ op a b, (∃ result, f op a b = .ok (.Ok result)) ↔ FitsStorage (requiredValue op a b)) ∧
    ∀ op a b op' a' b', requiredValue op a b = requiredValue op' a' b' →
      f op a b = f op' a' b' := by
  let p : ExactArithmeticWithNormalization.RemainingPremises :=
    ⟨first, iterator, reference, add, subtract, multiply, trailing, search⟩
  dsimp only
  have canonical := ExactArithmeticWithNormalization.canonical p
  refine ⟨(ArithmeticNormalizeKernel.kernel_contracts p).1,
    (ArithmeticNormalizeKernel.kernel_contracts p).2, ?_, ?_, ?_⟩
  · intro op a b
    obtain ⟨r, run, correct⟩ := canonical op a b
    exact ⟨ExactDecimalArithmeticSpec.resultView r, by simp only [run, Std.bind_ok], correct⟩
  · intro op a b
    obtain ⟨r, run, _⟩ := canonical op a b
    rw [← ExactArithmeticWithNormalization.success p op a b]
    simp only [run, Std.bind_ok, Result.ok.injEq]
    cases r with
    | Ok d => exact ⟨fun _ => ⟨d, rfl⟩, fun _ => ⟨ExactDecimalArithmeticSpec.toFixed d, rfl⟩⟩
    | Err e => simp [ExactDecimalArithmeticSpec.resultView]
  · intro op a b op' a' b' same
    simp only [ExactArithmeticWithNormalization.representation p op a b op' a' b' same]

theorem kernel_with_exchange (search : SliceSearch.LastIndex ArithmeticWordSearch.find)
    (swap : Swap) (exchange : Exchanges swap) :
    let extracted := @feelite_decnum.WithExchange.fixed_exact.normalized.exact_arithmetic ⟨swap⟩
    let f : ExactDecimalArithmeticSpec.Kernel := fun op a b => do
      let r ← ExactDecimalArithmeticSpec.withOperands extracted op a b
      .ok (ExactDecimalArithmeticSpec.resultView r)
    extracted = feelite_decnum.fixed_exact.normalized.exact_arithmetic ∧
      ExactDecimalArithmeticSpec.Target f ∧ ExactDecimalArithmeticSpecIndependent.target f := by
  dsimp only
  rw [feelite_decnum.WithExchange.kernel swap exchange]
  have h := kernel_result first iterator reference add subtract multiply trailing search
  exact ⟨rfl, h.1, h.2.1⟩

end Feelite.ArithmeticDivision

#print axioms Feelite.ArithmeticDivision.separate
#print axioms Feelite.ArithmeticDivision.inPlace
#print axioms Feelite.ArithmeticDivision.same_prefix
#print axioms Feelite.ArithmeticDivision.primitives
#print axioms Feelite.ArithmeticDivision.canonical
#print axioms Feelite.ArithmeticDivision.success_iff
#print axioms Feelite.ArithmeticDivision.kernel_result
#print axioms Feelite.ArithmeticDivision.normalization
#print axioms Feelite.ArithmeticDivision.kernel_with_exchange
