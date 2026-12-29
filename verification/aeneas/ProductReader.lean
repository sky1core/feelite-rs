import ProductDispatch
import ProductArithmetic
import ProductLoops
import SumFinish
import SumReader

namespace Feelite.ProductReader

open Aeneas Aeneas.Std RestatementView
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef FixedExactDecimal)
open OperandCall.value (Value)

noncomputable abbrev project := ProductDispatch.projection

noncomputable abbrev reader :=
  StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Value) project

noncomputable abbrev copy :=
  StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreCloneClone
    (StackExtract.core.slice.iter.Iter.Insts.CoreCloneClone Value)
    StackExtract.eval.builtin_aggregate.product.closure.Insts.CoreCloneClone

noncomputable abbrev operands := ProductDispatch.operands

def OperandFor (d : FixedExactDecimal) (o : ExactDecimalRef) : Prop :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative = .ok o

end Feelite.ProductReader

namespace Feelite.ProductReader

open Aeneas Aeneas.Std RestatementView
open OperandCall.value (Value)
open feelite.number (Number)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef FixedExactDecimal)

noncomputable abbrev input := core.iter.traits.collect.IntoIterator.Blanket reader
abbrev Mapping := SumReader.FilterOf ExactDecimalRef

def Copies : Prop := IteratorItems.CloneYields copy input

def Checks.read : Prop :=
  BoundaryFinalStatementTypes.OperandSearch →
  Mapping → Copies → ∀ (s : Slice Value) (first : Number) (xs : List Number),
    SumReader.Numbers s (first :: xs) →
    (WideReads ∨ IsNarrow first ∧ ∀ n ∈ xs, IsNarrow n) →
    ∃ src rows firstRef refs copied, operands s = .ok src ∧
      reader.next src = .ok (some firstRef, rows) ∧ copy.clone rows = .ok copied ∧
      IteratorItems.Yields input rows refs ∧ IteratorItems.Yields input copied refs ∧ OperandFor (stored first).1 firstRef ∧
      List.Forall₂ OperandFor (xs.map (Prod.fst ∘ stored)) refs

theorem read : Checks.read := by
  intro search mapping copies s first xs nums reads
  obtain ⟨src, rows, firstRef, refs, made, head, items, firstOperand, each⟩ :=
    ProductDispatch.parts search mapping s first xs nums reads
  have operandsOfStored {ns : List Number} {refs : List ExactDecimalRef}
      (related : List.Forall₂ ProductDispatch.OperandFor ns refs) :
      List.Forall₂ OperandFor (ns.map (Prod.fst ∘ stored)) refs := by
    induction related with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  obtain ⟨copied, cloneRun, copiedItems⟩ := copies rows refs items
  exact ⟨src, rows, firstRef, refs, copied, made, head, cloneRun, items, copiedItems, firstOperand,
    operandsOfStored each⟩

noncomputable section

abbrev Prefixed := Option ExactDecimalRef × SumReader.Filtered

impl_def prefixedReader : core.iter.traits.iterator.Iterator Prefixed ExactDecimalRef := {
  next := fun
    | (some first, rows) => .ok (some first, (none, rows))
    | (none, rows) => do
      let (next, tail) ← reader.next rows
      .ok (next, (none, tail))
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default prefixedReader
}

noncomputable def prefixedCopy : core.clone.Clone Prefixed where
  clone p := do
    let rows ← copy.clone p.2
    .ok (p.1, rows)

def firstPrefixed : Prop :=
  ∀ first rows, prefixedReader.next (some first, rows) = .ok (some first, (none, rows))

def firstFromValues : Prop :=
  BoundaryFinalStatementTypes.OperandSearch → Mapping → Copies → ∀ (s : Slice Value) (first : Number) (xs : List Number) v vs,
    SumReader.Numbers s (first :: xs) → stored first = v → vs = xs.map stored →
    (WideReads ∨ IsNarrow first ∧ ∀ n ∈ xs, IsNarrow n) →
    ∃ src rows firstRef refs copied, operands s = .ok src ∧
      reader.next src = .ok (some firstRef, rows) ∧ copy.clone rows = .ok copied ∧
      IteratorItems.Yields input rows refs ∧ IteratorItems.Yields input copied refs ∧ OperandFor v.1 firstRef ∧
      List.Forall₂ OperandFor (vs.map Prod.fst) refs

open AggregateRestatement (toRational)

def ResultOf.kernel : Prop :=
  ∀ (first : FixedExactDecimal) (rows : SumReader.Filtered) (xs : List FixedExactDecimal)
    (refs : List ExactDecimalRef),
    (∃ copied, copy.clone rows = .ok copied ∧ IteratorItems.Yields input copied refs) →
    IteratorItems.Yields input rows refs →
    List.Forall₂ OperandFor xs refs → xs.length < 2 ^ 63 →
    ∃ firstRef r, OperandFor first firstRef ∧
      prefixedReader.next (some firstRef, rows) = .ok (some firstRef, (none, rows)) ∧
      StackExtract.feelite_decnum.fixed_exact.product.fixed_product
        prefixedReader prefixedCopy (some firstRef, rows) = .ok r ∧
      SumBoundary.StoredView ((first :: xs).map RestatementView.value).prod r

def Checks.kernel : Prop :=
  BoundaryFinalStatementTypes.OperandSearch → ExactProductSpec.Premises → ResultOf.kernel

def Checks.kernelFromWords : Prop :=
  BoundaryFinalStatementTypes.OperandSearch → Arithmetic → ResultOf.kernel

def ResultOf.result : Prop :=
  ∀ (s : Slice Value) (first : Number) (xs : List Number) v vs,
    SumReader.Numbers s (first :: xs) → stored first = v → vs = xs.map stored →
    (WideReads ∨ IsNarrow first ∧ ∀ n ∈ xs, IsNarrow n) →
    xs.length < 2 ^ 63 →
    ∃ src rows firstRef r, operands s = .ok src ∧ reader.next src = .ok (some firstRef, rows) ∧
      StackExtract.feelite_decnum.fixed_exact.product.fixed_product reader copy src = .ok r ∧
      SumBoundary.StoredView ((v :: vs).map AggregateRestatement.toRational).prod r

def Checks.result : Prop :=
  BoundaryFinalStatementTypes.OperandSearch → Mapping → Copies → ExactProductSpec.Premises → ResultOf.result

def StoredStreamFor {I : Type} (runReader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (runCopy : core.clone.Clone I) : Prop :=
  ∀ (first : FixedExactDecimal) (xs : List FixedExactDecimal) src firstRef refs,
    OperandFor first firstRef → List.Forall₂ OperandFor xs refs →
    (∀ rest, runReader.next src = .ok (some firstRef, rest) →
      ∃ copied, runCopy.clone rest = .ok copied ∧
        IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket runReader) copied refs) →
    IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket runReader)
      src (firstRef :: refs) → xs.length < 2 ^ 63 →
    ∃ result, StackExtract.feelite_decnum.fixed_exact.product.fixed_product
      runReader runCopy src = .ok result ∧
      SumBoundary.StoredView ((first :: xs).map RestatementView.value).prod result

abbrev StoredStream := StoredStreamFor reader copy

def evaluatorResult :
    core.result.Result feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite_decnum.fixed_exact.normalized.FixedExactError →
    core.result.Result feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite.feelite_decnum.fixed_exact.normalized.FixedExactError
  | .Ok (.Narrow d) => .Ok (.Narrow ⟨d.coefficient, d.exponent, d.negative⟩)
  | .Ok (.Wide d) => .Ok (.Wide d)
  | .Err .Unrepresentable => .Err .Unrepresentable

def KernelLink : Prop :=
  ∀ {I : Type} (read : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (clone : core.clone.Clone I) (src : I) r,
    feelite_decnum.fixed_exact.product.fixed_product read clone src = .ok r →
    StackExtract.feelite_decnum.fixed_exact.product.fixed_product read clone src =
      .ok (evaluatorResult r)

private theorem normalize_product :
    @StackExtract.ProductExtraction.fixed_exact.normalized.normalize =
      @feelite_decnum.fixed_exact.normalized.normalize := by
  funext C inst coefficient exponent negative
  simp only [StackExtract.ProductExtraction.fixed_exact.normalized.normalize,
    feelite_decnum.fixed_exact.normalized.normalize, Std.lift, Std.bind_ok]
  congr 1
  funext zero
  split
  · rfl
  · split
    · congr 1
      funext offset
      congr 1
      funext cast
      congr 1
      funext converted
      congr 1
      funext flow
      cases flow with
      | Continue _ =>
        simp [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
        rfl
      | Break _ =>
        simp [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
    · rfl

private theorem once_iterator (T : Type) :
    StackExtract.ProductExtraction.core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator T =
      feelite_decnum.core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator T := by
  rfl

private theorem divide_product :
    @feelite.feelite_decnum.div_word.div_word = @feelite_decnum.div_word.div_word := by
  rfl

private theorem divide_product_in_place :
    @feelite.feelite_decnum.div_word.div_word_in_place =
      @feelite_decnum.div_word.div_word_in_place := by
  rfl

open StackExtract.ProductExtraction in
private theorem extracted_product {I : Type}
    (read : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (clone : core.clone.Clone I) (src : I) :
    StackExtract.ProductExtraction.fixed_exact.product.fixed_product read clone src =
      feelite_decnum.fixed_exact.product.fixed_product read clone src := by
  have word : U64.Insts.Feelite_decnumFixed_exactProductProductWorkspace =
      feelite_decnum.U64.Insts.Feelite_decnumFixed_exactProductProductWorkspace := by
    unfold U64.Insts.Feelite_decnumFixed_exactProductProductWorkspace
      feelite_decnum.U64.Insts.Feelite_decnumFixed_exactProductProductWorkspace
    congr 1
    funext c e n
    change StackExtract.ProductExtraction.fixed_exact.normalized.normalize _ c e n = _
    rw [normalize_product]
    rfl
  have doubleWord : U128.Insts.Feelite_decnumFixed_exactProductProductWorkspace =
      feelite_decnum.U128.Insts.Feelite_decnumFixed_exactProductProductWorkspace := by
    unfold U128.Insts.Feelite_decnumFixed_exactProductProductWorkspace
      feelite_decnum.U128.Insts.Feelite_decnumFixed_exactProductProductWorkspace
    congr 1
    funext c e n
    change StackExtract.ProductExtraction.fixed_exact.normalized.normalize _ c e n = _
    rw [normalize_product]
    rfl
  have factored : fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace =
      feelite_decnum.fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace := by
    unfold fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace
      feelite_decnum.fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace
    congr 1
    funext c e n
    simp only [
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish,
      feelite_decnum.fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish,
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish_loop,
      feelite_decnum.fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish_loop,
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish_loop.body,
      feelite_decnum.fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.finish_loop.body,
      normalize_product]
    rfl
  simp only [
    fixed_exact.product.fixed_product, feelite_decnum.fixed_exact.product.fixed_product,
    fixed_exact.product.fixed_product_loop, feelite_decnum.fixed_exact.product.fixed_product_loop,
    fixed_exact.product.fixed_product_loop.body, feelite_decnum.fixed_exact.product.fixed_product_loop.body,
    word, doubleWord, factored, normalize_product, once_iterator]
  rfl

private theorem kernel_link : KernelLink := by
  intro I read clone src r run
  unfold StackExtract.feelite_decnum.fixed_exact.product.fixed_product
  rw [extracted_product, run, Std.bind_ok]
  rfl

def OperandLink : Prop :=
  ∀ d r, OperandFor d r → ProductLoops.OperandValue r d

open private number_search from BoundaryFinalStatementTypes in
open private extractedRPosition from DivisionCorePremises in
private theorem operand_link_of_search (search : BoundaryFinalStatementTypes.OperandSearch)
    (arithmetic : ExactProductSpec.ArithmeticPremises) : OperandLink := by
  intro d r h
  let s := d.coefficient.to_slice
  let it : DivisionCorePremises.WordIter := ⟨s, 0⟩
  have size : s.val.length ≤ 8 := by simp [s, d.coefficient.property]
  obtain ⟨i, rest, model, _, _⟩ :=
    SliceSearch.walk (· != 0#u64) SliceSearch.val_zero_iff_bne_false
      SliceSearch.nonzeroFromBack_walks s
  obtain ⟨_, coreRun⟩ := number_search search it rfl size i rest model
  obtain ⟨_, wordRun⟩ := arithmetic.search it rfl i rest model
  have words : feelite.feelite_decnum.payload.integer_words s =
      feelite_decnum.payload.integer_words s := by
    unfold feelite.feelite_decnum.payload.integer_words feelite_decnum.payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    change Std.bind (NumberMagnitude.extractedRPosition it) _ =
      Std.bind (extractedRPosition it) _
    simp only [coreRun, wordRun, Std.bind_ok, Std.uncurry_apply_pair]
    cases i <;> rfl
  unfold OperandFor at h
  unfold ProductLoops.OperandValue
  simpa only [ExactDecimalRef.from_wide, ExactDecimalRef.from_words,
    feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide,
    feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words,
    Std.lift, Std.bind_ok, words, s] using h

private theorem stored_of_link (operands : OperandLink) (link : KernelLink)
    (lib : ExactProductSpec.Premises) {I : Type}
    (runReader : core.iter.traits.iterator.Iterator I ExactDecimalRef) (runCopy : core.clone.Clone I) :
    StoredStreamFor runReader runCopy := by
  intro first xs src firstRef refs head tail copied yields size
  have related {ds : List FixedExactDecimal} {rs : List ExactDecimalRef}
      (h : List.Forall₂ OperandFor ds rs) : List.Forall₂ ProductLoops.OperandValue rs ds := by
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons (operands _ _ h) ih
  obtain ⟨r, run, correct⟩ :=
    ProductLoops.stored runReader runCopy lib first src xs firstRef refs
      (operands _ _ head) (related tail) copied yields size
  refine ⟨evaluatorResult r, link runReader runCopy src r run, ?_⟩
  have values : List.map RestatementView.value (first :: xs) = List.map DivisionSpec.exactValue (first :: xs) :=
    List.map_congr_left (fun d _ => (SumLink.decimal_value d).symm)
  rw [values]
  cases r with
  | Ok d => cases d <;> exact correct
  | Err e => cases e; exact correct

private theorem kernel_of_stream
    (search : BoundaryFinalStatementTypes.OperandSearch)
    (stream : ExactProductSpec.Premises → StoredStreamFor prefixedReader prefixedCopy) :
    ExactProductSpec.Premises → ResultOf.kernel := by
  intro lib first rows xs refs copied tail related size
  obtain ⟨firstRef, firstOperand⟩ := BoundaryFinalStatementTypes.operand_returns search first
  have prefixYield {rs : List ExactDecimalRef} {state : SumReader.Filtered}
      (yielded : IteratorItems.Yields input state rs) :
      IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket prefixedReader)
        (none, state) rs := by
    induction rs generalizing state with
    | nil =>
      obtain ⟨next, run⟩ := yielded
      change reader.next state = .ok (none, next) at run
      refine ⟨(none, next), ?_⟩
      simp only [prefixedReader, run, Std.bind_ok, Std.uncurry_apply_pair]
    | cons x ys ih =>
      obtain ⟨next, run, rest⟩ := yielded
      change reader.next state = .ok (some x, next) at run
      refine ⟨(none, next), ?_, ih rest⟩
      simp only [prefixedReader, run, Std.bind_ok, Std.uncurry_apply_pair]
  obtain ⟨copiedRows, cloneRun, copiedItems⟩ := copied
  have copiedTail rest (run : prefixedReader.next (some firstRef, rows) = .ok (some firstRef, rest)) :
      ∃ cloned, prefixedCopy.clone rest = .ok cloned ∧
        IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket prefixedReader) cloned refs := by
    have eq := (Prod.mk.inj (Result.ok_injective run)).2
    rw [← eq]
    refine ⟨(none, copiedRows), ?_, prefixYield copiedItems⟩
    change Std.bind (copy.clone rows) (fun tail => .ok (none, tail)) = .ok (none, copiedRows)
    rw [cloneRun, Std.bind_ok]
  obtain ⟨r, run, correct⟩ :=
    stream lib first xs (some firstRef, rows) firstRef refs firstOperand related copiedTail
      ⟨(none, rows), rfl, prefixYield tail⟩ size
  exact ⟨firstRef, r, firstOperand, rfl, run, correct⟩

private theorem kernel_of_link (link : KernelLink) : Checks.kernel := by
  intro search
  exact kernel_of_stream search (fun lib =>
    stored_of_link (operand_link_of_search search lib.1) link lib prefixedReader prefixedCopy)

private theorem kernel_from_words_of_link (link : KernelLink) : Checks.kernelFromWords :=
  fun search arithmetic => kernel_of_link link search (premises arithmetic)

private theorem result_of_stored (kernel : ExactProductSpec.Premises → StoredStream) : Checks.result := by
  intro search mapping copies lib s first xs v vs nums firstStored restStored reads size
  subst v
  subst vs
  obtain ⟨src, rows, firstRef, refs, copied, made, head, cloneRun, yielded, copiedItems,
    firstOperand, operands⟩ := read search mapping copies s first xs nums reads
  have copyRest rest (step : reader.next src = .ok (some firstRef, rest)) :
      ∃ cloned, copy.clone rest = .ok cloned ∧ IteratorItems.Yields input cloned refs := by
    rw [head] at step
    have same := (Prod.mk.inj (Result.ok_injective step)).2
    subst rest
    exact ⟨copied, cloneRun, copiedItems⟩
  obtain ⟨r, returned, correct⟩ := kernel lib (stored first).1
    (xs.map (Prod.fst ∘ stored)) src firstRef refs firstOperand operands copyRest
    ⟨rows, head, yielded⟩ (by simpa only [List.length_map] using size)
  refine ⟨src, rows, firstRef, r, made, head, returned, ?_⟩
  simpa only [List.map_cons, List.map_map, Function.comp_def, toRational] using correct

private theorem result_of_link (link : KernelLink) : Checks.result := by
  intro search
  exact result_of_stored (fun lib =>
    stored_of_link (operand_link_of_search search lib.1) link lib reader copy) search

theorem kernel : Checks.kernel := kernel_of_link kernel_link

theorem kernelFromWords : Checks.kernelFromWords := kernel_from_words_of_link kernel_link

theorem result : Checks.result := result_of_link kernel_link

end
end Feelite.ProductReader

#print axioms Feelite.ProductReader.kernel
#print axioms Feelite.ProductReader.kernelFromWords
