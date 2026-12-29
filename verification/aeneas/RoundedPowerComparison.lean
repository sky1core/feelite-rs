import RoundedPowerExtractedSpec
import WordIterLex
import Mathlib.Data.Fintype.Card

namespace Feelite.RoundedPowerComparison

open Aeneas Aeneas.Std
open RoundedPowerExtracted (CoreOrder CoreOrderFor DigitIter copyWithin)
open DivisionCorePremises (WordIter RevWordIter cmpRevWords)
open WordIterLex (lexModel IterLexContract)
open core.iter.traits.iterator (Iterator)
open core.iter.traits.collect (IntoIterator)

abbrev Comparator := ∀ {S I A J : Type}, Iterator S A → IntoIterator I A J →
  core.cmp.Ord A → S → I → Result Ordering

noncomputable def digits (cmp : Comparator) : DigitIter → DigitIter → Result Ordering :=
  let it := feelite_decnum.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
      U8)
  cmp it (IntoIterator.Blanket it) (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU8)

noncomputable def words (cmp : Comparator) : RevWordIter → RevWordIter → Result Ordering :=
  let it := feelite_decnum.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
      U64)
  cmp it (IntoIterator.Blanket it) (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)

def Joint (cmp : Comparator) (lt gt eq : Ordering → Result Bool)
    (thenWith : ∀ {F : Type}, core.ops.function.FnOnce F Unit Ordering → Ordering → F →
      Result Ordering)
    (copy : Slice U8 → core.ops.range.RangeTo Usize → Usize → Result (Slice U8)) : Prop :=
  CoreOrderFor lt gt eq thenWith (digits cmp) copy ∧ IterLexContract (words cmp) ∧
  ∀ (a b : WordIter), a.i = 0 → b.i = 0 →
    a.slice.val.length = 4 → b.slice.val.length = 4 →
    words cmp ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩

theorem extracted :
    Joint feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
      feelite_decnum.core.cmp.Ordering.is_lt feelite_decnum.core.cmp.Ordering.is_gt
      feelite_decnum.core.cmp.Ordering.is_eq feelite_decnum.core.cmp.Ordering.then_with
      copyWithin ↔
    CoreOrder ∧ WordIterLex.IterLexPremise ∧ DivisionLimbQuotientNarrow.IterCmpPremise := Iff.rfl

private def finite (t : UScalarTy) : UScalar t ≃ Fin (2 ^ t.numBits) :=
  ⟨fun x => x.bv.toFin, fun x => ⟨BitVec.ofFin x⟩, fun _ => rfl, fun _ => rfl⟩

private theorem different : U64 ≠ U8 := by
  intro h
  have e : Fin (2 ^ 64) ≃ Fin 256 :=
    (finite .U64).symm.trans ((Equiv.cast h).trans (finite .U8))
  have size := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin] at size
  exact (by decide : (2 : ℕ) ^ 64 ≠ 256) size

private noncomputable def compareAs {S I A : Type} (f : A → A → Result Ordering)
    (a : S) (b : I) : Result Ordering := by
  classical
  exact if ha : S = A then
    if hb : I = A then f (cast ha a) (cast hb b) else .fail .panic
  else .fail .panic

private def digitLex : DigitIter → DigitIter → Result Ordering := fun ⟨a⟩ ⟨b⟩ =>
  .ok (List.compareLex (fun x y => compare x.val y.val)
    a.slice.val.reverse b.slice.val.reverse)

theorem consistent : ∃ cmp lt gt eq thenWith copy, Joint cmp lt gt eq thenWith copy := by
  classical
  let cmp : Comparator := fun {S I A J} _ _ _ =>
    if A = U8 then compareAs digitLex else if A = U64 then compareAs lexModel
    else fun _ _ => .fail .panic
  have d : digits cmp = digitLex := by
    funext a b
    simp only [digits, cmp, ite_true, compareAs, ↓reduceDIte, cast_eq]
  have w : words cmp = lexModel := by
    funext a b
    simp only [words, cmp, different, ite_false, ite_true, compareAs, ↓reduceDIte, cast_eq]
  have joint {lt gt eq : Ordering → Result Bool}
      {thenWith : ∀ {F : Type}, core.ops.function.FnOnce F Unit Ordering → Ordering → F →
        Result Ordering}
      {copy : Slice U8 → core.ops.range.RangeTo Usize → Usize → Result (Slice U8)}
      (model : CoreOrderFor lt gt eq thenWith digitLex copy) :
      Joint cmp lt gt eq thenWith copy := by
    unfold Joint
    rw [d, w]
    refine ⟨model, WordIterLex.lexModel_satisfies_contract, ?_⟩
    intro a b _ _ ha hb
    exact congrArg Result.ok (SignedSumAccumulator.lexical a.slice.val b.slice.val (ha.trans hb.symm))
  exact ⟨@cmp, _, _, _, _, _, joint RoundedPowerExtracted.core_order_model⟩

#print axioms extracted
#print axioms consistent

end Feelite.RoundedPowerComparison
