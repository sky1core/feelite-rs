import DivisionLimbQuotientNarrow
import SignedSumAccumulatorLex

namespace Feelite.WordIterLex

open Aeneas Aeneas.Std
open DivisionCorePremises (WordIter RevWordIter cmpRevWords)
open private extractedIterCmp from DivisionCorePremises

def lexModel : RevWordIter → RevWordIter → Result Ordering := fun ⟨a⟩ ⟨b⟩ =>
  .ok (List.compareLex (fun x y => compare x.val y.val)
    a.slice.val.reverse b.slice.val.reverse)

def IterLexContract (cmp : RevWordIter → RevWordIter → Result Ordering) : Prop :=
  ∀ (a b : WordIter), a.i = 0 → b.i = 0 →
    a.slice.val.length = 4 → b.slice.val.length = 4 →
    cmp ⟨a⟩ ⟨b⟩ = lexModel ⟨a⟩ ⟨b⟩

/-- The extracted iterator's lexicographic behavior is a premise, not a proved implementation fact. -/
def IterLexPremise : Prop := IterLexContract extractedIterCmp

private theorem lexModel_eq_cmpRevWords (a b : WordIter)
    (h : a.slice.val.length = b.slice.val.length) :
    lexModel ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩ :=
  congrArg Result.ok (SignedSumAccumulator.lexical a.slice.val b.slice.val h)

theorem premise
    (iterator : IteratorOrder.IteratorCmpPremise
      @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default) : IterLexPremise :=
  fun a b leftStart rightStart leftWidth rightWidth =>
    (DivisionWordOrder.equalWidth iterator (SignedSumAccumulator.reference core.cmp.OrdU64) a b leftStart rightStart
      (leftWidth.trans rightWidth.symm)).trans
      (lexModel_eq_cmpRevWords a b (leftWidth.trans rightWidth.symm)).symm

theorem iter_cmp_of_lex : IterLexPremise → DivisionLimbQuotientNarrow.IterCmpPremise := by
  intro h a b ha hb hlenA hlenB
  exact (h a b ha hb hlenA hlenB).trans
    (lexModel_eq_cmpRevWords a b (hlenA.trans hlenB.symm))

theorem lexModel_satisfies_contract : IterLexContract lexModel := by
  intro a b ha hb hlenA hlenB
  rfl

theorem contractsJointlySatisfiable :
    ∃ cmp, IterLexContract cmp ∧
      (∀ (a b : WordIter), a.i = 0 → b.i = 0 →
        a.slice.val.length = 4 → b.slice.val.length = 4 →
        cmp ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩) := by
  refine ⟨lexModel, lexModel_satisfies_contract, ?_⟩
  intro a b _ _ ha hb
  exact lexModel_eq_cmpRevWords a b (ha.trans hb.symm)

#print axioms iter_cmp_of_lex
#print axioms contractsJointlySatisfiable

end Feelite.WordIterLex
