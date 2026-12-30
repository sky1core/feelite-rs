import CoreWorld.ExactDecimalArithmeticPremises
import CoreWorld.DivisionCorePremises
import CoreWorld.DecimalQuantizationPremises
import CoreWorld.DecimalModuloPremises
import CoreWorld.IntegerProjectionPremises
import CorePadding
import NumberPadding
import WordDivisionTraversal

namespace Feelite.CoreDivision

open Aeneas Aeneas.Std
open feelite.Feelite
open feelite.feelite_decnum.div_word (div_word_in_place)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open PublicClassificationSpecIndependent (Decimal signedValue)

theorem quotient : DivisionCorePremises.DivWordPremise div_word_in_place := by
  intro words d len allowed
  obtain ⟨r, q, run, length, value, bound⟩ :=
    WordDivisionTraversal.divide words d (by rcases allowed with h | h <;> omega)
  exact ⟨r, q, run, length.trans len, value, bound⟩

theorem quantize : DecimalQuantizationPremises.DivWordPremise div_word_in_place := by
  rintro words d _ _ ⟨k, _, _, power⟩
  exact WordDivisionTraversal.divide words d (by rw [power]; positivity)

theorem integer : IntegerProjectionPremises.DivWordPremise div_word_in_place :=
  quantize

structure PaddingCalls : Prop where
  trailing : @DecimalNormalization.TrailingZerosContract NormalizeExtractedBridge.exactPrimitives
  widening : @DecimalNormalization.U32ToI128Contract NormalizeExtractedBridge.exactPrimitives
  search : SliceSearch.LastIndex DivisionWordSearch.find
  distance : ∀ e, ∃ gap, feelite.core.num.I64.abs_diff core.num.I64.MAX e = .ok gap ∧
    gap.val = (core.num.I64.MAX.val - e.val).natAbs
  widen : ∀ count : U32, count.val ≤ 255 →
    ∃ increment, feelite.I64.Insts.CoreConvertFromU32.from count = .ok increment ∧
      increment.val = (count.val : Int)

theorem PaddingCalls.contracts (c : PaddingCalls) : NumberPadding.Contracts := by
  refine ⟨?_, c.distance, c.widen⟩
  have same : PublicClassificationSpecIndependent.coefficientValue = ExactDecimalArithmeticSpec.coefficientValue := by
    funext coefficient
    unfold PublicClassificationSpecIndependent.coefficientValue ExactDecimalArithmeticSpec.coefficientValue
    generalize coefficient.val = words
    induction words with
    | nil => rfl
    | cons word tail ih =>
      simp only [PublicClassificationSpecIndependent.limbsValue, List.foldr_cons, ih]
  rw [same]
  exact CorePadding.padding c.trailing c.widening c.search

theorem withoutPadding (c : PaddingCalls) (d : Decimal) :
    ∃ n, FixedExactDecimal.without_padding d = .ok n ∧ signedValue n = signedValue d :=
  NumberPadding.withoutPadding c.contracts d

end Feelite.CoreDivision

#print axioms Feelite.CoreDivision.quotient
#print axioms Feelite.CoreDivision.quantize
#print axioms Feelite.CoreDivision.integer
#print axioms Feelite.CoreDivision.PaddingCalls.contracts
#print axioms Feelite.CoreDivision.withoutPadding
