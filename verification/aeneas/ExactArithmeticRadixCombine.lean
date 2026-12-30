import ExactCombineModular
import ExactDecimalArithmeticPremises

namespace Feelite.RadixCombineChecked
open Aeneas Aeneas.Std Result
open feelite_decnum

theorem repaired_both8 (word : WordArithmetic radix_carry.combine_word) :
    Feelite.ExactDecimalArithmeticPremises.CombinePremise (radix_carry.combine_equal_width) := by
  intro a b sub ha hb
  obtain ⟨last, r, hr, hl, hv, hf⟩ := repaired_modular word a b (ha.trans hb.symm) sub
  refine ⟨last, r, hr, hl.trans ha, ?_, ?_⟩
  · change wordsValue r.val = ((if sub then (wordsValue a.val : Int) - wordsValue b.val
        else (wordsValue a.val : Int) + wordsValue b.val) % (↑(radix ^ 8) : Int)).toNat
    simpa [ha] using hv
  · simpa [ha, Feelite.ExactDecimalArithmeticPremises.combined, Feelite.ExactDecimalArithmeticCanonical.Words.wordsValue,
      Feelite.ExactDecimalArithmeticCanonical.Words.radix, wordsValue, radix] using hf

theorem combine_contract
    (add : CarryWord feelite_decnum.core.num.U64.carrying_add)
    (sub : BorrowWord feelite_decnum.core.num.U64.borrowing_sub) :
    Feelite.ExactDecimalArithmeticPremises.CombinePremise radix_carry.combine_equal_width :=
  repaired_both8 (extractedWord_arithmetic add sub)

#print axioms combine_contract
end Feelite.RadixCombineChecked
