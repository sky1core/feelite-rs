import TranscendentalIntervalKernelSpec
import DivisionExtractedWords.ExactCombineBody

namespace Feelite.EqualWidthFromWords

open Aeneas Aeneas.Std feelite_decnum
open TranscendentalIntervalKernelSpec (Combine)

/-- The contract of the extracted equal-width loop follows from its scalar carry and
borrow contracts. The proof uses the checked mutable Zip replacement. -/
theorem combineFromWords
    (carry : RadixCombineChecked.CarryWord core.num.U64.carrying_add)
    (borrow : RadixCombineChecked.BorrowWord core.num.U64.borrowing_sub) :
    Combine radix_carry.combine_equal_width.byOp := by
  intro a b lengths
  have flagPower (flag : Bool) :
      DivisionCorePremises.radix ^ a.val.length * RadixCombineChecked.bit flag =
        (if flag then DivisionCorePremises.radix ^ a.val.length else 0) := by
    cases flag
    · exact Nat.mul_zero _
    · exact Nat.mul_one _
  have step := RadixCombineChecked.extractedWord_arithmetic carry borrow
  constructor
  · obtain ⟨flag, out, success, width, value⟩ :=
      RadixCombineChecked.repaired_correct step a b lengths false
    refine ⟨flag, out, success, width, ?_⟩
    change DivisionCorePremises.wordsValue out.val + DivisionCorePremises.radix ^ a.val.length *
      RadixCombineChecked.bit flag = DivisionCorePremises.wordsValue a.val +
      DivisionCorePremises.wordsValue b.val at value
    rwa [flagPower flag] at value
  · obtain ⟨flag, out, success, width, value⟩ :=
      RadixCombineChecked.repaired_correct step a b lengths true
    refine ⟨flag, out, success, width, ?_⟩
    change DivisionCorePremises.wordsValue out.val + DivisionCorePremises.wordsValue b.val =
      DivisionCorePremises.wordsValue a.val + DivisionCorePremises.radix ^ a.val.length *
      RadixCombineChecked.bit flag at value
    rwa [flagPower flag] at value

end Feelite.EqualWidthFromWords
