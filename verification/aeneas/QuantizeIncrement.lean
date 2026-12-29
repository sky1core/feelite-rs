import ExactCombineModular

namespace Feelite.RadixCombineChecked

open Aeneas Aeneas.Std
open feelite_decnum

theorem increment (add : CarryWord core.num.U64.carrying_add)
    (sub : BorrowWord core.num.U64.borrowing_sub) :
  ∀ (left right : Slice U64), left.val.length = 4 → right.val = [1#u64, 0#u64, 0#u64, 0#u64] →
    wordsValue left.val ≤ (radix ^ 4 - 1) / 10 →
    ∃ carry sum, radix_carry.combine_equal_width left right false = .ok (carry, sum) ∧
      sum.val.length = 4 ∧
      wordsValue sum.val = (wordsValue left.val + 1) % radix ^ 4 ∧
      carry = decide (radix ^ 4 ≤ wordsValue left.val + 1) := by
  intro a b ha hb _
  have result := addWords add sub a b ha (by simp [hb])
  have rightValue : wordsValue b.val = 1 := by rw [hb]; decide
  rw [rightValue] at result
  exact result

end Feelite.RadixCombineChecked
