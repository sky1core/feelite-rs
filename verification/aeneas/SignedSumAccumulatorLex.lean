import SignedSumAccumulatorSpec
import DivisionWordOrder

namespace Feelite.SignedSumAccumulator

open SignedSumAccumulatorSpec
open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue radix wordsValue_lt)

theorem lexical : LexStatement := Feelite.IteratorOrder.compare_reverse

theorem reference :
    Feelite.IteratorOrder.ReferenceOrdPremise @feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp :=
  fun _ _ _ => rfl

theorem comparison
    (iterator : Feelite.IteratorOrder.IteratorCmpPremise
      @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (equal : ∀ a b, feelite_decnum.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b =
      .ok (decide (a = b))) :
    Comparison where
  iterCmp a b leftStart rightStart width := by
    rw [lexical _ _ width]
    exact DivisionWordOrder.equalWidth iterator (reference core.cmp.OrdU64) a b leftStart rightStart width
  equal := equal

theorem shorter {a b : List U64} (hb : Normal b) (h : a.length < b.length) :
    wordsValue a < wordsValue b := by
  induction b using List.reverseRecOn with
  | nil => simp at h
  | append_singleton b y _ =>
    have hy : 1 ≤ y.val := Nat.pos_of_ne_zero (hb y (by simp))
    have lengths : a.length ≤ b.length := Nat.le_of_lt_succ (by simpa using h)
    rw [show wordsValue (b ++ [y]) = wordsValue b + radix ^ b.length * y.val from
      Feelite.IteratorOrder.words_snoc b y]
    calc
      wordsValue a < radix ^ a.length := wordsValue_lt a
      _ ≤ radix ^ b.length := Nat.pow_le_pow_right (by decide) lengths
      _ = radix ^ b.length * 1 := (Nat.mul_one _).symm
      _ ≤ radix ^ b.length * y.val := Nat.mul_le_mul_left _ hy
      _ ≤ _ := Nat.le_add_left ..

end Feelite.SignedSumAccumulator
