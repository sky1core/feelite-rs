import AggregateDecimalExpansionSpec
import DivisionIncrement

namespace Feelite.AggregateDecimalExpansion

open Aeneas Aeneas.Std
open AggregateDecimalExpansionSpec
open AggregateDigitStreamSpec (Words)
open AggregateDecimalDownshiftSpec (rounded)
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked increment_slice_correct words_append words_cons words_nil)

theorem carry : CarryStatement := by
  intro v inc room
  cases inc with
  | false =>
    exact ⟨v, rfl, rfl, Nat.le_succ _⟩
  | true =>
    obtain ⟨overflow, s, run, size, value⟩ := increment_slice_correct v.slice
    change s.val.length = v.val.length at size
    change wordsValue s.val + (if overflow then radix ^ v.val.length else 0) =
      wordsValue v.val + 1 at value
    cases overflow with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at value
      exact ⟨⟨s⟩, ⟨false, s, run, rfl⟩, value, size.le.trans (Nat.le_succ _)⟩
    | true =>
      have space : (⟨s⟩ : Words).val.length < Usize.max := size.trans_lt room
      obtain ⟨out, pushed, data⟩ := checked (alloc.vec.Vec.push_spec (⟨s⟩ : Words) 1#u64 space)
      change out.val = s.val ++ [1#u64] at data
      refine ⟨out, ⟨true, s, run, pushed⟩, ?_, ?_⟩
      · change wordsValue out.val = wordsValue v.val + 1
        rw [data, words_append, words_cons, words_nil, Nat.mul_zero, Nat.add_zero,
          show (1#u64).val = 1 by rfl, Nat.mul_one, size]
        exact value
      · rw [data, List.length_append, size]
        exact Nat.le_refl _

end Feelite.AggregateDecimalExpansion
