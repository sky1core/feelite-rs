import LogSeriesBoundsSpec
import DivisionIncrement

namespace Feelite.LogSeriesBounds

open LogSeriesBoundsSpec DivisionCorePremises
open feelite_decnum.fixed_exp_log
open Aeneas Aeneas.Std
open DivisionProof (increment_slice_correct)

theorem build_interval (w : Words) (small : wordsValue w.val + 1 < radix ^ 7) :
    ∃ i, interval_const w = .ok i ∧ i.lo = w ∧ wordsValue i.hi.val = wordsValue w.val + 1 := by
  obtain ⟨carry, out, run, length, value⟩ := increment_slice_correct w.to_slice
  rw [Array.val_to_slice] at length value
  have width : w.val.length = 7 := w.property
  rw [width] at length value
  have noCarry : carry = false := by
    cases carry with
    | false => rfl
    | true =>
      change wordsValue out.val + radix ^ 7 = wordsValue w.val + 1 at value
      omega
  rw [noCarry] at run value
  refine ⟨⟨w, Array.from_slice w out⟩, ?_, rfl, ?_⟩
  · simp only [interval_const, outward, ↓reduceIte, Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (feelite_decnum.radix_carry.add_one w.to_slice) _ = _
    rw [run, Std.bind_ok]
    rfl
  · change wordsValue (Array.from_slice w out).val = wordsValue w.val + 1
    rw [Array.from_slice_val w out length]
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using value

end Feelite.LogSeriesBounds
