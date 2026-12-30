import MeanQuotientRunTail
import MeanAccumulatorTrim
import AggregateDigitStreamDigit
import AggregateDigitStreamAppend

namespace Feelite.MeanQuotientRun

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked)
open AggregateDecimalExpansionSpec (numerator)
open DecimalNormalization (NonzeroEnd)
open MeanQuotientRunSpec
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient

theorem loop_unfold (n : Divisor) (w : Buffer) (target : I64) (r : U64) (place : I64) :
    calculate_loop n w target r place = (do
      let step ← calculate_loop.body n target w r place
      match step with
        | cont (u, s, f) => calculate_loop n u target s f
        | done result => ok result) := by
  unfold calculate_loop
  rw [loop.eq_1]
  congr 1
  funext step
  rcases step with ⟨u, s, f⟩ | result <;> rfl

theorem loop_run (mul : AggregateDigitStreamSpec.Premise) {n : Divisor} {d : U64}
    (get : core.num.nonzero.NonZero.get word n = ok d)
    (w : Buffer) (target : I64) (r : U64) (place : I64)
    (trimmed : NonzeroEnd w.val) (bound : r.val < d.val) (above : target.val ≤ place.val) :
    ∃ v u f, calculate_loop n w target r place = ok (v, u, f) ∧
      NonzeroEnd v.val ∧ u.val < d.val ∧ target.val ≤ f.val ∧ f.val ≤ place.val ∧
      numerator w r d * 10 ^ (place.val - f.val).toNat = numerator v u d ∧
      (u = 0#u64 ∨ f = target ∨ 4 < v.val.length) := by
  rw [loop_unfold]
  by_cases step : r ≠ 0#u64 ∧ place > target ∧ w.val.length ≤ 4
  · obtain ⟨nz, more, width⟩ := step
    have lt : target.val < place.val := more
    have len : alloc.vec.Vec.len w ≤ 4#usize := width
    have next : I64.min ≤ place.val - 1 := by scalar_tac
    obtain ⟨f, sub, value⟩ := checked (I64.sub_spec (x := place) (y := 1#i64)
      (by scalar_tac) (by scalar_tac))
    change f.val = place.val - 1 at value
    have denom : (core.convert.num.FromU128U64.from d).val = d.val :=
      core.convert.num.FromU128U64.from_val_eq d
    obtain ⟨x, s, digit, small, less, rem⟩ := AggregateDigitStream.digit_correct r
      (core.convert.num.FromU128U64.from d) (by rwa [denom]) (by rw [denom]; unfold radix; scalar_tac)
    rw [denom] at less rem
    obtain ⟨a, append, amount, _⟩ := AggregateDigitStream.append_correct mul w x (by scalar_tac) small
    have h : numerator w r d * 10 = numerator a s d := by
      unfold numerator
      rw [amount]
      rw [Nat.add_mul, Nat.mul_comm r.val, rem]
      ring
    obtain ⟨v, u, g, run, trim, ub, lo, hi, num, stop⟩ := loop_run mul get a target s f
      (MeanAccumulatorTrim.append_trimmed mul append trimmed) less (by omega)
    refine ⟨v, u, g, ?_, trim, ub, lo, by omega, ?_, stop⟩
    · simp only [calculate_loop.body, bne_iff_ne.mpr nz, ite_true, more, len, get,
        Std.bind_ok, Std.lift, digit, Std.uncurry_apply_pair, append, sub]
      exact run
    · rw [show (place.val - g.val).toNat = (f.val - g.val).toNat + 1 by omega,
        pow_succ', ← Nat.mul_assoc, h, num]
  · refine ⟨w, r, place, ?_, trimmed, bound, above, le_rfl, by simp, ?_⟩
    · by_cases nz : r ≠ 0#u64
      · by_cases more : place > target
        · have len : ¬ alloc.vec.Vec.len w ≤ 4#usize := fun h => step ⟨nz, more, h⟩
          simp [calculate_loop.body, nz, more, len]
        · simp [calculate_loop.body, nz, more]
      · simp [calculate_loop.body, not_ne_iff.mp nz]
    · by_cases nz : r = 0#u64
      · exact Or.inl nz
      · by_cases more : place > target
        · exact Or.inr (Or.inr (lt_of_not_ge (fun width => step ⟨nz, more, width⟩)))
        · exact Or.inr (Or.inl (le_antisymm (le_of_not_gt more) above))
termination_by (place.val - target.val).toNat
decreasing_by omega

end Feelite.MeanQuotientRun
