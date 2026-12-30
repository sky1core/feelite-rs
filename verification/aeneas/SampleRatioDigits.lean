import SampleRatioProbe
import AggregateDecimalExpansionExpand
import MeanQuotientRunBase
import MeanQuotientRunSpec

namespace Feelite.SampleRatioDigits

open Aeneas Aeneas.Std Result ControlFlow
open AggregateDigitStreamSpec (Steps)
open MeanQuotientRunSpec (Buffer)
open MeanQuotientRun (next_some next_none)
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio
open feelite_decnum.fixed_division.mean_quotient (decimal_digit_words append_stream_digit)

theorem loop_unfold (range : core.ops.range.Range I128) (w : Buffer) (r : U64) (d : U128) :
    prepare_radicand_loop range w r d = (do
      let step ← prepare_radicand_loop.body d range w r
      match step with
        | cont (range1, w1, r1) => prepare_radicand_loop range1 w1 r1 d
        | done result => ok result) := by
  unfold prepare_radicand_loop
  rw [loop.eq_1]
  congr 1
  funext step
  rcases step with ⟨range1, w1, r1⟩ | result <;> rfl

theorem loop_run {d : U128} (b : I128) :
    ∀ {k : Nat} {w : Buffer} {r : U64} {v : Buffer} {t : U64},
      Steps decimal_digit_words append_stream_digit d k w r v t →
      ∀ a : I128, b.val - a.val = k → prepare_radicand_loop ⟨a, b⟩ w r d = ok (v, t) := by
  intro k w r v t steps
  induction steps with
  | zero w r =>
    intro a gap
    rw [loop_unfold]
    unfold prepare_radicand_loop.body
    have stop := next_none a b (by omega)
    simp only [stop, Std.bind_ok, Std.uncurry_apply_pair]
  | @succ k w r x s u v t run grow _ ih =>
    intro a gap
    obtain ⟨a', next, value⟩ := next_some a b (by omega)
    rw [loop_unfold]
    unfold prepare_radicand_loop.body
    simp only [next, Std.bind_ok, run, grow, Std.uncurry_apply_pair]
    exact ih a' (by omega)

end Feelite.SampleRatioDigits
