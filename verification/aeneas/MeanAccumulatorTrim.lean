import MeanQuotientProof
import TrailingZeroWords
import AggregateDecimalExpansionCarry

namespace Feelite.MeanAccumulatorTrim

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked multiply_add_correct increment_slice_correct)
open Feelite.DecimalNormalization (NonzeroEnd)
open AggregateDigitStreamSpec (Words Steps)
open AggregateDecimalExpansionSpec (Applied Expansion)
open MeanQuotientSpec (Start Down Up Path)
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient (decimal_digit_words append_stream_digit)

theorem value_concat (xs : List U64) (x : U64) :
    wordsValue (xs ++ [x]) = wordsValue xs + radix ^ xs.length * x.val := by
  rw [DivisionProof.words_append]
  simp [wordsValue]

theorem nonzeroEnd_iff (xs : List U64) :
    NonzeroEnd xs ↔ xs = [] ∨ radix ^ (xs.length - 1) ≤ wordsValue xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · simp [NonzeroEnd]
  · have low := DivisionCorePremises.wordsValue_lt ys
    have pos : 0 < radix ^ ys.length := Nat.pow_pos (by decide)
    simp only [NonzeroEnd, List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq, forall_eq', List.append_eq_nil_iff, List.cons_ne_nil,
      and_false, false_or, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      value_concat]
    constructor
    · intro nz
      have : 1 ≤ y.val := Nat.pos_of_ne_zero nz
      nlinarith
    · intro le zero
      rw [zero] at le
      omega

theorem push_val {v out : Words} {x : U64} (run : alloc.vec.Vec.push v x = .ok out) :
    out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [Result.ok.injEq] at run
    rw [← run]
    simp
  · simp at run

theorem append_trimmed (mul : AggregateDigitStreamSpec.Premise) {w u : Words} {x : U64}
    (run : append_stream_digit w x = .ok u) (trimmed : NonzeroEnd w.val) : NonzeroEnd u.val := by
  obtain ⟨carry, out, product, size, value⟩ := multiply_add_correct mul w.slice 10#u64 x
  change out.val.length = w.val.length at size
  change wordsValue out.val + carry.val * radix ^ w.val.length =
    wordsValue w.val * 10 + x.val at value
  simp only [append_stream_digit, alloc.vec.Vec.deref_mut, Std.lift, Std.bind_ok] at run
  change Std.bind (feelite_decnum.radix_carry.multiply_add w.slice 10#u64 x)
    (fun (c, s) => if c != 0#u64 then alloc.vec.Vec.push ⟨s⟩ c else .ok ⟨s⟩) = .ok u at run
  rw [product, Std.bind_ok] at run
  dsimp only at run
  by_cases zero : carry = 0#u64
  · subst carry
    simp only [show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] at value
    rw [ite_eq_right (by simp), Result.ok.injEq] at run
    rw [← run]
    change NonzeroEnd out.val
    rw [nonzeroEnd_iff] at trimmed ⊢
    rcases trimmed with empty | large
    · left
      exact List.eq_nil_of_length_eq_zero (by rw [size, empty]; rfl)
    · right
      rw [size, value]
      omega
  · rw [ite_eq_left (bne_iff_ne.mpr zero)] at run
    have data := push_val run
    change u.val = out.val ++ [carry] at data
    intro last final
    rw [data, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at final
    rw [← final]
    exact fun h => zero ((UScalar.eq_equiv ..).mpr h)

theorem steps_trimmed (mul : AggregateDigitStreamSpec.Premise) {d : U128} {k : Nat} {w v : Words} {r t : U64}
    (steps : Steps decimal_digit_words append_stream_digit d k w r v t)
    (trimmed : NonzeroEnd w.val) : NonzeroEnd v.val := by
  induction steps with
  | zero w r => exact trimmed
  | succ _ append _ ih => exact ih (append_trimmed mul append trimmed)

theorem applied_trimmed {v out : Words} {inc : Bool} (applied : Applied v inc out)
    (trimmed : NonzeroEnd v.val) : NonzeroEnd out.val := by
  unfold Applied at applied
  cases inc with
  | false =>
    rw [ite_eq_right (by simp)] at applied
    rw [applied]
    exact trimmed
  | true =>
    rw [ite_eq_left rfl] at applied
    obtain ⟨carry, s, run, rest⟩ := applied
    obtain ⟨overflow, s', run', size, value⟩ := increment_slice_correct v.slice
    rw [run, Result.ok.injEq, Prod.mk.injEq] at run'
    obtain ⟨rfl, rfl⟩ := run'
    change s.val.length = v.val.length at size
    change wordsValue s.val + (if carry then radix ^ v.val.length else 0) =
      wordsValue v.val + 1 at value
    cases carry with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at value rest
      rw [rest]
      change NonzeroEnd s.val
      rw [nonzeroEnd_iff] at trimmed ⊢
      rcases trimmed with empty | large
      · left
        exact List.eq_nil_of_length_eq_zero (by rw [size, empty]; rfl)
      · right
        rw [size, value]
        omega
    | true =>
      rw [ite_eq_left rfl] at rest
      have data := push_val rest
      change out.val = s.val ++ [1#u64] at data
      intro last final
      rw [data, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at final
      rw [← final]
      decide

theorem start_trimmed {s : RestoringSquareRootSpec.Words} {d r : U64} {w : ScaledRadicandSpec.Buffer}
    (start : Start s d w r) : NonzeroEnd w.val := by
  obtain ⟨q, used, _, _, trimmed, prefix_⟩ := start.run
  rw [prefix_]
  exact trimmed.2.2

theorem path_trimmed (contracts : MeanQuotientSpec.Contracts) {w out : ScaledRadicandSpec.Buffer} {r d : U64}
    {e t f : Int} (trimmed : NonzeroEnd w.val) (path : Path w r d e t out f) :
    NonzeroEnd out.val := by
  unfold Path at path
  split at path
  · obtain ⟨_, p, _, dropped, q, side, inc, v, _, output, prefix_, _, _, applied⟩ := path
    refine applied_trimmed applied ?_
    rw [prefix_]
    exact output.2.1.2.2
  · obtain ⟨j, v, u, _, expansion, _, last⟩ := path
    have grown := steps_trimmed contracts.2.2 expansion.steps trimmed
    rcases last with ⟨_, same, _⟩ | ⟨_, _, _, c, inc, _, applied⟩
    · rw [same]
      exact grown
    · exact applied_trimmed applied grown

end Feelite.MeanAccumulatorTrim
