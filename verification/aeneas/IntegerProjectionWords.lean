import IntegerProjectionFinalStatementTypes
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std Result
open IntegerProjectionPremises IntegerProjectionSpec
open NumberMultiply (radix)
open feelite_decnum (Uint256)
open feelite_decnum

theorem ok_of_spec {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem coefficient_words (a : Uint256) : coefficientValue a = wordsValue a.val := rfl

theorem words_append (xs ys : List U64) :
    wordsValue (xs ++ ys) = wordsValue xs + radix ^ xs.length * wordsValue ys := by
  induction xs with
  | nil => simp [wordsValue]
  | cons a xs ih =>
    change a.val + radix * wordsValue (xs ++ ys) =
      (a.val + radix * wordsValue xs) + radix ^ (xs.length + 1) * wordsValue ys
    rw [ih, pow_succ]
    ring

theorem words_bound (xs : List U64) : wordsValue xs < radix ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.length_cons, pow_succ, Nat.mul_comm (radix ^ xs.length)]
    change x.val + radix * wordsValue xs < radix * radix ^ xs.length
    calc
      _ < radix + radix * wordsValue xs := Nat.add_lt_add_right (U64.lt_succ_max x) _
      _ = radix * (wordsValue xs + 1) := by rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ _ := Nat.mul_le_mul_left radix ih

theorem words_zero (xs : List U64) : wordsValue xs = 0 ↔ ∀ w ∈ xs, w = 0#u64 := by
  induction xs with
  | nil => simp [wordsValue]
  | cons a xs ih =>
    rw [List.forall_mem_cons, ← ih]
    change a.val + radix * wordsValue xs = 0 ↔ a = 0#u64 ∧ _
    rw [UScalar.eq_equiv, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
    simp [radix]

theorem four_words (xs : List U64) (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩ := xs
  all_goals simp_all

theorem or_zero (a b : U64) :
    (a ||| b) = 0#u64 ↔ a = 0#u64 ∧ b = 0#u64 := by
  simp only [UScalar.eq_equiv_bv_eq]
  exact BitVec.or_eq_zero_iff

theorem is_zero_correct (x : Uint256) :
    Uint256.is_zero x = .ok (decide (coefficientValue x = 0)) := by
  obtain ⟨a,b,c,d,hw⟩ := four_words x.val x.property
  unfold Uint256.is_zero
  simp only [Array.index_usize, Array.getElem?_Usize_eq, hw,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.lift, Std.bind_ok]
  apply congrArg Result.ok
  simp [coefficient_words, hw, words_zero, and_assoc]

theorem small_power10_correct (n : U32) (hn : n.val ≤ 19) :
    ∃ out : U64, decimal_limb.small_power10 n = .ok out ∧ out.val = 10 ^ n.val := by
  unfold decimal_limb.small_power10 decimal_limb.WORD_POWERS10
  simp only [Std.lift, Std.bind_ok, Array.index_usize, Array.getElem?_Usize_eq,
    U32.cast_Usize_val_eq, Array.make_val]
  interval_cases h : n.val <;> exact ⟨_, rfl, rfl⟩

def Trimmed (xs : List U64) (n : Nat) : Prop :=
  n ≤ xs.length ∧ wordsValue (xs.take n) = wordsValue xs ∧
  (n = 0 ↔ wordsValue xs = 0)

private abbrev wordPredicate :=
  payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool

private abbrev usedClosure :=
  payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize

private def toUsed (o : Option Usize) : Result Usize := mapOrModel usedClosure o 0#usize ()

private theorem last_used (xs : List U64) (i : Option Usize)
    (hit : Feelite.SliceSearch.Last (· != 0#u64) xs i) (hmax : xs.length ≤ 4) :
    ∃ u, toUsed i = .ok u ∧ Trimmed xs u.val ∧
      (0 < u.val → radix ^ (u.val - 1) ≤ wordsValue xs) := by
  cases i with
  | none =>
    have zero : wordsValue xs = 0 := (words_zero xs).mpr fun w mem => by simpa using hit w mem
    exact ⟨0#usize, rfl, ⟨Nat.zero_le _, by simpa [zero, wordsValue], by simp [zero]⟩,
      by simp⟩
  | some i =>
    obtain ⟨before, word, after, shape, index, found, rest⟩ := hit
    have split : xs = (before ++ [word]) ++ after := by simp [shape]
    have tail : wordsValue after = 0 := (words_zero after).mpr fun w mem => by simpa using rest w mem
    have nonzero : wordsValue xs ≠ 0 := fun zero => by
      have := (words_zero xs).mp zero word (by simp [shape])
      simp [this] at found
    have length : xs.length = before.length + 1 + after.length := by simp [split]; omega
    obtain ⟨u, run, value⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have used : u.val = (before ++ [word]).length := by simp [value, index]
    refine ⟨u, run, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [used, split]
      simp
    · rw [used, split, List.take_left, words_append (before ++ [word]) after, tail]
      simp
    · constructor
      · intro h
        simp [used] at h
      · exact fun h => absurd h nonzero
    · intro _
      have wordPos : 1 ≤ word.val := by
        have ne : word ≠ 0#u64 := by simpa using found
        exact Nat.pos_of_ne_zero fun zero => ne ((UScalar.eq_equiv _ _).mpr zero)
      rw [used, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        split, words_append, tail, Nat.mul_zero, Nat.add_zero, words_append]
      have := Nat.mul_le_mul_left (radix ^ before.length) wordPos
      simpa only [wordsValue, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero,
        Nat.mul_one] using this.trans (Nat.le_add_left _ (wordsValue before))

theorem integer_words_correct (c : Contracts) (s : Slice U64) (hmax : s.val.length ≤ 4) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val ∧
      (0 < u.val → radix ^ (u.val - 1) ≤ wordsValue s.val) := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, (Std.bind (extractedRPosition (P := Unit) wordPredicate ⟨s, 0⟩ ()) _) = .ok u ∧ _
  obtain ⟨position, rest, hr, hit⟩ := c.rPositionHolds wordPredicate (· != 0#u64) (fun _ => rfl) s
  change extractedRPosition (P := Unit) wordPredicate ⟨s, 0⟩ () = .ok (position, rest) at hr
  rw [hr]
  obtain ⟨u, hu, trim, minimal⟩ := last_used s.val position hit hmax
  refine ⟨u, ?_, trim, minimal⟩
  change Std.bind (.ok (position, rest))
    (fun (o, _) => core.option.Option.map_or usedClosure o 0#usize ()) = .ok u
  simpa only [Std.bind_ok, toUsed, ← c.mapOrHolds usedClosure] using hu

theorem operand_correct (c : Contracts) (x : FixedExactDecimal) :
    ∃ op, operand x = .ok op ∧
      op.exponent = x.exponent ∧ op.negative = x.negative ∧
      wordsValue op.coefficient.val = coefficientValue x.coefficient ∧
      (op.coefficient.val.length = 0 ↔ coefficientValue x.coefficient = 0) ∧
      op.coefficient.val.length ≤ 4 ∧
      (1 < op.coefficient.val.length → radix ≤ coefficientValue x.coefficient) := by
  let s := Array.to_slice x.coefficient
  have len : s.val.length = 4 := by
    rw [Array.val_to_slice]
    exact x.coefficient.property
  obtain ⟨used, run, trim, minimal⟩ := integer_words_correct c s len.le
  obtain ⟨words, read, range, _⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨used⟩ s trim.1)
  unfold operand fixed_exact.normalized.ExactDecimalRef.from_wide
    fixed_exact.normalized.ExactDecimalRef.from_words
  simp only [Std.lift, Std.bind_ok]
  change ∃ op, Std.bind (payload.integer_words s) _ = .ok op ∧ _
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
    (Array.to_slice x.coefficient) ⟨used⟩ = .ok words at read
  rw [run, Std.bind_ok, read, Std.bind_ok]
  have wordsLen : words.val.length = used.val := by
    rw [range]
    simp only [List.slice, Nat.sub_zero, List.drop_zero, List.length_take, Nat.min_eq_left trim.1]
  refine ⟨⟨words, x.exponent, x.negative⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [range, List.slice, Nat.sub_zero, List.drop_zero, s, Array.val_to_slice,
      coefficient_words] using trim.2.1
  · simpa only [wordsLen, s, Array.val_to_slice, coefficient_words] using trim.2.2
  · exact wordsLen ▸ trim.1.trans len.le
  · intro large
    change 1 < words.val.length at large
    rw [wordsLen] at large
    have power := minimal (by omega)
    dsimp only [s] at power
    rw [Array.val_to_slice, ← coefficient_words] at power
    exact (show radix ≤ radix ^ (used.val - 1) by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < radix by decide)
        (show 1 ≤ used.val - 1 by omega)).trans power

end Feelite.IntegerProjectionProofs
