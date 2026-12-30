import ExactDecimalArithmeticPremises
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

namespace Feelite.ExactDecimalArithmeticProof
open Aeneas Aeneas.Std Result
open ExactDecimalArithmeticPremises ExactDecimalArithmeticSpec
open feelite_decnum

theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem coefficient_words (a : Uint256) : coefficientValue a = wordsValue a.val := rfl

abbrev capacity := radix ^ 4

@[simp] theorem slice_array_val {n : Usize} (a : Array U64 n) :
    a.to_slice.val = a.val := by simp [Array.to_slice]

theorem uint256_length (a : Uint256) : a.val.length = 4 := by exact a.property

theorem uint256_slice_length (a : Uint256) : a.to_slice.val.length = 4 := by
  rw [slice_array_val, uint256_length]

theorem coefficient_bound (a : Uint256) : coefficientValue a < capacity := by
  have h := wordsValue_lt a.val
  rw [a.property] at h
  exact h

@[simp] theorem words_cons (x : U64) (xs : List U64) :
    wordsValue (x :: xs) = x.val + radix * wordsValue xs := rfl

@[simp] theorem words_nil : wordsValue [] = 0 := rfl

theorem words_append (xs ys : List U64) :
    wordsValue (xs ++ ys) = wordsValue xs + radix ^ xs.length * wordsValue ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append, words_cons, ih, words_cons, List.length_cons, pow_succ]
    ring

theorem words_zero (xs : List U64) : wordsValue xs = 0 ↔ ∀ w ∈ xs, w = 0#u64 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.forall_mem_cons, ← ih, words_cons, UScalar.eq_equiv, Nat.add_eq_zero_iff,
      Nat.mul_eq_zero]
    simp [radix]

@[simp] theorem words_replicate_zero (n : Nat) :
    wordsValue (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, words_cons, ih]
    exact Nat.add_zero 0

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
  simp only [coefficient_words, hw]
  rw [decide_eq_decide]
  simp only [words_zero, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, or_zero, and_assoc]

theorem small_power10_correct (n : U32) (hn : n.val ≤ 19) :
    ∃ out : U64, decimal_limb.small_power10 n = .ok out ∧ out.val = 10 ^ n.val := by
  unfold decimal_limb.small_power10 decimal_limb.WORD_POWERS10
  simp only [Std.lift, Std.bind_ok, Array.index_usize, Array.getElem?_Usize_eq,
    U32.cast_Usize_val_eq, Array.make_val]
  interval_cases h : n.val <;> exact ⟨_, rfl, rfl⟩

def Trimmed (xs : List U64) (n : Nat) : Prop :=
  n ≤ xs.length ∧ xs.drop n = List.replicate (xs.length - n) 0#u64 ∧
  (∀ last, (xs.take n).getLast? = some last → last.val ≠ 0)

theorem Trimmed.value {xs : List U64} {n : Nat} (h : Trimmed xs n) :
    wordsValue (xs.take n) = wordsValue xs := by
  conv_rhs => rw [← List.take_append_drop n xs]
  rw [words_append, h.2.1, words_replicate_zero, Nat.mul_zero, Nat.add_zero]

private theorem search_used (c : Contracts) (xs : List U64) (s : Slice U64)
    (hs : s.val = xs) (hmax : xs.length ≤ 8) :
    ∃ u, Std.bind (Feelite.SliceSearch.nonzeroFromBack xs.length ⟨s, 0⟩)
      (fun (o, _) => extractedMapOr o) = .ok u ∧ Trimmed xs u.val := by
  subst hs
  exact Feelite.SliceSearch.nonzeroFromBack_used extractedMapOr c.mapOrHolds.1 c.mapOrHolds.2 s hmax

theorem integer_words_correct (c : Contracts) (s : Slice U64)
    (hsize : s.val.length = 4 ∨ s.val.length = 8) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  obtain ⟨⟨position, rest₀⟩, model⟩ : ∃ r, Feelite.SliceSearch.nonzeroFromBack s.val.length ⟨s, 0⟩ = .ok r :=
    Feelite.SliceSearch.nonzeroFromBack_ok _ _
  obtain ⟨_, hr⟩ := c.rPositionHolds ⟨s, 0⟩ rfl hsize position rest₀ model
  have used := search_used c s.val s rfl (by omega)
  rw [model, Std.bind_ok] at used
  rw [hr, Std.bind_ok]
  exact used

end Feelite.ExactDecimalArithmeticProof
