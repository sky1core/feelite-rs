import DecimalQuantizationPremises
import Mathlib.Tactic.NormNum

namespace Feelite.DecimalQuantizationProof

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Feelite.DecimalQuantizationPremises
open feelite_decnum

unseal Result in
theorem result_witness {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x :=
  open Aeneas.Data.Coinductive in
  by
    change DWP WP.effectWP m (fun x _ => p x) () at h
    exact h.induction (P := fun t _ => ∃ x, t = Result.ok x ∧ p x)
      (fun x _ hx => ⟨x, rfl, hx⟩)
      (fun effect _ _ hf => by cases effect; exact hf.elim)

theorem radix_positive : 0 < radix := by decide

theorem wordsValue_append (xs ys : List U64) :
    wordsValue (xs ++ ys) = wordsValue xs + radix ^ xs.length * wordsValue ys := by
  induction xs with
  | nil => simp [wordsValue]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, pow_succ']
    change x.val + radix * wordsValue (xs ++ ys) =
      (x.val + radix * wordsValue xs) + (radix * radix ^ xs.length) * wordsValue ys
    rw [ih, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem wordsValue_lt_radix (xs : List U64) : wordsValue xs < radix ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : x.val < radix := U64.lt_succ_max x
    calc
      wordsValue (x :: xs) = x.val + radix * wordsValue xs := rfl
      _ < radix + radix * wordsValue xs := Nat.add_lt_add_right hx _
      _ = radix * (wordsValue xs + 1) := by rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ radix ^ (x :: xs).length := by
        rw [List.length_cons, pow_succ']
        exact Nat.mul_le_mul_left _ ih

def UsedWords (words : List U64) (used : Nat) : Prop :=
  used ≤ words.length ∧ wordsValue (words.take used) = wordsValue words ∧
    (used = 0 ↔ wordsValue words = 0)

private def PositionMatches (words : List U64) : Option Usize → Prop
  | none => wordsValue words = 0
  | some index => index.val < words.length ∧
      wordsValue (words.take (index.val + 1)) = wordsValue words ∧ wordsValue words ≠ 0


private theorem zero_words (words : List U64) (zero : ∀ w ∈ words, (w != 0#u64) = false) :
    wordsValue words = 0 := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have hw : w.val = 0 := (Feelite.SliceSearch.val_zero_iff_bne_false w).mpr (zero w (by simp))
    change w.val + radix * wordsValue ws = 0
    rw [hw, ih fun x mem => zero x (by simp [mem]), Nat.mul_zero]

private theorem rPositionModel_matches (it : WordIter) (hi : it.i = 0) :
    WP.spec (rPositionModel it) (fun r => PositionMatches it.slice.val r.1) := by
  obtain ⟨s, i⟩ := it
  change i = 0 at hi
  subst hi
  obtain ⟨position, rest, run, hit, _⟩ := Feelite.SliceSearch.walk (· != 0#u64)
    Feelite.SliceSearch.val_zero_iff_bne_false Feelite.SliceSearch.nonzeroFromBack_walks s
  change WP.spec (Feelite.SliceSearch.nonzeroFromBack s.val.length ⟨s, 0⟩) _
  rw [run]
  apply (WP.spec_ok _).mpr
  cases position with
  | none => exact zero_words s.val hit
  | some index =>
    obtain ⟨before, word, after, shape, at_index, found, rest⟩ := hit
    have split : s.val = (before ++ [word]) ++ after := by simp [shape]
    have nonzero : word.val ≠ 0 := fun zero => by
      have : (word != 0#u64) = true := found
      rw [(Feelite.SliceSearch.val_zero_iff_bne_false word).mp zero] at this
      contradiction
    have value : wordsValue s.val = wordsValue (before ++ [word]) := by
      rw [split, wordsValue_append, zero_words after rest, Nat.mul_zero, Nat.add_zero]
    have take : s.val.take (index.val + 1) = before ++ [word] := by
      rw [split, at_index, List.take_left' (by simp)]
    change index.val < s.val.length ∧
      wordsValue (s.val.take (index.val + 1)) = wordsValue s.val ∧ wordsValue s.val ≠ 0
    refine ⟨by simp [shape, at_index], by rw [take, value], ?_⟩
    rw [value, wordsValue_append]
    change wordsValue before + radix ^ before.length * (word.val + radix * 0) ≠ 0
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (Nat.mul_pos (Nat.pow_pos radix_positive) (by omega)) (Nat.le_add_left _ _))

theorem integer_words_correct (contracts : Contracts) (s : Slice U64)
    (hpos : 1 ≤ s.val.length) (hwidth : s.val.length ≤ 4) :
    ∃ used, payload.integer_words s = .ok used ∧ UsedWords s.val used.val := by
  let it : WordIter := { slice := s, i := 0 }
  obtain ⟨⟨position, rest⟩, hresult, hmatch⟩ := result_witness
    (rPositionModel_matches it rfl)
  have search : RPositionPremise extractedRPosition := contracts.rPositionHolds
  obtain ⟨_, hr⟩ := search it rfl hpos hwidth position rest hresult
  simp only [payload.integer_words, core.slice.Slice.iter, Std.bind_ok]
  change ∃ used : Usize,
    Std.bind (extractedRPosition it) (fun r => extractedMapOr r.1) = .ok used ∧
    UsedWords s.val used.val
  rw [hr]
  simp only [Std.bind_ok]
  cases position with
  | none =>
    refine ⟨0#usize, contracts.mapOrHolds.1, ?_⟩
    change wordsValue s.val = 0 at hmatch
    change UsedWords s.val 0
    change 0 ≤ s.val.length ∧ 0 = wordsValue s.val ∧ (0 = 0 ↔ wordsValue s.val = 0)
    simp [hmatch]
  | some index =>
    change index.val < s.val.length ∧
      wordsValue (s.val.take (index.val + 1)) = wordsValue s.val ∧
      wordsValue s.val ≠ 0 at hmatch
    obtain ⟨used, hu, hv⟩ := result_witness
      (UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    refine ⟨used, (contracts.mapOrHolds.2 index (by omega)).trans hu, ?_⟩
    change used.val = index.val + 1 at hv
    rw [hv]
    exact ⟨by omega, hmatch.2.1, by simp [hmatch.2.2]⟩

theorem coefficient_u128_correct (low high : U64) :
    ∃ packed, decimal_limb.coefficient_u128 low high = .ok packed ∧
      packed.val = low.val + radix * high.val := by
  let hi := core.convert.num.FromU128U64.from high
  let lo := core.convert.num.FromU128U64.from low
  obtain ⟨shifted, run, value, _⟩ := result_witness
    (U128.ShiftLeft_IScalar_spec hi 64#i32 (by decide) (by decide))
  have lowBound : low.val < radix := U64.lt_succ_max low
  have highBound : high.val < radix := U64.lt_succ_max high
  change shifted.val = (hi.val <<< 64) % U128.size at value
  have fits : high.val <<< 64 < U128.size := by
    rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
    change high.val * radix < radix * radix
    exact Nat.mul_lt_mul_of_pos_right highBound radix_positive
  rw [show hi.val = high.val from U64.cast_U128_val_eq high, Nat.mod_eq_of_lt fits] at value
  refine ⟨shifted ||| lo, ?_, ?_⟩
  · unfold decimal_limb.coefficient_u128
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (hi <<< 64#i32) _ = _
    rw [run, Std.bind_ok]
  · rw [UScalar.val_or, value, show lo.val = low.val from U64.cast_U128_val_eq low,
      ← Nat.shiftLeft_add_eq_or_of_lt lowBound, Nat.shiftLeft_eq]
    change high.val * radix + low.val = low.val + radix * high.val
    rw [Nat.mul_comm high.val radix, Nat.add_comm]

theorem read_u64_correct (words : Slice U64) (width : words.val.length = 1) :
    ∃ c, payload.read_u64 words = .ok c ∧ c.val = wordsValue words.val := by
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp width
  refine ⟨w, ?_, ?_⟩
  · simp only [payload.read_u64, Slice.index_usize, Slice.getElem?_Usize_eq, hw,
      show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
  · simp [hw, wordsValue]

theorem read_u128_correct (words : Slice U64) (width : words.val.length = 2) :
    ∃ c, payload.read_u128 words = .ok c ∧ c.val = wordsValue words.val := by
  obtain ⟨low, high, hWords⟩ := List.length_eq_two.mp width
  obtain ⟨packed, run, value⟩ := coefficient_u128_correct low high
  refine ⟨packed, ?_, by simpa [hWords, wordsValue] using value⟩
  have notOne : Slice.len words ≠ 1#usize := by
    intro h
    have := congrArg UScalar.val h
    change words.val.length = 1 at this
    omega
  simp only [payload.read_u128, ite_eq_right notOne, Slice.index_usize, Slice.getElem?_Usize_eq,
    hWords, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, run]

theorem read_uint256_correct (words : Slice U64) (width : words.val.length ≤ 4) :
    ∃ c, payload.read_uint256 words = .ok c ∧ wordsValue c.val = wordsValue words.val := by
  let zero := Array.repeat 4#usize 0#u64
  let n := Slice.len words
  have within : n ≤ zero.to_slice.length := by
    change words.val.length ≤ zero.to_slice.val.length
    simpa [zero, Array.to_slice, Array.repeat_val] using width
  obtain ⟨⟨front, back⟩, cut, _, frontLen, update⟩ := result_witness
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨n⟩ zero.to_slice within)
  obtain ⟨copied, copy, contents⟩ := result_witness
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 front words (by
      rw [frontLen]
      rfl))
  subst copied
  let c := Array.from_slice zero (back words)
  have restored := update words
  have length : (back words).val.length = 4 := by
    rw [restored, List.length_setSlice!]
    simp [zero, Array.to_slice]
  have shape : c.val = words.val ++ List.replicate (4 - words.val.length) 0#u64 := by
    rw [Array.from_slice_val _ _ length, restored, List.setSlice!, List.take_zero, List.nil_append,
      Nat.sub_zero, Nat.zero_add]
    change words.val.take (min words.val.length (zero.val.length)) ++
      zero.val.drop (min words.val.length (zero.val.length)) = _
    simp only [zero, Array.repeat_val, List.length_replicate, show (4#usize).val = 4 from rfl]
    rw [min_eq_left width, List.take_length, List.drop_replicate]
  have zeroValue (k : Nat) : wordsValue (List.replicate k 0#u64) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change (0#u64).val + radix * wordsValue (List.replicate k 0#u64) = 0
      simp [ih]
  have cutArray : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨n⟩ =
      .ok (front, Array.from_slice zero ∘ back) := by
    unfold core.array.Array.index_mut
    change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨n⟩ zero.to_slice) _ = _
    rw [cut, Std.bind_ok]
    rfl
  refine ⟨c, ?_, by rw [shape, wordsValue_append, zeroValue, Nat.mul_zero, Nat.add_zero]⟩
  unfold payload.read_uint256
  change Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨n⟩) _ = _
  rw [cutArray]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, copy]
  rfl

end Feelite.DecimalQuantizationProof
