import DivisionWordProofs

namespace Feelite.DivisionProof
open Aeneas Aeneas.Std Result
open DivisionSpec DivisionCorePremises
open feelite_decnum

private theorem wide_magnitude (xs : List U64) (len : 4 < xs.length)
    (last : ∀ w, xs.getLast? = some w → w.val ≠ 0) : capacity ≤ wordsValue xs := by
  induction xs using List.reverseRecOn with
  | nil => simp at len
  | append_singleton xs x _ =>
    have nz := last x (by simp)
    have count : 4 ≤ xs.length := by simp at len; omega
    have high : 1 ≤ wordsValue [x] := by simp only [DivisionProof.words_cons, DivisionProof.words_nil]; omega
    rw [words_append]
    calc
      capacity = radix ^ 4 := rfl
      _ ≤ radix ^ xs.length := Nat.pow_le_pow_right (by decide) count
      _ ≤ radix ^ xs.length * wordsValue [x] := Nat.le_mul_of_pos_right _ high
      _ ≤ _ := Nat.le_add_left _ _

theorem trimmed_wide {s : List U64} {u : Nat} (ht : Trimmed s u) (large : 4 < u) :
    capacity ≤ wordsValue s := by
  rw [← ht.value]
  exact wide_magnitude _ (by rw [List.length_take, min_eq_left ht.1]; exact large) ht.2.2

theorem compare_correct (c : Contracts) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) := by
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  exact c.1.iterCmp ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl ha hb

theorem cmp_mag_correct (c : Contracts) (a b : Uint256) :
    ∃ o, Uint256.cmp_mag a b = .ok o ∧
      (o.val < 0 ↔ coefficientValue a < coefficientValue b) := by
  unfold Uint256.cmp_mag
  simp only [Std.lift, Std.bind_ok,
    compare_correct c _ _ (uint256_slice_length a) (uint256_slice_length b),
    slice_array_val, ← coefficient_words]
  change ∃ o, (match compare (coefficientValue a) (coefficientValue b) with
    | .lt => ok (-1)#i8 | .eq => ok 0#i8 | .gt => ok 1#i8) = .ok o ∧ _
  generalize heq : compare (coefficientValue a) (coefficientValue b) = ord
  cases ord with
  | lt => exact ⟨_, rfl, by simp [Nat.compare_eq_lt.mp heq]⟩
  | eq => exact ⟨_, rfl, by simp [Nat.compare_eq_eq.mp heq]⟩
  | gt => exact ⟨_, rfl, by simp [(Nat.compare_eq_gt.mp heq).not_gt]⟩

theorem wrapping_sub_correct (c : Contracts) (a b : Uint256) :
    ∃ borrow s, radix_carry.combine_equal_width a.to_slice b.to_slice true = .ok (borrow, s) ∧
      coefficientValue (Array.from_slice a s) =
        (((coefficientValue a : Int) - coefficientValue b) % (capacity : Int)).toNat := by
  obtain ⟨borrow, low, h, hl, hv, _⟩ :=
    c.2.combine a.to_slice b.to_slice (uint256_slice_length a) (uint256_slice_length b)
  refine ⟨borrow, low, h, ?_⟩
  rw [coefficient_words, Array.from_slice_val _ _ hl]
  simpa only [slice_array_val, ← coefficient_words] using hv

theorem wrapping_sub_from_decomposition (c : Contracts) (low divisor : Uint256)
    (high value : Nat) (h : coefficientValue low + high * capacity = value)
    (hge : coefficientValue divisor ≤ value)
    (hlt : value - coefficientValue divisor < capacity) :
    ∃ borrow s, radix_carry.combine_equal_width low.to_slice divisor.to_slice true = .ok (borrow, s) ∧
      coefficientValue (Array.from_slice low s) = value - coefficientValue divisor := by
  obtain ⟨borrow, s, hrun, hv⟩ := wrapping_sub_correct c low divisor
  refine ⟨borrow, s, hrun, ?_⟩
  have heq : (coefficientValue low : Int) - coefficientValue divisor =
      ((value - coefficientValue divisor : Nat) : Int) - (high : Int) * (capacity : Int) := by
    have hh := congrArg ((↑) : Nat → Int) h
    push_cast at hh
    omega
  rw [hv, heq, Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]
  have hpos : (0 : Int) ≤ ((value - coefficientValue divisor : Nat) : Int) := by omega
  rw [Int.emod_eq_of_lt hpos (by exact_mod_cast hlt), Int.toNat_natCast]

theorem array_prefix {w : Usize} (n : Array U64 w) (used : Usize)
    (h : used.val ≤ n.val.length) :
    ∃ pre, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨used⟩ = .ok pre ∧
      pre.val = n.val.take used.val := by
  obtain ⟨s, hr, hv, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ n.to_slice (by simpa only [Slice.length, slice_array_val] using h))
  exact ⟨s, hr, by simpa [List.slice] using hv⟩

end Feelite.DivisionProof
