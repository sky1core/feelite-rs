import ExactDecimalArithmeticAlignment

namespace Feelite.ExactDecimalArithmeticProof
open Aeneas Aeneas.Std Result
open ExactDecimalArithmeticSpec ExactDecimalArithmeticPremises
open feelite_decnum
open fixed_exact.normalized
open feelite_decnum.ArrayU648.Insts
  (Feelite_decnumFixed_exactNormalizedWorkspace.combine
   Feelite_decnumFixed_exactNormalizedWorkspace.normalize
   Feelite_decnumFixed_exactNormalizedWorkspace.product)

theorem compare_correct (c : Contracts) (a b : Slice U64)
    (ha : a.val.length = 8) (hb : b.val.length = 8) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) := by
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  exact c.iterCmpHolds ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl ha hb

theorem array_prefix {w : Usize} (n : Array U64 w) (used : Usize)
    (h : used.val ≤ n.val.length) :
    ∃ pre, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨used⟩ = .ok pre ∧
      pre.val = n.val.take used.val := by
  obtain ⟨s, hr, hv, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ n.to_slice (by simpa only [Slice.length, slice_array_val] using h))
  exact ⟨s, hr, by simpa [List.slice] using hv⟩

theorem operand_correct (c : Contracts) (a : FixedExactDecimal) :
    ∃ s, operand a = .ok ⟨s, a.exponent, a.negative⟩ ∧
      ActivePrefix s ∧ wordsValue s.val = coefficientValue a.coefficient := by
  obtain ⟨used, hu, trim⟩ := integer_words_correct c a.coefficient.to_slice
    (.inl (uint256_slice_length a.coefficient))
  rw [slice_array_val] at trim
  obtain ⟨s, hs, shape⟩ := array_prefix a.coefficient used trim.1
  refine ⟨s, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold operand ExactDecimalRef.from_wide ExactDecimalRef.from_words
    simp only [Std.lift, Std.bind_ok, hu]
    change Std.bind (core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) a.coefficient ⟨used⟩) _ = _
    rw [hs, Std.bind_ok]
  · rw [shape, List.length_take, uint256_length]
    exact Nat.min_le_right _ _
  · rw [shape]
    exact trim.2.2
  · rw [shape, trim.value, coefficient_words]

theorem read_uint256_correct (s : Slice U64) (h : s.val.length ≤ 4) :
    ∃ a, payload.read_uint256 s = .ok a ∧ coefficientValue a = wordsValue s.val := by
  have bound : s.val.length ≤ (4#usize).val := h
  obtain ⟨a, ha, shape⟩ := copy_into_zero 4#usize s bound
  refine ⟨a, ha, ?_⟩
  rw [coefficient_words, shape, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]

theorem product_correct (c : Contracts) (a b : Slice U64)
    (ha : ActivePrefix a) (hb : ActivePrefix b) :
    ∃ out, Feelite_decnumFixed_exactNormalizedWorkspace.product a b = .ok out ∧
      wordsValue out.val = wordsValue a.val * wordsValue b.val := by
  let out := Array.repeat 8#usize 0#u64
  obtain ⟨p, hp, hlen, hv⟩ := c.mulActiveHolds a b out.to_slice ha hb rfl
  simp only [Feelite_decnumFixed_exactNormalizedWorkspace.product, Array.to_slice_mut,
    Std.lift, Std.bind_ok]
  change ∃ p, Std.bind (fixed_exact.normalized.mul_active a b out.to_slice)
    (fun s => .ok (Array.from_slice out s)) = .ok p ∧ _
  rw [hp, Std.bind_ok]
  exact ⟨_, rfl, (congrArg wordsValue (Array.from_slice_val out p hlen)).trans hv⟩

theorem combine_correct (c : Contracts) (a b : Scratch) (sub : Bool)
    (bound : let n := combined (wordsValue a.val) (wordsValue b.val) sub
      0 ≤ n ∧ n < (radix ^ 8 : Nat)) :
    ∃ out, Feelite_decnumFixed_exactNormalizedWorkspace.combine a b (radix_carry.LimbOp.ofSub sub) = .ok out ∧
      (wordsValue out.val : Int) = combined (wordsValue a.val) (wordsValue b.val) sub := by
  obtain ⟨flag, low, h, hl, hw, hf⟩ :=
    c.combineHolds a.to_slice b.to_slice sub
      (by rw [slice_array_val]; exact a.property) (by rw [slice_array_val]; exact b.property)
  rw [slice_array_val, slice_array_val] at hw hf
  have clear := hf.mpr bound
  unfold Feelite_decnumFixed_exactNormalizedWorkspace.combine radix_carry.combine
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change ∃ out, Std.bind
    (Std.bind (radix_carry.combine_equal_width a.to_slice b.to_slice sub) _) _ = .ok out ∧ _
  rw [h, Std.bind_ok]
  change ∃ out, Std.bind (.ok (Array.from_slice a low, flag)) _ = .ok out ∧ _
  rw [Std.bind_ok]
  change ∃ out, Std.bind (massert (¬ flag)) (fun _ => .ok (Array.from_slice a low)) = .ok out ∧ _
  rw [massert, ite_eq_left (by simp [clear]), Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [Array.from_slice_val a low hl, hw, Int.emod_eq_of_lt bound.1 bound.2, Int.toNat_of_nonneg bound.1]

theorem normalize_correct (c : Contracts) (w : Scratch) (exp : I128) (negative : Bool)
    (lo : -(2 ^ 64 : Int) ≤ exp.val) (hi : exp.val ≤ 2 ^ 64) :
    ∃ r, Feelite_decnumFixed_exactNormalizedWorkspace.normalize w exp negative = .ok r ∧
      Correct (decimalValue (signed (wordsValue w.val) negative) exp.val) (resultView r) ∧ WidthCanonical r := by
  obtain ⟨i, hu, ht⟩ := integer_words_correct c w.to_slice
    (.inr (by rw [slice_array_val]; exact w.property))
  rw [slice_array_val] at ht
  have domain : WorkspaceDomain ⟨w, i⟩ :=
    ⟨by have bound := ht.1; rw [w.property] at bound; exact bound, ht.2.2⟩
  obtain ⟨r, hr, hc⟩ := c.normalizeWideHolds.1 ⟨w, i⟩ exp negative domain lo hi
  change Correct (decimalValue (signed (wordsValue (w.val.take i.val)) negative) exp.val) _ at hc
  rw [ht.value] at hc
  refine ⟨r, ?_, hc, c.normalizeWideHolds.2 ⟨w, i⟩ exp negative r domain lo hi hr⟩
  unfold Feelite_decnumFixed_exactNormalizedWorkspace.normalize
  simp only [Std.lift, Std.bind_ok, hu]
  exact hr

end Feelite.ExactDecimalArithmeticProof
