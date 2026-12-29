import TranscendentalIntervalDivideLoop
import LogSeriesBoundsGrid
import DivisionIncrement

namespace Feelite.TranscendentalIntervalDivide

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked slice_array_val words_append words_replicate_zero wordsValue_injective
  increment_slice_correct)
open TranscendentalIntervalKernelSpec
open TranscendentalIntervalKernelMath (NI U up floor_le_up)
open feelite_decnum
open feelite_decnum.fixed_exp_log

private theorem wide_product_correct (multiply : Multiply fixed_exact.normalized.mul_active)
    (a b : W7) :
    ∃ p, wide_product a b = .ok p ∧ V p = V a * V b := by
  let zero : W14 := Array.repeat 14#usize 0#u64
  have hwidth : zero.to_slice.val.length = b.to_slice.val.length + a.to_slice.val.length := by
    rw [slice_array_val, slice_array_val, slice_array_val, zero.property, b.property, a.property]
    rfl
  have hzero : ∀ w ∈ zero.to_slice.val, w.val = 0 := by
    intro w hw
    rw [slice_array_val, Array.repeat_val] at hw
    obtain rfl := List.eq_of_mem_replicate hw
    rfl
  obtain ⟨p, hrun, hlen, hv⟩ := multiply b.to_slice a.to_slice zero.to_slice hwidth hzero
  refine ⟨Array.from_slice zero p, ?_, ?_⟩
  · unfold wide_product
    simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (fixed_exact.normalized.mul_active b.to_slice a.to_slice zero.to_slice) _ = _
    rw [hrun, Std.bind_ok]
  · rw [slice_array_val, zero.property] at hlen
    rw [V, Array.from_slice_val _ _ hlen]
    simpa only [slice_array_val, V, Nat.mul_comm] using hv

private theorem grid_prefix_correct (n : W14) (hfit : V n < cap) :
    ∃ q, grid_prefix n = .ok q ∧ V q = V n := by
  have hlen : n.val.length = 14 := n.property
  have htlen : (n.val.take 7).length = 7 := by simp [hlen]
  have hsplit : V n = wordsValue (n.val.take 7) + cap * wordsValue (n.val.drop 7) := by
    change wordsValue n.val = _
    conv_lhs => rw [← List.take_append_drop 7 n.val]
    rw [words_append, htlen, cap]
  have hdrop : wordsValue (n.val.drop 7) = 0 := by
    by_contra hn
    have := Nat.le_mul_of_pos_right cap (Nat.pos_of_ne_zero hn)
    omega
  have hprefix (i : Nat) (hi : i ≤ 7) : i ≤ n.val.length := by omega
  have hlist : n.val.take 7 =
      [n.val[0]'(by omega), n.val[1]'(by omega), n.val[2]'(by omega),
       n.val[3]'(by omega), n.val[4]'(by omega), n.val[5]'(by omega),
       n.val[6]'(by omega)] := by
    rw [List.take_succ_eq_append_getElem (hprefix 7 (by decide)),
      List.take_succ_eq_append_getElem (hprefix 6 (by decide)),
      List.take_succ_eq_append_getElem (hprefix 5 (by decide)),
      List.take_succ_eq_append_getElem (hprefix 4 (by decide)),
      List.take_succ_eq_append_getElem (hprefix 3 (by decide)),
      List.take_succ_eq_append_getElem (hprefix 2 (by decide)),
      List.take_succ_eq_append_getElem (hprefix 1 (by decide))]
    rfl
  unfold grid_prefix
  simp only [Array.index_usize, Array.getElem?_Usize_eq, show (0#usize).val = 0 from rfl,
    show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
    show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl,
    show (5#usize).val = 5 from rfl, show (6#usize).val = 6 from rfl,
    List.getElem?_eq_getElem (show 0 < n.val.length by omega),
    List.getElem?_eq_getElem (show 1 < n.val.length by omega),
    List.getElem?_eq_getElem (show 2 < n.val.length by omega),
    List.getElem?_eq_getElem (show 3 < n.val.length by omega),
    List.getElem?_eq_getElem (show 4 < n.val.length by omega),
    List.getElem?_eq_getElem (show 5 < n.val.length by omega),
    List.getElem?_eq_getElem (show 6 < n.val.length by omega), Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [V, Array.make_val, ← hlist, hsplit, hdrop, Nat.mul_zero, Nat.add_zero]

private theorem remainder_nonzero (r : W7) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 r (Array.repeat 7#usize 0#u64) =
      .ok (decide (V r ≠ 0)) := by
  let z : W7 := Array.repeat 7#usize 0#u64
  have hz : V z = 0 := by simp [z, V, Array.repeat_val]
  have eqValue : (r.to_slice = z.to_slice) ↔ V r = 0 := by
    rw [Slice.eq_iff, slice_array_val, slice_array_val, ← hz]
    exact ⟨congrArg wordsValue, wordsValue_injective (r.property.trans z.property.symm)⟩
  have sameComparison : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 r z =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 r.to_slice z.to_slice := by
    simp only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.length_to_slice, r.property, z.property, slice_array_val, ↓reduceIte]
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 r z ⦃
      b => b ↔ r.to_slice = z.to_slice ⦄ := by
    rw [sameComparison]
    exact core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 r.to_slice z.to_slice
      (by intro x y; simp [WP.spec_ok])
  obtain ⟨b, hrun, hb⟩ := checked heq
  unfold core.array.equality.PartialEqArray.ne
  change Std.bind (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 r z) _ = _
  rw [hrun, Std.bind_ok]
  apply congrArg Result.ok
  cases b <;> simpa using hb.trans eqValue

private theorem wide_div_correct (countWords : IntegerWords payload.integer_words)
    (comparison : SignedSumAccumulatorSpec.Comparison) (combine : Combine radix_carry.combine_equal_width.byOp)
    (n : W14) (d : W7) (hd : 0 < V d) (hfit : V n / V d < cap) :
    ∃ q sticky, wide_div n d = .ok (q, sticky) ∧
      V q = V n / V d ∧ sticky = decide (V n % V d ≠ 0) := by
  obtain ⟨full, r, hrun, hvalue, hr⟩ := restoring_correct countWords comparison combine n d hd
  have hQ : V n / V d = V full := by
    rw [hvalue, Nat.mul_comm (V full) (V d), Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hR : V n % V d = V r := by
    rw [hvalue, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  obtain ⟨q, hprefix, hq⟩ := grid_prefix_correct full (hQ ▸ hfit)
  refine ⟨q, decide (V n % V d ≠ 0), ?_, hq.trans hQ.symm, rfl⟩
  simp only [wide_div, hrun, Std.bind_ok]
  change Std.bind (grid_prefix full) _ = _
  rw [hprefix, Std.bind_ok, remainder_nonzero r, Std.bind_ok, hR]

private theorem outward_correct (lo hi : W7) (sticky : Bool)
    (hfit : V hi + (if sticky then 1 else 0) < cap) :
    ∃ r, outward lo hi sticky = .ok r ∧
      toNI r = ⟨V lo, V hi + (if sticky then 1 else 0)⟩ := by
  cases sticky with
  | false => exact ⟨⟨lo, hi⟩, rfl, (congrArg (NI.mk (V lo)) (Nat.add_zero (V hi))).symm⟩
  | true =>
    change V hi + 1 < cap at hfit
    obtain ⟨carry, out, hrun, hlen, hv⟩ := increment_slice_correct hi.to_slice
    rw [slice_array_val, hi.property] at hlen hv
    have hvalue : wordsValue out.val + (if carry then cap else 0) = V hi + 1 := hv
    have hcarry : carry = false := by
      cases carry with
      | false => rfl
      | true =>
        change wordsValue out.val + cap = V hi + 1 at hvalue
        omega
    refine ⟨⟨lo, Array.from_slice hi out⟩, ?_, ?_⟩
    · simp only [outward, Array.to_slice_mut, Std.lift, Std.bind_ok, ite_true]
      change Std.bind (radix_carry.add_one hi.to_slice) _ = _
      rw [hrun, Std.bind_ok]
      rfl
    · change NI.mk (V lo) (V (Array.from_slice hi out)) = NI.mk (V lo) (V hi + 1)
      apply congrArg (NI.mk (V lo))
      rw [V, Array.from_slice_val hi out hlen]
      simpa only [hcarry, Bool.false_eq_true, ite_false, Nat.add_zero] using hvalue

theorem dividedBy_with_integer_words (countWords : IntegerWords payload.integer_words) :
    DividedByStatement := by
  intro comparison combine multiply a b hbLo hbHi hlo hhi
  have grid : V GRID = U := by
    unfold V U
    have digits : GRID_DIGITS.val.toNat = 100 := by decide +kernel
    rw [LogSeriesBounds.grid_correct.2.1, digits]
  change V a.lo * U / V b.hi < cap at hlo
  change up (V a.hi * U) (V b.lo) < cap at hhi
  obtain ⟨pLo, hpLo, hvLo⟩ := wide_product_correct multiply a.lo GRID
  obtain ⟨pHi, hpHi, hvHi⟩ := wide_product_correct multiply a.hi GRID
  rw [grid] at hvLo hvHi
  obtain ⟨lo, loSticky, hdivLo, hqLo, _⟩ :=
    wide_div_correct countWords comparison combine pLo b.hi hbHi (hvLo.symm ▸ hlo)
  have hfHi : V a.hi * U / V b.lo < cap := (floor_le_up _ _).trans_lt hhi
  obtain ⟨hi, hiSticky, hdivHi, hqHi, hsticky⟩ :=
    wide_div_correct countWords comparison combine pHi b.lo hbLo (hvHi.symm ▸ hfHi)
  rw [hvLo] at hqLo
  rw [hvHi] at hqHi hsticky
  have hround : V hi + (if hiSticky then 1 else 0) = up (V a.hi * U) (V b.lo) := by
    rw [hqHi, hsticky, up]
    by_cases h : V a.hi * U % V b.lo = 0 <;> simp [h]
  obtain ⟨r, hr, hv⟩ := outward_correct lo hi hiSticky (hround.symm ▸ hhi)
  refine ⟨r, ?_, ?_⟩
  · simp only [Interval.divided_by, hpLo, hdivLo, hpHi, hdivHi, Std.bind_ok]
    exact hr
  · rw [hv, hqLo, hround]
    rfl

#print axioms dividedBy_with_integer_words

end Feelite.TranscendentalIntervalDivide
