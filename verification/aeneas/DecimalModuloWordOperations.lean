import DecimalModuloWords

namespace Feelite.DecimalModuloProof
open Aeneas Aeneas.Std Result
open DecimalModuloSpec DecimalModuloPremises
open feelite_decnum

theorem compare_correct (c : Contracts) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) := by
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  exact c.iterCmpHolds ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl ha hb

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
    ∃ low, Uint256.wrapping_sub a b = .ok low ∧
      coefficientValue low =
        (((coefficientValue a : Int) - coefficientValue b) % (capacity : Int)).toNat := by
  obtain ⟨borrow, low, h, hl, hv, _⟩ := c.combineHolds a.to_slice b.to_slice (uint256_slice_length a) (uint256_slice_length b)
  unfold Uint256.wrapping_sub radix_carry.combine
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change ∃ low, Std.bind (Std.bind (radix_carry.combine_equal_width a.to_slice b.to_slice true)
    (fun (borrow, s) => .ok (Array.from_slice a s, borrow))) (fun z => .ok z.1) = .ok low ∧ _
  rw [h, Std.bind_ok, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [coefficient_words, Array.from_slice_val _ _ hl]
  simpa only [slice_array_val, ← coefficient_words] using hv

theorem wrapping_sub_from_decomposition (c : Contracts) (low divisor : Uint256)
    (high value : Nat) (h : coefficientValue low + high * capacity = value)
    (hge : coefficientValue divisor ≤ value)
    (hlt : value - coefficientValue divisor < capacity) :
    ∃ out, Uint256.wrapping_sub low divisor = .ok out ∧
      coefficientValue out = value - coefficientValue divisor := by
  obtain ⟨out, hrun, hv⟩ := wrapping_sub_correct c low divisor
  refine ⟨out, hrun, ?_⟩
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

theorem product_correct (c : Contracts) (a b : Uint256) :
    ∃ out, fixed_exact.normalized.product_coefficient_words a b = .ok out ∧
      wordsValue out.val = coefficientValue a * coefficientValue b := by
  obtain ⟨al, hal, hla⟩ := integer_words_correct c a.to_slice (Or.inl (uint256_slice_length a))
  obtain ⟨bl, hbl, hlb⟩ := integer_words_correct c b.to_slice (Or.inl (uint256_slice_length b))
  rw [slice_array_val] at hla hlb
  obtain ⟨ap, ha, hpa⟩ := array_prefix a al hla.1
  obtain ⟨bp, hb, hpb⟩ := array_prefix b bl hlb.1
  let out := Array.repeat 8#usize 0#u64
  have active {x : Uint256} {i : Usize} {s : Slice U64}
      (ht : Trimmed x.val i.val) (hs : s.val = x.val.take i.val) : ActivePrefix s := by
    rw [ActivePrefix, hs, List.length_take, uint256_length x]
    exact ⟨Nat.min_le_right .., ht.2.2⟩
  obtain ⟨p, hp, hlen, hv⟩ :=
    c.mulActiveHolds ap bp out.to_slice (active hla hpa) (active hlb hpb) rfl
  simp only [fixed_exact.normalized.product_coefficient_words,
    ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.product, Array.to_slice_mut,
    Std.lift, Std.bind_ok, hal, hbl, ha, hb]
  change ∃ p, Std.bind (fixed_exact.normalized.mul_active ap bp out.to_slice)
    (fun s => .ok (Array.from_slice out s)) = .ok p ∧ _
  rw [hp, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [Array.from_slice_val _ _ hlen, hv, hpa, hpb, hla.value, hlb.value]
  rfl

end Feelite.DecimalModuloProof
