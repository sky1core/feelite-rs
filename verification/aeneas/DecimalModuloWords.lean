import DecimalModuloFinalStatementTypes
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

namespace Feelite.DecimalModuloProof
open Aeneas Aeneas.Std Result
open DecimalModuloPremises DecimalModuloSpec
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

private theorem integer_words_bounded (c : Contracts) (s : Slice U64)
    (bound : s.val.length ≤ 8) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  obtain ⟨⟨position, rest₀⟩, model⟩ : ∃ r, Feelite.SliceSearch.nonzeroFromBack s.val.length ⟨s, 0⟩ = .ok r :=
    Feelite.SliceSearch.nonzeroFromBack_ok _ _
  obtain ⟨_, hr⟩ := c.rPositionHolds ⟨s, 0⟩ rfl bound position rest₀ model
  have used := search_used c s.val s rfl bound
  rw [model, Std.bind_ok] at used
  rw [hr, Std.bind_ok]
  exact used

theorem integer_words_correct (c : Contracts) (s : Slice U64)
    (hsize : s.val.length = 4 ∨ s.val.length = 8) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val :=
  integer_words_bounded c s (by omega)

theorem from_words_correct (c : Contracts) (input : Slice U64)
    (length : input.val.length ≤ 8) (e : I64) (negative : Bool) :
    ∃ (s : Slice U64) (used : Usize),
      fixed_exact.normalized.ExactDecimalRef.from_words input e negative = .ok ⟨s, e, negative⟩ ∧
      s.val = input.val.take used.val ∧ Trimmed input.val used.val := by
  obtain ⟨used, count, trimmed⟩ := integer_words_bounded c input length
  obtain ⟨s, index, contents, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩
      input trimmed.1)
  refine ⟨s, used, ?_, ?_, trimmed⟩
  · simp only [fixed_exact.normalized.ExactDecimalRef.from_words, Std.bind_ok,
      count, core.slice.index.Slice.index, index]
  · simpa [List.slice] using contents

theorem operand_correct (c : Contracts) (d : FixedExactDecimal) :
    ∃ (s : Slice U64) (used : Usize),
      operand d = .ok ⟨s, d.exponent, d.negative⟩ ∧
      s.val = d.coefficient.val.take used.val ∧ Trimmed d.coefficient.val used.val := by
  simpa only [operand, fixed_exact.normalized.ExactDecimalRef.from_wide,
    Std.lift, Std.bind_ok, slice_array_val] using
    from_words_correct c d.coefficient.to_slice
      (by rw [uint256_slice_length]; decide) d.exponent d.negative

private theorem operand_is_zero (s : Slice U64) (x : Uint256) (used : Usize)
    (contents : s.val = x.val.take used.val) (trimmed : Trimmed x.val used.val) :
    fixed_exact.normalized.ExactDecimalRef.is_zero ⟨s, e, negative⟩ =
      .ok (decide (coefficientValue x = 0)) := by
  unfold fixed_exact.normalized.ExactDecimalRef.is_zero core.slice.Slice.is_empty
  congr 1
  rw [decide_eq_decide, Slice.length, List.length_eq_zero_iff, coefficient_words,
    ← trimmed.value, ← contents]
  constructor
  · intro h
    rw [h, words_nil]
  · intro h
    cases last : s.val.getLast? with
    | none => exact List.getLast?_eq_none_iff.mp last
    | some w =>
      have nonzero := trimmed.2.2 w (contents ▸ last)
      have isZero := (words_zero s.val).mp h w (List.mem_of_getLast? last)
      exact (nonzero (by rw [isZero]; rfl)).elim

theorem modulo_on_zero (c : Contracts) (a b : FixedExactDecimal) :
    (coefficientValue b.coefficient = 0 →
      run a b = .ok (.Err .DivisionByZero)) ∧
    (coefficientValue b.coefficient ≠ 0 → coefficientValue a.coefficient = 0 →
      run a b = .ok (.Ok fixed_exact.normalized.ExactDecimal.ZERO)) := by
  obtain ⟨dividendWords, an, ha, has, hat⟩ := operand_correct c a
  obtain ⟨divisorWords, bn, hb, hbs, hbt⟩ := operand_correct c b
  unfold run withOperands
  rw [ha, Std.bind_ok, hb, Std.bind_ok]
  unfold fixed_modulo.decimal_modulo
  rw [operand_is_zero divisorWords b.coefficient bn hbs hbt, Std.bind_ok]
  refine ⟨fun zero => ?_, fun nonzero zero => ?_⟩
  · simp [zero]
  · simp only [nonzero, decide_false, Bool.false_eq_true, ite_false]
    rw [operand_is_zero dividendWords a.coefficient an has hat, Std.bind_ok]
    simp [zero]

def scalarStripLimit (limit : I128) : U64 :=
  IScalar.hcast .U64 (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX))

theorem strip_wide_correct (c : Contracts) (a : Uint256) (limit : I128) :
    ∃ (reduced : Uint256) (removed : U32),
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip a limit =
        (do
          let stored ← fixed_exact.normalized.StoredCoefficient.from_wide reduced
          let widened ← I128.Insts.CoreConvertFromU32.from removed
          ok (.Ok (stored, widened))) ∧
      removed.val ≤ (scalarStripLimit limit).val ∧
      coefficientValue a = coefficientValue reduced * 10 ^ removed.val := by
  obtain ⟨reduced, removed, run, bound, _, value, _, _⟩ := c.padding a (scalarStripLimit limit)
  refine ⟨reduced, removed, ?_, bound, value⟩
  simp only [Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
    I128.Insts.CoreConvertFromU64.from, Std.bind_ok, Std.uncurry_apply_pair, Std.lift,
    show IScalar.hcast .U64 (core.cmp.impls.OrdI128.min limit
      (UScalar.hcast .I128 core.num.U64.MAX)) = scalarStripLimit limit from rfl, run]

theorem read_uint256_correct (s : Slice U64) (bound : s.val.length ≤ 4) :
    ∃ words, Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read s = .ok words ∧
      coefficientValue words = wordsValue s.val := by
  let zero := Array.repeat 4#usize 0#u64
  let src := zero.to_slice
  have len : (Slice.len s).val ≤ src.length := by
    change s.length ≤ src.length
    simpa [src, zero, Slice.length, Array.val_to_slice, Array.repeat_val] using bound
  obtain ⟨⟨pre, back⟩, run, _, preLen, backVal⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨Slice.len s⟩ src len)
  obtain ⟨copied, copy, same⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 pre s preLen)
  subst copied
  let words := zero.from_slice (back s)
  refine ⟨words, ?_, ?_⟩
  · have index : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨Slice.len s⟩ =
        .ok (pre, zero.from_slice ∘ back) := by
      unfold core.array.Array.index_mut
      change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
        ⟨Slice.len s⟩ src) _ = _
      rw [run, Std.bind_ok]
      rfl
    unfold Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read payload.read_uint256
    change Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨Slice.len s⟩) _ = _
    rw [index, Std.bind_ok]
    change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64 pre s) _ = _
    rw [copy, Std.bind_ok]
    rfl
  · have content := backVal s
    rw [show src.val = zero.val from Array.val_to_slice _, Array.repeat_val] at content
    have full : (back s).val.length = (4#usize).val := by
      rw [content, List.length_setSlice!]
      rfl
    have shape : words.val = s.val ++ List.replicate (4 - s.val.length) 0#u64 := by
      rw [Array.from_slice_val _ _ full, content, List.setSlice!]
      simp only [Nat.sub_zero, Nat.zero_add, List.take_zero, List.nil_append, List.length_replicate,
        show (4#usize).val = 4 from rfl, Nat.min_eq_left bound, List.take_length, List.drop_replicate]
    rw [coefficient_words, shape, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]

theorem coefficient_u128_correct (low high : U64) :
    ∃ out, decimal_limb.coefficient_u128 low high = .ok out ∧
      out.val = low.val + radix * high.val := by
  let hi := UScalar.cast .U128 high
  let lo := UScalar.cast .U128 low
  obtain ⟨shifted, run, value, _⟩ := checked
    (U128.ShiftLeft_IScalar_spec hi 64#i32 (by decide) (by decide))
  have hbound : high.val < radix := U64.lt_succ_max high
  have lbound : low.val < radix := U64.lt_succ_max low
  change shifted.val = (hi.val <<< 64) % U128.size at value
  have fits : high.val <<< 64 < U128.size := by
    rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
    change high.val * 18446744073709551616 < 340282366920938463463374607431768211456
    change high.val < 18446744073709551616 at hbound
    omega
  rw [show hi.val = high.val from U64.cast_U128_val_eq high, Nat.mod_eq_of_lt fits] at value
  refine ⟨shifted ||| lo, ?_, ?_⟩
  · unfold decimal_limb.coefficient_u128
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (hi <<< 64#i32) _ = _
    rw [run, Std.bind_ok]
    rfl
  · rw [UScalar.val_or, value, show lo.val = low.val from U64.cast_U128_val_eq low,
      ← Nat.shiftLeft_add_eq_or_of_lt lbound, Nat.shiftLeft_eq]
    change high.val * radix + low.val = low.val + radix * high.val
    ring

theorem read_u64_correct (s : Slice U64) (len : s.val.length = 1) :
    ∃ word, U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read s = .ok word ∧
      word.val = wordsValue s.val := by
  obtain ⟨word, h⟩ : ∃ word, s.val = [word] := by
    cases h : s.val with
    | nil => simp [h] at len
    | cons head tail =>
      have : tail = [] := by simpa [h] using len
      exact ⟨head, by simp [this]⟩
  refine ⟨word, ?_, by simp [h]⟩
  simp [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read, payload.read_u64,
    Slice.index_usize, Slice.getElem?_Usize_eq, h]

theorem read_u128_correct (s : Slice U64) (pos : 0 < s.val.length)
    (bound : s.val.length ≤ 2) :
    ∃ word, U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read s = .ok word ∧
      word.val = wordsValue s.val := by
  have shape : (∃ low, s.val = [low]) ∨ ∃ low high, s.val = [low, high] := by
    generalize hs : s.val = words at pos bound ⊢
    obtain _ | ⟨low, _ | ⟨high, _ | ⟨w, ws⟩⟩⟩ := words
    all_goals simp_all
  unfold U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read payload.read_u128
  rcases shape with ⟨low, h⟩ | ⟨low, high, h⟩
  · have len : Slice.len s = 1#usize := by
      rw [UScalar.eq_equiv]; change s.val.length = 1; simp [h]
    refine ⟨core.convert.num.FromU128U64.from low, ?_, ?_⟩
    · simp [len, Slice.index_usize, Slice.getElem?_Usize_eq, h, Std.bind_ok]
    · simpa only [h, words_cons, words_nil, Nat.mul_zero, Nat.add_zero] using
        core.convert.num.FromU128U64.from_val_eq low
  · have len : Slice.len s ≠ 1#usize := by
      rw [Ne, UScalar.eq_equiv]; change s.val.length ≠ 1; simp [h]
    obtain ⟨w, run, value⟩ := coefficient_u128_correct low high
    refine ⟨w, ?_, ?_⟩
    · simpa [len, Slice.index_usize, Slice.getElem?_Usize_eq, h, Std.bind_ok] using run
    · simpa [h] using value

theorem cast_gap (gap : U64) (small : gap.val < 2 ^ 32) :
    (UScalar.cast .U32 gap).val = gap.val := by
  rw [UScalar.cast_val_eq]
  change gap.val % 2 ^ 32 = gap.val
  exact Nat.mod_eq_of_lt small

theorem two_words_split (u : U128) :
    ∃ high, (u >>> 64#i32) = Result.ok high ∧
      wordsValue [UScalar.cast .U64 u, UScalar.cast .U64 high] = u.val := by
  obtain ⟨high, run, value, _⟩ := checked
    (U128.ShiftRight_IScalar_spec u 64#i32 (by decide) (by decide))
  change high.val = u.val >>> 64 at value
  rw [Nat.shiftRight_eq_div_pow] at value
  have fit : high.val < radix := by
    rw [value]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).2 (U128.lt_succ_max u)
  refine ⟨high, run, ?_⟩
  simp only [words_cons, words_nil, Nat.mul_zero, Nat.add_zero, UScalar.cast_val_eq]
  change u.val % radix + radix * (high.val % radix) = u.val
  rw [Nat.mod_eq_of_lt fit, value]
  exact Nat.mod_add_div _ _


end Feelite.DecimalModuloProof
