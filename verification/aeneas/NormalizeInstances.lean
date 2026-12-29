import NormalizeModel
import TrailingZeroPadding
import DivisionQuantumScalarWidth
import NormalizeWordDivision
import NormalizeWordSearch
import DivisionArithmeticScale
import DivisionExtractedWords.NormalizeExtractedBridge
import DivisionValueBridges

namespace Feelite.DecimalNormalization

open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec
open feelite_decnum
open feelite_decnum.fixed_exact.normalized
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise IntrinsicPremise)

noncomputable local instance : DecimalNormalizeExtract.ExternalFunctions :=
  Feelite.NormalizeExtractedBridge.exactPrimitives

theorem from_wide_correct (c : Uint256) :
    ∃ out, StoredCoefficient.from_wide c = .ok out ∧
      storedMagnitude out = coefficientValue c ∧ storedWidth out := by
  obtain ⟨low, high, a, b, shape⟩ := List.length_eq_four.mp c.property
  have mag : coefficientValue c =
      low.val + 2 ^ 64 * (high.val + 2 ^ 64 * (a.val + 2 ^ 64 * (b.val + 2 ^ 64 * 0))) := by
    unfold coefficientValue
    rw [shape]
    rfl
  have large (h : a ≠ 0#u64 ∨ b ≠ 0#u64) : 2 ^ 128 ≤ coefficientValue c := by
    have pos (x : U64) (hx : x ≠ 0#u64) : 0 < x.val :=
      Nat.pos_of_ne_zero (fun h => hx (UScalar.eq_of_val_eq h))
    rw [mag]
    rcases h with h | h
    · have := pos a h
      omega
    · have := pos b h
      omega
  simp only [StoredCoefficient.from_wide, Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  split
  · split
    · obtain ⟨n, run, val⟩ := Feelite.TrailingZeros.packed_value low high
      change decimal_limb.coefficient_u128 low high = _ at run
      refine ⟨.Narrow n, by simp only [run, Std.bind_ok], ?_, trivial⟩
      change n.val = coefficientValue c
      rw [mag, val]
      change low.val + 2 ^ 64 * high.val =
        low.val + 2 ^ 64 * (high.val + 2 ^ 64 * (0 + 2 ^ 64 * (0 + 2 ^ 64 * 0)))
      ring
    · exact ⟨.Wide c, rfl, rfl, large (Or.inr (by assumption))⟩
  · exact ⟨.Wide c, rfl, rfl, large (Or.inl (by assumption))⟩

private theorem read_uint256_observes (words : Slice U64) (short : words.val.length ≤ 4) :
    ∃ out, payload.read_uint256 words = .ok out ∧ coefficientValue out = wordsValue words.val := by
  obtain ⟨pre, back, index, copy, value⟩ := coefficient_copy_value words short
  refine ⟨back words, ?_, value⟩
  unfold payload.read_uint256
  simp only [index, Std.bind_ok, Std.uncurry_apply_pair, copy]

private theorem trimmed_lower {xs : List U64} (trim : NonzeroEnd xs) (nonempty : xs ≠ []) :
    radix ^ (xs.length - 1) ≤ wordsValue xs := by
  induction xs with
  | nil => contradiction
  | cons first xs ih =>
    cases xs with
    | nil =>
      have pos := Nat.pos_of_ne_zero (trim first (by simp))
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, pow_zero, words_cons,
        words_nil, Nat.mul_zero, Nat.add_zero]
      omega
    | cons second rest =>
      have tail : NonzeroEnd (second :: rest) := by
        intro last h
        exact trim last (by simpa using h)
      have bound := Nat.mul_le_mul_left radix (ih tail (by simp))
      rw [words_cons]
      have step : (List.length (first :: second :: rest) - 1) =
          (List.length (second :: rest) - 1) + 1 := by simp
      rw [step, pow_succ']
      exact bound.trans (Nat.le_add_left _ _)

theorem from_words_correct (words : Slice U64) (trim : NonzeroEnd words.val) :
    ∃ r, StoredCoefficient.from_words words = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = wordsValue words.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ wordsValue words.val := by
  have len : (Slice.len words).val = words.val.length := rfl
  have large {n : Nat} (lower : n + 1 ≤ words.val.length) :
      radix ^ n ≤ wordsValue words.val := by
    have nonempty : words.val ≠ [] := by intro empty; simp [empty] at lower
    exact (Nat.pow_le_pow_right (by decide : 0 < radix) (by omega)).trans (trimmed_lower trim nonempty)
  have wide (n : Nat) (length : words.val.length = n) (lo : 3 ≤ n) (hi : n ≤ 4) :
      ∃ out, payload.read_uint256 words = .ok out ∧
        storedMagnitude (.Wide out) = wordsValue words.val ∧ storedWidth (.Wide out) := by
    obtain ⟨out, run, mag⟩ := read_uint256_observes words (length ▸ hi)
    refine ⟨out, run, mag, ?_⟩
    change 2 ^ 128 ≤ coefficientValue out
    rw [mag]
    exact large (n := 2) (by omega)
  unfold StoredCoefficient.from_words
  simp only [len]
  split
  · rename_i empty
    have nil : words.val = [] := List.length_eq_zero_iff.mp empty
    exact ⟨.Ok (.Narrow 0#u128), rfl, by simp only [storedMagnitude, nil, words_nil]; rfl, trivial⟩
  · rename_i length
    have short := List.length_eq_one_iff.mp length
    obtain ⟨low, shape⟩ := short
    refine ⟨.Ok (.Narrow (core.convert.num.FromU128U64.from low)), ?_, ?_, trivial⟩
    · simp only [Slice.index_usize, Slice.getElem?_Usize_eq, shape,
        show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, Std.lift, Std.bind_ok]
    · rw [shape]
      change (core.convert.num.FromU128U64.from low).val = _
      rw [core.convert.num.FromU128U64.from_val_eq, words_cons, words_nil, mul_zero, add_zero]
  · rename_i length
    obtain ⟨low, high, shape⟩ := List.length_eq_two.mp length
    obtain ⟨n, run, mag⟩ := Feelite.TrailingZeros.packed_value low high
    change decimal_limb.coefficient_u128 low high = _ at run
    refine ⟨.Ok (.Narrow n), ?_, ?_, trivial⟩
    · simp only [Slice.index_usize, Slice.getElem?_Usize_eq, shape,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, run]
    · change n.val = wordsValue words.val
      rw [mag, shape, words_cons, words_cons, words_nil]
      rfl
  · rename_i length
    obtain ⟨out, run, value, width⟩ := wide 3 length (by decide) (by decide)
    exact ⟨.Ok (.Wide out), by simp only [run, Std.bind_ok], value, width⟩
  · rename_i length
    obtain ⟨out, run, value, width⟩ := wide 4 length (by decide) (by decide)
    exact ⟨.Ok (.Wide out), by simp only [run, Std.bind_ok], value, width⟩
  · refine ⟨.Err .Unrepresentable, rfl, ?_⟩
    apply large (n := 4)
    by_contra! short
    have cases : words.val.length = 0 ∨ words.val.length = 1 ∨ words.val.length = 2 ∨
        words.val.length = 3 ∨ words.val.length = 4 := by omega
    rcases cases with a | a | a | a | a <;> contradiction

theorem strip_to_stored_correct {W : Nat}
    (outer : @OuterContractsFor Feelite.NormalizeExtractedBridge.exactPrimitives W)
    (words scratch : Slice U64) (limit : I128)
    (trim : NonzeroEnd words.val) (width : words.val.length ≤ W)
    (room : words.val.length ≤ scratch.val.length) (nonnegative : 0 ≤ limit.val) (positive : 0 < wordsValue words.val) :
    ∃ r written work, ∃ q k : Nat,
      strip_to_stored words scratch limit = .ok (r, written, work) ∧
      wordsValue words.val = q * 10 ^ k ∧ (k : Int) ≤ limit.val ∧
      ((k : Int) < limit.val → q % 10 ≠ 0) ∧
      match r with
      | .Ok (v, removed) => storedMagnitude v = q ∧ removed.val = k ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ q := by
  obtain ⟨out, count, ⟨written, work⟩, run, proof, _, _⟩ :=
    Feelite.TrailingZeros.strip_decimal_trailing_zeros_correct outer words scratch limit trim width room
  rw [Feelite.NormalizeExtractedBridge.stripDecimalTrailingZerosSame] at run
  have bound : (count.val.toNat : Int) ≤ limit.val := by
    have b := proof.bound
    rw [max_eq_left nonnegative] at b
    omega
  have stop : (count.val.toNat : Int) < limit.val → wordsValue out.val % 10 ≠ 0 := by
    intro below
    rcases proof.stopped with atCap | empty | reduced
    · rw [max_eq_left nonnegative] at atCap
      omega
    · have relation := proof.value
      rw [empty, words_nil, Nat.zero_mul] at relation
      omega
    · exact reduced
  obtain ⟨r, store, spec⟩ := from_words_correct out proof.trimmed
  unfold strip_to_stored
  simp only [Std.bind_ok, run, Std.uncurry_apply_pair,
    store, core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Ok v =>
    exact ⟨.Ok (v, count), written, work, wordsValue out.val, count.val.toNat, by simp only [Std.bind_ok],
      proof.value, bound, stop, spec.1, (Int.toNat_of_nonneg proof.nonneg).symm, spec.2⟩
  | Err err =>
    cases err
    refine ⟨.Err .Unrepresentable, written, work, wordsValue out.val, count.val.toNat, ?_,
      proof.value, bound, stop, spec⟩
    simp only [Std.bind_ok, Std.bind_tc_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

private theorem widenRemoved (n : U32) :
    ∃ i, feelite_decnum.I128.Insts.CoreConvertFromU32.from n = .ok i ∧ i.val = n.val := by
  refine ⟨UScalar.hcast .I128 n, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  change (n.val : Int).bmod (2 ^ 128) = _
  have h := U32.lt_succ_max n
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem signedCastCorrect : NormalizeSignedCast := by
  intro e
  obtain ⟨fits, outside⟩ := DivisionOperandScale.toI64 e
  exact ⟨fits, fun h => ⟨(), outside h⟩⟩

private theorem unsignedCastCorrect : NormalizeUnsignedCast :=
  fun e lo hi => (DivisionOperandScale.toU64 e).1 ⟨lo, hi⟩

private def scalarStripLimit (limit : I128) : U64 :=
  IScalar.hcast .U64 (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX))

private theorem scalarStripLimit_val (limit : I128) (nonnegative : 0 ≤ limit.val) :
    ((scalarStripLimit limit).val : Int) = min limit.val (2 ^ 64 - 1) := by
  let cap := UScalar.hcast .I128 core.num.U64.MAX
  have capVal : cap.val = 2 ^ 64 - 1 := by decide +kernel
  let limited := core.cmp.impls.OrdI128.min limit cap
  have limitedVal : limited.val = min limit.val (2 ^ 64 - 1) := by
    rw [core.cmp.impls.OrdI128.min_val, capVal]
  have lo : 0 ≤ limited.val := by omega
  have hi : limited.val < 2 ^ 64 := by omega
  change ((IScalar.hcast .U64 limited).val : Int) = _
  rw [IScalar.hcast_val_eq]
  change ((limited.val % (2 ^ 64)).toNat : Int) = _
  rw [Int.emod_eq_of_lt lo hi, Int.toNat_of_nonneg lo, limitedVal]

theorem normalize64_from_pad
    (pad : ∀ c p, 0 < (c : U64).val →
      ∃ r, U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad c p = .ok r ∧
        match r with
        | .Ok v => storedMagnitude v = c.val * 10 ^ p.val ∧ storedWidth v
        | .Err .Unrepresentable => 2 ^ 256 ≤ c.val * 10 ^ p.val) :
    NormalizePremise (fun n : U64 => n.val)
      (normalize U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization) := by
  apply normalize_correct signedCastCorrect unsignedCastCorrect
  intro c
  constructor
  · simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.is_zero]
    congr 1
    by_cases h : c = 0#u64
    · subst c
      rfl
    · have notVal : c.val ≠ 0 := fun eq => h (UScalar.eq_of_val_eq eq)
      simp [h, notVal]
  · exact pad c
  · intro limit nonnegative pos
    let capped := scalarStripLimit limit
    have capVal : (capped.val : Int) = min limit.val (2 ^ 64 - 1) :=
      scalarStripLimit_val limit nonnegative
    obtain ⟨out, removed, run, bound, small, value, _, stopped⟩ :=
      Feelite.TrailingZeros.strip_u64_correct c capped
    obtain ⟨i, widen, iVal⟩ := widenRemoved removed
    let n := core.convert.num.FromU128U64.from out
    have nVal : n.val = out.val := core.convert.num.FromU128U64.from_val_eq out
    refine ⟨.Ok (.Narrow n, i), out.val, removed.val, ?_, value, by omega,
      fun below => stopped (Nat.ne_of_gt pos) (by omega), nVal, iVal, trivial⟩
    simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
      feelite_decnum.I128.Insts.CoreConvertFromU64.from, Std.lift, Std.bind_ok,
      ← show capped = IScalar.hcast .U64
        (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) from rfl,
      U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
      run, Std.bind_ok, Std.uncurry_apply_pair,
      U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, widen]
    rfl

private theorem pad_wide_correct
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (c : Uint256) (places : U64) :
    ∃ r, StoredCoefficient.pad_wide c places = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = coefficientValue c * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ coefficientValue c * 10 ^ places.val := by
  obtain ⟨scaled, fits, run, fitsIff, mag, _⟩ := DivisionOperandScale.scale_correct mul first c places
  cases fits with
  | false =>
    simp only [Bool.false_eq_true, false_iff] at fitsIff
    exact ⟨.Err .Unrepresentable, by
      simp only [StoredCoefficient.pad_wide,
        run, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte],
      Nat.le_of_not_gt fitsIff⟩
  | true =>
    obtain ⟨out, store, value, width⟩ := from_wide_correct scaled
    refine ⟨.Ok out, ?_, value.trans (mag rfl), width⟩
    simp only [StoredCoefficient.pad_wide,
      run, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, store]

private theorem scalar_width {w : Nat} (x : BitVec w) (bits : U32)
    (bitsVal : bits.val = w) (small : w < 2 ^ 32) :
    ∃ width, (bits - (⟨(BitVec.leadingZeros x : BitVec 32)⟩ : U32) : Result U32) = .ok width ∧
      width.val ≤ w ∧ x.toNat < 2 ^ width.val := by
  let zeros := (⟨(BitVec.leadingZeros x : BitVec 32)⟩ : U32)
  have lead : BitVec.leadingZeros x = if x.toNat = 0 then w else w - (x.toNat.log2 + 1) := by
    unfold BitVec.leadingZeros
    rw [← Nat.log2_eq_log_two]
    have zero : x = 0 ↔ x.toNat = 0 := BitVec.toNat_inj.symm
    by_cases h : x.toNat = 0
    · rw [ite_eq_left h, ite_eq_left (zero.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt zero.mp h)]
      omega
  have zerosVal : zeros.val = BitVec.leadingZeros x := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [lead]
    split <;> omega
  have zerosBound : zeros.val ≤ bits.val := by
    rw [zerosVal, bitsVal, lead]
    split <;> omega
  obtain ⟨width, run, val, _⟩ := checked (U32.sub_spec (x := bits) (y := zeros) zerosBound)
  refine ⟨width, run, by omega, ?_⟩
  rw [val, bitsVal, zerosVal, lead]
  by_cases pos : x.toNat = 0
  · simp [pos]
  · rw [ite_eq_right pos]
    have log := (Nat.log2_lt pos).mpr x.isLt
    rw [show w - (w - (x.toNat.log2 + 1)) = x.toNat.log2 + 1 by omega]
    exact (Nat.log2_lt pos).mp (Nat.lt_succ_self _)

private theorem power128_correct (places : U32) (bound : places.val ≤ 38) :
    ∃ d, decimal_limb.power10_u128 places = .ok d ∧ d.val = 10 ^ places.val := by
  obtain ⟨table, tableRun, rows⟩ := Feelite.DivisionQuantumScalarWidth.powers10_correct
  let i := UScalar.cast .Usize places
  have iVal : i.val = places.val := U32.cast_Usize_val_eq places
  have inTable : i.val < 78 := by omega
  obtain ⟨row, read, rowVal⟩ := checked
    (Array.index_usize_spec table i (by change i.val < table.val.length; rwa [table.property]))
  obtain ⟨low, high, upper, top, shape⟩ := List.length_eq_four.mp row.property
  obtain ⟨d, dRun, dVal⟩ := Feelite.DivisionQuantumScalarWidth.coefficient_u128_correct low high
  have total : wordsValue row.val = 10 ^ places.val := by
    rw [rowVal, ← iVal]
    exact rows _ inTable
  rw [shape] at total
  change low.val + 2 ^ 64 * (high.val + 2 ^ 64 * (upper.val + 2 ^ 64 * (top.val + 2 ^ 64 * 0))) = _ at total
  have fit : (10 : Nat) ^ places.val < 2 ^ 128 :=
    (Nat.pow_le_pow_right (by decide) bound).trans_lt (by decide)
  refine ⟨d, ?_, ?_⟩
  · simp only [decimal_limb.power10_u128, tableRun, Std.bind_ok, Std.lift,
      ← show i = UScalar.cast .Usize places from rfl, read]
    simpa only [Array.index_usize, Array.getElem?_Usize_eq, shape,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok] using dRun
  · rw [dVal]
    change low.val + 2 ^ 64 * high.val = _
    omega

private theorem scalar_pad {ty : UScalarTy} (self : UScalar ty) (places : U64)
    (limit : U64) (limitVal : limit.val ≤ 38)
    (bits : U32) (bitsVal : bits.val = ty.numBits) (bound : ty.numBits ≤ 128)
    (bitLen : Result U32)
    (bitCorrect : ∃ width, bitLen = .ok width ∧ width.val ≤ ty.numBits ∧ self.val < 2 ^ width.val)
    (scale : U32 → Result (UScalar ty))
    (scaleCorrect : ∀ k, k.val ≤ limit.val → self.val * 10 ^ k.val < 2 ^ ty.numBits →
      ∃ out, scale k = .ok out ∧ out.val = self.val * 10 ^ k.val)
    (store : UScalar ty → Result StoredCoefficient)
    (storeCorrect : ∀ x, ∃ v, store x = .ok v ∧ storedMagnitude v = x.val ∧ storedWidth v)
    (wide : Result (core.result.Result StoredCoefficient FixedExactError))
    (wideCorrect : ∃ r, wide = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = self.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ self.val * 10 ^ places.val) :
    ∃ r, (do
      if places ≤ limit then
        let width ← bitLen
        let table ← decimal_limb.POWER10_BITS
        let powerWidth ← table.index_usize (UScalar.cast .Usize places)
        let combined ← width + powerWidth
        if combined ≤ bits then
          let x ← scale (UScalar.cast .U32 places)
          let v ← store x
          ok (core.result.Result.Ok v)
        else wide
      else wide) = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = self.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ self.val * 10 ^ places.val := by
  by_cases within : places ≤ limit
  · have placesBound : places.val ≤ limit.val := within
    obtain ⟨width, widthRun, widthBound, selfFit⟩ := bitCorrect
    obtain ⟨table, tableRun, widths⟩ := Feelite.DivisionQuantumScalarWidth.powerBitTable
    let i := UScalar.cast .Usize places
    let k := UScalar.cast .U32 places
    have kVal : k.val = places.val := by
      change places.val % 2 ^ 32 = _
      exact Nat.mod_eq_of_lt (by omega)
    have iVal : i.val = places.val := by
      change (UScalar.cast .Usize places).val = _
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have ptr : 32 ≤ UScalarTy.Usize.numBits := by
        change 32 ≤ System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> omega
      exact (show places.val < 2 ^ 32 by omega).trans_le (Nat.pow_le_pow_right (by decide) ptr)
    have valid : i.val < 78 := by omega
    obtain ⟨powerWidth, indexed, entry⟩ := checked
      (Array.index_usize_spec table i (by change i.val < table.val.length; rwa [table.property]))
    obtain ⟨powerFit, powerBound⟩ := widths i.val valid
    rw [← entry, iVal] at powerFit
    rw [← entry] at powerBound
    obtain ⟨combined, added, sum⟩ := checked (U32.add_spec (x := width) (y := powerWidth) (by scalar_tac))
    simp only [Std.bind_tc_eq, within, ↓reduceIte, widthRun, tableRun, Std.bind_ok,
      ← show i = UScalar.cast .Usize places from rfl, indexed, added,
      ← show k = UScalar.cast .U32 places from rfl]
    by_cases fits : combined ≤ bits
    · rw [ite_eq_left fits]
      have accepted : combined.val ≤ bits.val := fits
      have product := Nat.mul_lt_mul_of_lt_of_le selfFit powerFit.le (Nat.pow_pos (by decide))
      rw [← pow_add, ← sum] at product
      have range : self.val * 10 ^ k.val < 2 ^ ty.numBits := by
        rw [kVal]
        exact product.trans_le (Nat.pow_le_pow_right (by decide) (bitsVal ▸ accepted))
      obtain ⟨out, scaled, outVal⟩ := scaleCorrect k (by omega) range
      obtain ⟨v, stored, mag, canonical⟩ := storeCorrect out
      exact ⟨.Ok v, by simp only [scaled, stored, Std.bind_ok], by rw [mag, outVal, kVal], canonical⟩
    · simpa only [ite_eq_right fits] using wideCorrect
  · simpa only [ite_eq_right within] using wideCorrect

private theorem wide_from_scalar (x : U128) (places : U64)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) :
    ∃ r, (do
      let hi ← x >>> 64#i32
      StoredCoefficient.pad_wide (Array.make 4#usize [UScalar.cast .U64 x,
        UScalar.cast .U64 hi, 0#u64, 0#u64]) places) = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = x.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ x.val * 10 ^ places.val := by
  obtain ⟨hi, shift, val⟩ := Feelite.TrailingZeros.scalar_words x
  obtain ⟨r, run, correct⟩ := pad_wide_correct mul first
    (Array.make 4#usize [UScalar.cast .U64 x, UScalar.cast .U64 hi, 0#u64, 0#u64]) places
  rw [val] at correct
  exact ⟨r, by simp only [Std.bind_tc_eq, shift, Std.bind_ok, run], correct⟩

set_option maxHeartbeats 800000 in
theorem pad64_correct
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (c places : U64) :
    ∃ r, U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad c places = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = c.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ c.val * 10 ^ places.val := by
  convert scalar_pad c places 19#u64 (by decide) core.num.U64.BITS rfl (by decide)
    (U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len c) ?_
    (U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale c) ?_
    U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored ?_
    (do
      let w ← U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide c
      StoredCoefficient.pad_wide w places) ?_ using 1
  · simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad,
      Std.bind_tc_eq, Std.lift, Std.bind_ok]
  · simpa only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len,
      core.num.U64.leading_zeros, UScalarTy.U64_numBits_eq, UScalar.val, Std.lift, Std.bind_ok] using scalar_width c.bv core.num.U64.BITS rfl (by decide)
  · intro k bound fit
    obtain ⟨factor, factorRun, factorVal⟩ := Feelite.AggregateDecimalDownshift.small_power10_correct k bound
    obtain ⟨out, run, val⟩ := checked (U64.mul_spec (x := c) (y := factor) (by scalar_tac))
    exact ⟨out, by simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale,
      factorRun, Std.bind_ok, run], by rwa [← factorVal]⟩
  · intro x
    exact ⟨.Narrow (core.convert.num.FromU128U64.from x), by
      simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, Std.bind_ok],
      core.convert.num.FromU128U64.from_val_eq _, trivial⟩
  · simpa only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide,
      core.convert.num.FromU128U64.from_val_eq, Std.bind_tc_eq, Std.lift, Std.bind_ok,
      Std.bind_assoc] using
      wide_from_scalar (core.convert.num.FromU128U64.from c) places mul first

set_option maxHeartbeats 800000 in
theorem pad128_correct
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (c : U128) (places : U64) :
    ∃ r, U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad c places = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = c.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ c.val * 10 ^ places.val := by
  convert scalar_pad c places 38#u64 (by decide) core.num.U128.BITS rfl (by decide)
    (U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len c) ?_
    (U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale c) ?_
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored ?_
    (do
      let w ← U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide c
      StoredCoefficient.pad_wide w places) ?_ using 1
  · simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad,
      Std.bind_tc_eq, Std.lift, Std.bind_ok]
  · simpa only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len,
      core.num.U128.leading_zeros, UScalarTy.U128_numBits_eq, UScalar.val, Std.lift, Std.bind_ok] using scalar_width c.bv core.num.U128.BITS rfl (by decide)
  · intro k bound fit
    obtain ⟨factor, factorRun, factorVal⟩ := power128_correct k bound
    obtain ⟨out, run, val⟩ := checked (U128.mul_spec (x := c) (y := factor) (by scalar_tac))
    exact ⟨out, by simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale,
      factorRun, Std.bind_ok, run], by rwa [← factorVal]⟩
  · intro x
    exact ⟨.Narrow x, by
      simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
        core.convert.FromSame.from, Std.lift, Std.bind_ok], rfl, trivial⟩
  · simpa only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide,
      core.convert.FromSame.from, Std.bind_tc_eq, Std.lift, Std.bind_ok, Std.bind_assoc] using
      wide_from_scalar c places mul first

private theorem normalize256_leaves
    (padding : PaddingPremise decimal_factors.Uint256.remove_decimal_padding)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) :
    ∀ c, NormalizationLeaves Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization
      c (coefficientValue c) := by
  intro c
  constructor
  · exact is_zero_correct c
  · exact fun places _ => pad_wide_correct mul first c places
  · intro limit nonnegative pos
    let capped := scalarStripLimit limit
    have capVal : (capped.val : Int) = min limit.val (2 ^ 64 - 1) :=
      scalarStripLimit_val limit nonnegative
    obtain ⟨out, removed, run, bound, small, value, _, stopped⟩ := padding c capped
    obtain ⟨i, widen, iVal⟩ := widenRemoved removed
    obtain ⟨v, store, mag, width⟩ := from_wide_correct out
    refine ⟨.Ok (v, i), coefficientValue out, removed.val, ?_, value, by omega,
      fun below => stopped (Nat.ne_of_gt pos) (by omega), mag, iVal, width⟩
    simp only [Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
      feelite_decnum.I128.Insts.CoreConvertFromU64.from, Std.lift, Std.bind_ok,
      ← show capped = IScalar.hcast .U64
        (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) from rfl,
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
      run, Std.bind_ok, Std.uncurry_apply_pair, widen, store]

theorem normalize256_from_padding
    (padding : PaddingPremise decimal_factors.Uint256.remove_decimal_padding)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise coefficientValue
      (normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization) :=
  normalize_correct signedCastCorrect unsignedCastCorrect (normalize256_leaves padding mul first)

theorem normalize256_observes_at_distance
    (padding : PaddingPremise decimal_factors.Uint256.remove_decimal_padding)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (c : Uint256) (e : I128) (negative : Bool) (domain : DistanceFits e.val) :
    ∃ r, normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization c e negative = .ok r ∧
      NormalizeObservation (normalizeInputValue (coefficientValue c) e negative) r ∧ WidthCanonical r := by
  refine normalize_observes_at_distance signedCastCorrect unsignedCastCorrect
    (normalize256_leaves padding mul first c) e negative domain ?_
  intro _ distance outside
  exact ⟨(), (DivisionOperandScale.toU64 distance).2 (by omega)⟩

open Feelite.TrailingZeros (strip_u128_correct remove_decimal_padding_correct)
open Feelite.NormalizeExtractedBridge (exactPrimitives removeDecimalPaddingSame)

theorem normalize64_extracted
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise (fun n : U64 => n.val)
      (normalize U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization) :=
  normalize64_from_pad (fun c p _ => pad64_correct mul first c p)

theorem padding128_extracted (zeros : @TrailingZerosContract exactPrimitives) :
    ScalarPaddingPremise (fun n : U128 => n.val) decimal_factors.strip_u128_trailing_zeros := by
  have same : @DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros exactPrimitives =
      decimal_factors.strip_u128_trailing_zeros := by
    with_unfolding_all rfl
  rw [← same]
  exact strip_u128_correct zeros

theorem normalize128_extracted
    (zeros : @TrailingZerosContract exactPrimitives)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise (fun n : U128 => n.val)
      (normalize U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization) := by
  apply normalize_correct signedCastCorrect unsignedCastCorrect
  intro c
  constructor
  · simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.is_zero]
    congr 1
    by_cases h : c = 0#u128
    · subst c
      rfl
    · have notVal : c.val ≠ 0 := fun eq => h (UScalar.eq_of_val_eq eq)
      simp [h, notVal]
  · exact fun places _ => pad128_correct mul first c places
  · intro limit nonnegative pos
    let capped := scalarStripLimit limit
    have capVal : (capped.val : Int) = min limit.val (2 ^ 64 - 1) :=
      scalarStripLimit_val limit nonnegative
    obtain ⟨out, removed, run, bound, small, value, _, stopped⟩ := padding128_extracted zeros c capped
    obtain ⟨i, widen, iVal⟩ := widenRemoved removed
    refine ⟨.Ok (.Narrow out, i), out.val, removed.val, ?_, value, by omega,
      fun below => stopped (Nat.ne_of_gt pos) (by omega), rfl, iVal, trivial⟩
    simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
      feelite_decnum.I128.Insts.CoreConvertFromU64.from, Std.lift, Std.bind_ok,
      ← show capped = IScalar.hcast .U64
        (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) from rfl,
      U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
      run, Std.bind_ok, Std.uncurry_apply_pair,
      U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, widen]
    rfl

theorem normalizationOuter (W : Nat)
    (zeros : @TrailingZerosContract exactPrimitives)
    (search : Feelite.SliceSearch.LastIndex (@Feelite.NormalizeWordSearch.find exactPrimitives)) :
    @OuterContractsFor exactPrimitives W :=
  ⟨zeros, widenRemoved,
    WordDivisionModel.separate_of_traversal W rfl,
    WordDivisionModel.normalizationWidth_of_correspondence W WordDivisionTraversal.agrees,
    trim_contract_of_search (NormalizeWordSearch.premiseFor search W) ⟨rfl, fun _ _ => rfl⟩⟩

theorem padding256_extracted
    (zeros : @TrailingZerosContract exactPrimitives)
    (search : Feelite.SliceSearch.LastIndex (@Feelite.NormalizeWordSearch.find exactPrimitives)) :
    PaddingPremise decimal_factors.Uint256.remove_decimal_padding := by
  have outer := normalizationOuter 4 zeros search
  intro a limit
  rw [← removeDecimalPaddingSame]
  exact remove_decimal_padding_correct le_rfl outer a limit

theorem normalize256_extracted
    (zeros : @TrailingZerosContract exactPrimitives)
    (search : Feelite.SliceSearch.LastIndex (@Feelite.NormalizeWordSearch.find exactPrimitives))
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise coefficientValue
      (normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization) :=
  normalize256_from_padding (padding256_extracted zeros search) mul first

#print axioms normalize64_extracted
#print axioms normalize128_extracted
#print axioms normalize256_extracted

theorem normalize_buffer {W : Type} {width : Nat} (buffer : NormalizationBuffer W)
    (outer : @OuterContractsFor Feelite.NormalizeExtractedBridge.exactPrimitives width)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (c : WideNormalization W) (input : Slice U64) (back : Slice U64 → W)
    (bufferRun : buffer.words_mut c.words = .ok (input, back))
    (inside : c.used.val ≤ input.val.length) (bounded : c.used.val ≤ width)
    (trim : NonzeroEnd (input.val.take c.used.val))
    (exp : I128) (negative : Bool) (domain : DistanceFits exp.val) :
    ∃ r, normalize (WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization buffer)
      c exp negative = .ok r ∧
      NormalizeObservation (normalizeInputValue (wordsValue (input.val.take c.used.val)) exp negative) r ∧
      WidthCanonical r := by
  let inst := WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization buffer
  obtain ⟨words, prefixRun⟩ := prefixSlice input c.used inside
  obtain ⟨out, restore, mutableRun⟩ := mutPrefix input c.used inside
  have same : out = words := Slice.ext out words (mutableRun.val.trans prefixRun.val.symm)
  subst out
  have wordsTrim : NonzeroEnd words.val := prefixRun.val.symm ▸ trim
  have magnitude : wordsValue words.val = wordsValue (input.val.take c.used.val) := congrArg wordsValue prefixRun.val
  have leaves : NormalizationLeaves inst c (wordsValue words.val) := by
    constructor
    · have zeroIff : (c.used = 0#usize) ↔ wordsValue words.val = 0 := by
        constructor
        · intro h
          have empty : words.val = [] := List.length_eq_zero_iff.mp (by rw [prefixRun.length, h]; rfl)
          rw [empty, words_nil]
        · intro h
          have empty : words.val = [] := by
            by_contra hz
            exact (Nat.ne_of_gt (Feelite.TrailingZeros.value_pos_of_nonempty hz wordsTrim)) h
          apply UScalar.eq_of_val_eq
          rw [← prefixRun.length, empty]
          rfl
      change Result.ok (decide (c.used = 0#usize)) = Result.ok (decide (wordsValue words.val = 0))
      rw [decide_eq_decide.mpr zeroIff]
    · intro places _
      change ∃ r, WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad
        buffer c places = .ok r ∧ _
      unfold WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad
      by_cases long : c.used > 4#usize
      · refine ⟨.Err .Unrepresentable, by rw [ite_eq_left long], ?_⟩
        have longVal : 4 < c.used.val := long
        have bound : radix ^ 4 ≤ wordsValue words.val := by
          have nonempty : words.val ≠ [] := by
            intro h
            have v := prefixRun.length
            rw [h] at v
            simp at v
            omega
          have width : 4 ≤ words.val.length - 1 := by rw [prefixRun.length]; omega
          exact (Nat.pow_le_pow_right (by decide : 0 < radix) width).trans (trimmed_lower wordsTrim nonempty)
        exact bound.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 10)))
      · have short : words.val.length ≤ 4 := by
          rw [prefixRun.length]
          exact le_of_not_gt long
        obtain ⟨u, read, value⟩ := read_uint256_observes words short
        obtain ⟨r, run, spec⟩ := pad_wide_correct mul first u places
        refine ⟨r, ?_, ?_⟩
        · simp only [ite_eq_right long, bufferRun, Std.bind_ok, Std.uncurry_apply_pair,
            prefixRun.run, read, run]
        · rwa [value] at spec
    · intro limit nonnegative positive
      have finish (scratch : Slice U64) (room : words.val.length ≤ scratch.val.length) :=
        strip_to_stored_correct outer words scratch limit wordsTrim
          (prefixRun.length.trans_le bounded)
          room nonnegative positive
      change ∃ r q k,
        WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip
          buffer c limit = .ok r ∧ _
      unfold WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip
      simp only [bufferRun, Std.bind_ok, Std.uncurry_apply_pair, mutableRun.run]
      by_cases small : c.used ≤ 8#usize
      · let scratch := (Array.repeat 8#usize (0#u64)).to_slice
        have room : words.val.length ≤ scratch.val.length := by
          change words.val.length ≤ (Array.repeat 8#usize (0#u64)).to_slice.length
          rw [Array.length_to_slice, prefixRun.length]
          exact small
        obtain ⟨r, _, _, q, k, run, spec⟩ := finish scratch room
        refine ⟨r, q, k, ?_, spec⟩
        simp only [ite_eq_left small, Std.lift, Array.to_slice_mut, Std.bind_ok,
          Std.uncurry_apply_pair, ← show scratch = (Array.repeat 8#usize (0#u64)).to_slice from rfl,
          run]
      · obtain ⟨v, create, _, count⟩ := checked
          (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 c.used rfl)
        have room : words.val.length ≤ v.slice.val.length := by
          rw [prefixRun.length]
          change c.used.val ≤ v.length
          rw [count]
        obtain ⟨r, _, _, q, k, run, spec⟩ := finish v.slice room
        refine ⟨r, q, k, ?_, spec⟩
        simp only [ite_eq_right small, create, Std.bind_ok, Std.lift, alloc.vec.Vec.deref_mut,
          Std.uncurry_apply_pair, run]
  rw [← magnitude]
  refine normalize_observes_at_distance signedCastCorrect unsignedCastCorrect leaves exp negative domain ?_
  intro _ e far
  exact ⟨(), (DivisionOperandScale.toU64 e).2 (by omega)⟩

def NormalizeWordsObservation (words : alloc.vec.Vec U64) (used : Usize)
    (exp : I128) (negative : Bool) : Prop :=
    ∃ r raw, normalize_words words used exp negative = .ok r ∧
      normalize (WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization
        alloc.vec.VecU64.Insts.Feelite_decnumFixed_exactNormalizedNormalizationBuffer)
        ⟨words, used⟩ exp negative = .ok raw ∧
      r = (match raw with | .Ok d => .Ok (toFixed d) | .Err e => .Err e) ∧
      NormalizeObservation (normalizeInputValue (wordsValue (words.val.take used.val)) exp negative) raw ∧
      WidthCanonical raw

theorem normalize_words_observes_bounded {width : Nat}
    (outer : @OuterContractsFor Feelite.NormalizeExtractedBridge.exactPrimitives width)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (words : alloc.vec.Vec U64) (used : Usize)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (inside : used.val ≤ words.val.length) (bounded : used.val ≤ width)
    (trim : NonzeroEnd (words.val.take used.val))
    (exp : I128) (negative : Bool) (domain : DistanceFits exp.val) :
    NormalizeWordsObservation words used exp negative := by
  unfold NormalizeWordsObservation
  obtain ⟨back, viewRun⟩ := view words
  obtain ⟨raw, run, observation, width⟩ := normalize_buffer
    alloc.vec.VecU64.Insts.Feelite_decnumFixed_exactNormalizedNormalizationBuffer outer mul first
    ⟨words, used⟩ words.slice back viewRun inside bounded trim exp negative domain
  unfold normalize_words
  rw [run, Std.bind_ok]
  cases raw with
  | Ok d =>
    refine ⟨.Ok (toFixed d), .Ok d, ?_, rfl, rfl, observation, width⟩
    simp only [core.result.Result.map,
      P.Insts.CoreOpsFunctionFnOnceTupleExactDecimalFixedExactDecimal.call_once,
      Feelite.DivisionEquiv.into_fixed_eq_toFixed, Std.bind_tc_ok]
  | Err e =>
    cases e
    exact ⟨.Err .Unrepresentable, .Err .Unrepresentable, rfl, rfl, rfl, observation, width⟩

theorem normalize_words_observes
    (zeros : @TrailingZerosContract exactPrimitives)
    (search : Feelite.SliceSearch.LastIndex (@Feelite.NormalizeWordSearch.find exactPrimitives))
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (words : alloc.vec.Vec U64) (used : Usize)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (inside : used.val ≤ words.val.length)
    (trim : NonzeroEnd (words.val.take used.val))
    (exp : I128) (negative : Bool) (domain : DistanceFits exp.val) :
    NormalizeWordsObservation words used exp negative :=
  normalize_words_observes_bounded (normalizationOuter used.val zeros search)
    mul first words used view inside le_rfl trim exp negative domain

#print axioms from_wide_correct
#print axioms from_words_correct
#print axioms strip_to_stored_correct
#print axioms normalize64_from_pad
#print axioms normalize256_from_padding
#print axioms normalize_buffer
#print axioms normalize_words_observes
end Feelite.DecimalNormalization
