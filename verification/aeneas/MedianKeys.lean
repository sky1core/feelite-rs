import MedianAlignment
import Batteries.Tactic.OpenPrivate

namespace Feelite.MedianPair

open Aeneas Aeneas.Std Result
open feelite.feelite_decnum
open DivisionProof (checked)
open IteratorOrder (radix wordsValue words_snoc)

private theorem word_count (x : ExactRef) (k : Nat)
    (top : ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0)
    (bound : wordsValue x.coefficient.val < 2 ^ (64 * k)) :
    x.coefficient.val.length ≤ k := by
  rcases List.eq_nil_or_concat x.coefficient.val with empty | ⟨xs,w,contents⟩
  · simp [empty]
  rw [List.concat_eq_append] at contents
  have nonzero : 0 < w.val := Nat.pos_of_ne_zero (top w (by simp [contents]))
  have large : 2 ^ (64 * xs.length) ≤ wordsValue x.coefficient.val := by
    rw [contents, words_snoc]
    unfold radix
    rw [← pow_mul]
    exact (Nat.le_mul_of_pos_right _ nonzero).trans (Nat.le_add_left ..)
  have lenEq : x.coefficient.val.length = xs.length + 1 := by simp [contents]
  by_contra tooLong
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 64 (by omega : k ≤ xs.length))).trans large)) bound

private theorem exponent_gap (x : ExactRef) (q : I64)
    (lower : q.val ≤ x.exponent.val) (upper : (x.exponent.val - q.val).toNat ≤ 38) :
    ∃ z : I128, (core.convert.num.FromI128I64.from x.exponent -
      core.convert.num.FromI128I64.from q : Result I128) = .ok z ∧
      (IScalar.hcast .U32 z).val = (x.exponent.val - q.val).toNat := by
  have eq := core.convert.num.FromI128I64.from_val_eq
  obtain ⟨z, run, value⟩ := checked (I128.sub_spec
    (x := core.convert.num.FromI128I64.from x.exponent)
    (y := core.convert.num.FromI128I64.from q)
    (by rw [eq,eq]; scalar_tac) (by rw [eq,eq]; scalar_tac))
  refine ⟨z,run,?_⟩
  rw [eq,eq] at value
  have nonnegative : 0 ≤ z.val := value ▸ sub_nonneg.mpr lower
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt nonnegative (by
    change z.val < 2 ^ 32
    omega),value]

private theorem nonzero_magnitude (x : ExactRef) (nz : x.coefficient.val ≠ [])
    (top : ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) :
    0 < wordsValue x.coefficient.val := by
  rcases List.eq_nil_or_concat x.coefficient.val with empty | ⟨xs,w,contents⟩
  · exact (nz empty).elim
  rw [List.concat_eq_append] at contents
  have nonzero : 0 < w.val := Nat.pos_of_ne_zero (top w (by simp [contents]))
  rw [contents, words_snoc]
  exact Nat.add_pos_right _ (Nat.mul_pos (by unfold radix; positivity) nonzero)

private theorem word_gap {n g : Nat} (pos : n > 0) (bound : n * 10 ^ g < 2 ^ 63) :
    g ≤ 18 := by
  by_contra h
  have large := Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) (show 19 ≤ g by omega)
  have mat := Nat.le_mul_of_pos_left (10 ^ g) pos
  exact (not_lt_of_ge (show 2 ^ 63 ≤ 10 ^ 19 by decide)) ((large.trans mat).trans_lt bound)

private theorem double_gap {n g : Nat} (pos : n > 0) (bound : n * 10 ^ g < 2 ^ 127) :
    g ≤ 38 := by
  by_contra h
  have large := Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) (show 39 ≤ g by omega)
  have mat := Nat.le_mul_of_pos_left (10 ^ g) pos
  exact (not_lt_of_ge (show 2 ^ 127 ≤ 10 ^ 39 by decide)) ((large.trans mat).trans_lt bound)

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std Result
open DivisionProof (checked)
open IteratorOrder (radix wordsValue)
open feelite.feelite_decnum.fixed_exact.normalized
open private readNarrow from DivisionNumberMagnitude
open private power10_u128_correct from IntegerProjectionDiscard

private theorem apply_sign {u : UScalarTy} {i : IScalarTy}
    (x : UScalar u) (pos : (x.val : Int) < 2 ^ (i.numBits - 1))
    (negative : Bool) :
    ∃ signed : IScalar i,
      (if negative then -. (UScalar.hcast i x) else .ok (UScalar.hcast i x)) = .ok signed ∧
      signed.val = if negative then -(x.val : Int) else x.val := by
  let converted := UScalar.hcast i x
  have v : converted.val = (x.val : Int) := by
    rw [show converted = UScalar.hcast i x from rfl, UScalar.hcast_val_eq]
    have positive : 0 < i.numBits := Nat.pos_of_ne_zero i.numBits_nonzero
    have e : (2 : ℤ)^i.numBits = 2 ^ (i.numBits - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel positive, pow_succ]
    apply Int.bmod_eq_of_le_mul_two
    · push_cast
      rw [e]
      have h : (0 : ℤ) ≤ 2 ^ (i.numBits - 1) := by positivity
      omega
    · push_cast
      rw [e]
      omega
  cases negative
  · exact ⟨converted,rfl,v⟩
  · obtain ⟨r,run,rv⟩ := checked (IScalar.neg_step converted (by
      intro bad
      rw [v] at bad
      have hmin : IScalar.min i < 0 := by
        rw [IScalar.min]
        exact neg_lt_zero.mpr (by positivity)
      omega))
    exact ⟨r,run,by simp only [v] at rv; exact rv⟩

private theorem scalar_scaled {u : UScalarTy} {i : IScalarTy}
    (x : ExactRef) (q : I64) (w : UScalar u)
    (value : w.val = wordsValue x.coefficient.val)
    (lower : q.val ≤ x.exponent.val)
    (power : U32 → Result (UScalar u))
    (powers : ∀ p, p.val = (x.exponent.val - q.val).toNat →
      ∃ factor, power p = .ok factor ∧ factor.val = 10 ^ p.val)
    (gapBound : (x.exponent.val - q.val).toNat ≤ 38)
    (unsignedFit : w.val * 10 ^ (x.exponent.val - q.val).toNat ≤ UScalar.max u)
    (signedFit : (w.val * 10 ^ (x.exponent.val - q.val).toNat : Nat) < 2 ^ (i.numBits - 1)) :
    ∃ k : IScalar i,
      Std.bind (core.convert.num.FromI128I64.from x.exponent - core.convert.num.FromI128I64.from q)
        (fun z =>
          let p := IScalar.hcast .U32 z
          Std.bind (if p = 0#u32 then .ok w else Std.bind (power p) (fun factor => w * factor))
            (fun m => if x.negative then -. (UScalar.hcast i m) else .ok (UScalar.hcast i m))) = .ok k ∧
      (k.val : ℚ) * 10 ^ q.val = referenceValue x := by
  let g := (x.exponent.val - q.val).toNat
  obtain ⟨z,sub,gapVal⟩ := exponent_gap x q lower gapBound
  let places := IScalar.hcast .U32 z
  have placeVal : places.val = g := gapVal
  have scale : ∃ m : UScalar u, (if places = 0#u32 then .ok w else
      Std.bind (power places) (fun p => w * p)) = .ok m ∧ m.val = w.val * 10 ^ g := by
    by_cases zero : places = 0#u32
    · have gZero : g = 0 := by rw [← placeVal,zero]; rfl
      exact ⟨w, by simp [zero], by simp [gZero]⟩
    · obtain ⟨p, run, pv⟩ := powers places placeVal
      have room : w.val * p.val ≤ UScalar.max u := by
        rwa [pv,placeVal]
      obtain ⟨m, mul, mv⟩ := checked (UScalar.mul_spec (x := w) (y := p) room)
      exact ⟨m, by simp only [ite_eq_right zero, run, Std.bind_ok, mul], by rwa [pv,placeVal] at mv⟩
  obtain ⟨m,run,mv⟩ := scale
  have bounded : (m.val : Int) < 2 ^ (i.numBits - 1) := by
    rw [mv]
    exact_mod_cast signedFit
  obtain ⟨k,kRun,kVal⟩ := apply_sign (i := i) m bounded x.negative
  refine ⟨k,?_,?_⟩
  · simp only [sub, Std.bind_ok, show IScalar.hcast .U32 z = places from rfl, run, kRun]
  · have powersAt : (10 : ℚ)^x.exponent.val = (10 : ℚ)^g * 10 ^ q.val := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr lower),
        ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), sub_add_cancel]
    cases sign : x.negative <;>
      simp [kVal,mv,value,referenceValue,powersAt,sign,mul_assoc]

theorem scaled_word
    (x : ExactRef) (q : I64) (nz : x.coefficient.val ≠ [])
    (top : ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0)
    (lower : q.val ≤ x.exponent.val)
    (fits : wordsValue x.coefficient.val * 10 ^ (x.exponent.val - q.val).toNat < 2 ^ 63) :
    ∃ k, RootCall.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled x q = .ok k ∧
      (k.val : ℚ) * 10 ^ q.val = referenceValue x := by
  have gap := word_gap (nonzero_magnitude x nz top) fits
  have small := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 10)
    (n := (x.exponent.val - q.val).toNat))).trans_lt fits
  have maxOne := word_count x 1 top (small.trans (by decide : (2 : Nat)^63 < 2 ^ (64 * 1)))
  have size : x.coefficient.val.length = 1 := by
    have h := List.length_pos_iff.mpr nz
    omega
  obtain ⟨w,contents⟩ := List.length_eq_one_iff.mp size
  have read : _root_.feelite_decnum.payload.read_u64 x.coefficient = .ok w := by
    simp [feelite_decnum.payload.read_u64, Slice.index_usize, Slice.getElem?_Usize_eq, contents]
  have wVal : w.val = wordsValue x.coefficient.val := by simp [wordsValue,contents]
  have notEmpty : core.slice.Slice.is_empty x.coefficient = .ok false := by
    simp [core.slice.Slice.is_empty,nz]
  obtain ⟨k,run,value⟩ := scalar_scaled (i := .I64) x q w wVal lower
    _root_.feelite_decnum.decimal_limb.small_power10
    (fun p eq => Feelite.IntegerProjectionProofs.small_power10_correct p (by omega)) (by omega)
    (by rw [wVal]; exact fits.le.trans (by scalar_tac)) (by rwa [wVal])
  refine ⟨k,?_,value⟩
  unfold RootCall.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled
  simp only [_root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.parts,
    Std.bind_ok, Std.uncurry_apply_pair, Std.lift, notEmpty, Bool.false_eq_true, ite_false, read]
  exact run

theorem scaled_double
    (x : ExactRef) (q : I64) (nz : x.coefficient.val ≠ [])
    (top : ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0)
    (lower : q.val ≤ x.exponent.val)
    (fits : wordsValue x.coefficient.val * 10 ^ (x.exponent.val - q.val).toNat < 2 ^ 127) :
    ∃ k, RootCall.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled x q = .ok k ∧
      (k.val : ℚ) * 10 ^ q.val = referenceValue x := by
  have gap := double_gap (nonzero_magnitude x nz top) fits
  have small := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 10)
    (n := (x.exponent.val - q.val).toNat))).trans_lt fits
  have maxTwo := word_count x 2 top (small.trans (by decide : (2 : Nat)^127 < 2 ^ (64 * 2)))
  obtain ⟨w,read,wVal⟩ := readNarrow x.coefficient (List.length_pos_iff.mpr nz) maxTwo
  have notEmpty : core.slice.Slice.is_empty x.coefficient = .ok false := by
    simp [core.slice.Slice.is_empty,nz]
  obtain ⟨k,run,value⟩ := scalar_scaled (i := .I128) x q w wVal lower
    _root_.feelite_decnum.decimal_limb.power10_u128
    (fun p eq => power10_u128_correct p (by omega)) gap
    (by rw [wVal]; exact fits.le.trans (by scalar_tac)) (by rwa [wVal])
  refine ⟨k,?_,value⟩
  unfold RootCall.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled
  simp only [_root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.parts,
    Std.bind_ok, Std.uncurry_apply_pair, Std.lift, notEmpty, Bool.false_eq_true, ite_false, read]
  exact run

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std Result
open RootCall.feelite_decnum.fixed_exact.median
open RootCall.feelite_decnum.fixed_exact.sum
open _root_.feelite_decnum.fixed_exact.normalized
open IteratorOrder (wordsValue)
open private collect_keys from MedianSelection
open private WidthAdmits from MedianAlignment
open private AlignmentBounds from MedianAlignment

private theorem builds_scalar {K : Type} (key : MedianKey K)
    (keyValue : I64 → K → ℚ) (width : Width)
    (key_correct : ∀ x q, WidthAdmits width x q →
      (∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) →
      ∃ k, key.from_operand x q = .ok k ∧ keyValue q k = referenceValue x) :
    BuildsKeysFor key keyValue width := by
  intro it refs count alignment next size inspection choose valid
  obtain ⟨a,run,shape⟩ := inspect_alignment operandIter it refs next valid
  rw [inspection, ok.injEq] at run
  subst a
  obtain ⟨w,wr,widthFits⟩ := choose_width alignment refs shape
  rw [choose, ok.injEq] at wr
  subst w
  let entries := alloc.vec.Vec.with_capacity (K × Usize) count
  have empty : entries.val = [] := by simp [entries, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨out, run, post, _⟩ := collect_keys key (keyValue alignment.minimum) alignment.minimum
    it refs entries next (by simpa [empty, ← size] using (by scalar_tac : count.val ≤ Usize.max))
    (fun x mem => key_correct x _ (widthFits x mem) (valid x mem).2)
  exact ⟨out,run,by simpa [empty] using post⟩

theorem builds_word_keys :
    BuildsKeysFor (MedianKey.Blanket RootCall.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient)
      (fun e k => (k.val : ℚ) * 10 ^ e.val) .Word := by
  apply builds_scalar
  intro x q admits top
  by_cases empty : x.coefficient.val = []
  · refine ⟨0#i64,?_ , by simp [referenceValue, empty, wordsValue]⟩
    change RootCall.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled x q = _
    simp [RootCall.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled,
      ExactDecimalRef.parts, core.slice.Slice.is_empty, empty, Std.bind_ok, Std.uncurry_apply_pair]
  · obtain ⟨lower,bound⟩ := admits.resolve_left empty
    exact scaled_word x q empty top lower bound

theorem builds_double_keys :
    BuildsKeysFor (MedianKey.Blanket RootCall.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient)
      (fun e k => (k.val : ℚ) * 10 ^ e.val) .DoubleWord := by
  apply builds_scalar
  intro x q admits top
  by_cases empty : x.coefficient.val = []
  · refine ⟨0#i128,?_ , by simp [referenceValue, empty, wordsValue]⟩
    change RootCall.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled x q = _
    simp [RootCall.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled,
      ExactDecimalRef.parts, core.slice.Slice.is_empty, empty, Std.bind_ok, Std.uncurry_apply_pair]
  · obtain ⟨lower,bound⟩ := admits.resolve_left empty
    exact scaled_double x q empty top lower bound

theorem builds_keys : BuildsKeys := ⟨builds_word_keys,builds_double_keys,builds_decimal_keys⟩

end Feelite.MedianPair
