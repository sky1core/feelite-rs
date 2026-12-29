import ExactDecimalArithmeticNonzeroSum
import ScalarRewrites

namespace Feelite.ExactDecimalArithmeticProof

open Aeneas Aeneas.Std Result
open ExactDecimalArithmeticSpec ExactDecimalArithmeticPremises
open feelite_decnum fixed_exact.normalized

private noncomputable abbrev word := U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace
private noncomputable abbrev doubleWord := U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace
private noncomputable abbrev eightWords := ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace

private def refValue (a : ExactDecimalRef) : ℚ :=
  decimalValue (signed (wordsValue a.coefficient.val) a.negative) a.exponent.val

private theorem magnitude_zero (s : Slice U64) (ha : ActivePrefix s) :
    wordsValue s.val = 0 ↔ s.val.length = 0 := by
  rcases List.eq_nil_or_concat s.val with h | ⟨xs, w, h⟩
  · simp [h]
  · have nonzero := ha.2 w (by rw [h]; simp [List.concat_eq_append])
    rw [words_zero, h, List.concat_eq_append]
    simp only [List.length_append, List.length_singleton, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, iff_false]
    intro all
    exact nonzero ((UScalar.eq_equiv _ _).1 (all w (by simp)))

private theorem ref_zero (a : ExactDecimalRef) (h : a.coefficient.val.length = 0) :
    refValue a = 0 := by
  simp [refValue, List.length_eq_zero_iff.mp h, signed, decimalValue]

private theorem read_word (s : Slice U64) (lo : 0 < s.val.length) (hi : s.val.length ≤ 1) :
    ∃ w, word.from_words s = .ok w ∧ w.val = wordsValue s.val := by
  obtain ⟨x, run, readVal⟩ := checked (Slice.index_usize_spec s 0#usize lo)
  refine ⟨x, run, ?_⟩
  have val : s.val[0]? = some x := by rw [List.getElem?_eq_getElem lo, readVal]; rfl
  clear readVal
  generalize s.val = xs at lo hi val ⊢
  obtain _ | ⟨w, _ | ⟨z, zs⟩⟩ := xs
  · simp at lo
  · cases Option.some.inj val
    simp
  · simp at hi

private theorem pack_double (lo hi : U64) :
    ∃ w, decimal_limb.coefficient_u128 lo hi = .ok w ∧ w.val = lo.val + radix * hi.val := by
  let low := core.convert.num.FromU128U64.from lo
  let high := core.convert.num.FromU128U64.from hi
  have lv : low.val = lo.val := U64.cast_U128_val_eq _
  have hv : high.val = hi.val := U64.cast_U128_val_eq _
  have lh : lo.val < radix := U64.lt_succ_max _
  have hh : hi.val < radix := U64.lt_succ_max _
  obtain ⟨v, run, value, _⟩ := checked
    (U128.ShiftLeft_IScalar_spec high 64#i32 (by decide) (by decide))
  change v.val = (high.val <<< 64) % U128.size at value
  have fits : hi.val <<< 64 < U128.size := by
    rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
    change hi.val < 2^64 at hh
    omega
  rw [hv, Nat.mod_eq_of_lt fits] at value
  refine ⟨v ||| low, ?_, ?_⟩
  · unfold decimal_limb.coefficient_u128
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (high <<< 64#i32) _ = _
    rw [run, Std.bind_ok]
  · rw [UScalar.val_or, value, lv, ← Nat.shiftLeft_add_eq_or_of_lt lh, Nat.shiftLeft_eq]
    change hi.val * radix + lo.val = lo.val + radix * hi.val
    ring

private theorem read_double (s : Slice U64) (lo : 0 < s.val.length) (hi : s.val.length ≤ 2) :
    ∃ w, doubleWord.from_words s = .ok w ∧ w.val = wordsValue s.val := by
  obtain ⟨x, run, readVal⟩ := checked (Slice.index_usize_spec s 0#usize lo)
  change ∃ w, payload.read_u128 s = .ok w ∧ _
  unfold payload.read_u128
  by_cases one : s.val.length = 1
  · have h : Slice.len s = 1#usize := (UScalar.eq_equiv _ _).2 (by rw [Slice.len_val]; exact one)
    rw [ite_eq_left h, run, Std.bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [core.convert.num.FromU128U64.from_val_eq]
    have val : s.val[0]? = some x := by rw [List.getElem?_eq_getElem lo, readVal]; rfl
    clear readVal
    generalize s.val = xs at one val ⊢
    obtain _ | ⟨w, _ | ⟨z, zs⟩⟩ := xs <;> simp_all
  · obtain ⟨y, run', readVal'⟩ := checked (Slice.index_usize_spec s 1#usize (by change 1 < s.val.length; omega))
    have h : Slice.len s ≠ 1#usize := fun e => one (by
      have eq := congrArg UScalar.val e
      rw [Slice.len_val] at eq
      exact eq)
    rw [ite_eq_right h, run, Std.bind_ok, run', Std.bind_ok]
    obtain ⟨w, hw, wv⟩ := pack_double x y
    refine ⟨w, hw, wv.trans ?_⟩
    have val : s.val[0]? = some x := by rw [List.getElem?_eq_getElem lo, readVal]; rfl
    have val' : s.val[1]? = some y := by rw [List.getElem?_eq_getElem (by omega), readVal']; rfl
    clear readVal readVal'
    generalize s.val = xs at lo hi one val val' ⊢
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ := xs <;> simp_all

private theorem normalized (f : NormalizeFn C) (m : C → Nat) (domain : C → Prop)
    (hf : NormalizePremise f m domain) (a : C) (ha : domain a)
    (e : I128) (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64) (neg : Bool) :
    Computes (f a e neg) (decimalValue (signed (m a) neg) e.val) := by
  obtain ⟨r, run, valid⟩ := hf.1 a e neg ha lo hi
  exact ⟨r, run, valid, hf.2 a e neg r ha lo hi run⟩

private noncomputable def normalizeByLength (a : ExactDecimalRef) : Result RawResult :=
  match (Slice.len a.coefficient).val with
  | 0 => .ok (.Ok ExactDecimal.ZERO)
  | 1 => normalize_operand word a
  | 2 => normalize_operand doubleWord a
  | _ => normalize_operand eightWords a

private theorem normalizeByLength_correct (c : Contracts) (a : ExactDecimalRef)
    (ha : a.coefficient.val.length ≤ 4) :
    Computes (normalizeByLength a) (refValue a) := by
  let e := core.convert.num.FromI128I64.from a.exponent
  have lo : -(2 ^ 64 : Int) ≤ e.val := by rw [widened]; scalar_tac
  have hi : e.val ≤ 2 ^ 64 := by rw [widened]; scalar_tac
  unfold normalizeByLength
  rw [Slice.len_val]
  change Computes (match a.coefficient.val.length with
    | 0 => .ok (.Ok ExactDecimal.ZERO)
    | 1 => normalize_operand word a
    | 2 => normalize_operand doubleWord a
    | _ => normalize_operand eightWords a) _
  interval_cases len : a.coefficient.val.length
  · rw [ref_zero a len]
    exact zero_correct
  · obtain ⟨w, run, hw⟩ := read_word a.coefficient (by omega) (by omega)
    change Computes (normalize_operand word a) _
    unfold normalize_operand
    rw [run, Std.bind_ok, Std.lift, Std.bind_ok]
    simpa only [hw, e, widened, refValue] using
      normalized _ _ _ c.normalizeWordHolds w trivial e lo hi a.negative
  · obtain ⟨w, run, hw⟩ := read_double a.coefficient (by omega) (by omega)
    change Computes (normalize_operand doubleWord a) _
    unfold normalize_operand
    rw [run, Std.bind_ok, Std.lift, Std.bind_ok]
    simpa only [hw, e, widened, refValue] using
      normalized _ _ _ c.normalizeDoubleWordHolds w trivial e lo hi a.negative
  all_goals
    obtain ⟨w, run, hw⟩ := scratch_correct a.coefficient (by omega)
    have value : wordsValue w.val = wordsValue a.coefficient.val := by
      rw [hw, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]
    change Computes (normalize_operand eightWords a) _
    unfold normalize_operand
    change Computes (Std.bind (eightWords.from_words a.coefficient) _) _
    rw [show eightWords.from_words a.coefficient = .ok w from run, Std.bind_ok, Std.lift, Std.bind_ok]
    obtain ⟨r, hr, valid, width⟩ := normalize_correct c w e a.negative lo hi
    exact ⟨r, hr, by simpa only [refValue, value, e, widened] using valid, width⟩

private theorem ref_bit_len (a : ExactDecimalRef) (ha : ActivePrefix a.coefficient)
    (nonempty : 0 < a.coefficient.val.length) :
    ∃ k, a.bit_len = .ok k ∧
      64 * (a.coefficient.val.length - 1) < k.val ∧ k.val ≤ 256 ∧
      wordsValue a.coefficient.val < 2 ^ k.val := by
  rcases List.eq_nil_or_concat a.coefficient.val with nil | ⟨pre, w, shape⟩
  · simp [nil] at nonempty
  have nz : w.val ≠ 0 := ha.2 w (by rw [shape]; simp [List.concat_eq_append])
  have len := ha.1
  rw [shape, List.concat_eq_append, List.length_append, List.length_singleton] at len
  let s := a.coefficient
  obtain ⟨last, lastRun, lastVal, _⟩ := checked
    (Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by rw [Slice.len_val]; exact nonempty))
  have lastEq : last.val = pre.length := by
    rw [Slice.len_val] at lastVal
    change last.val = a.coefficient.val.length - 1 at lastVal
    simpa [shape, List.concat_eq_append] using lastVal
  have readBound : last.val < s.val.length := by
    change last.val < a.coefficient.val.length
    simp [lastEq, shape, List.concat_eq_append]
  obtain ⟨z, readRun, readVal⟩ := checked (Slice.index_usize_spec s last readBound)
  have zw : z = w := by
    have opt : a.coefficient.val[last.val]? = some z := by
      rw [List.getElem?_eq_getElem readBound, readVal]
    rw [shape, List.concat_eq_append, lastEq] at opt
    simpa [List.getElem?_append_right] using opt.symm
  have readWord := readRun.trans (congrArg Result.ok zw)
  let j := UScalar.cast .U32 last
  have jVal : j.val = pre.length := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [lastEq]; change pre.length < 2 ^ 32; omega), lastEq]
  obtain ⟨off, hOff, offVal⟩ := checked
    (U32.mul_spec (x := j) (y := 64#u32) (by rw [jVal]; scalar_tac))
  obtain ⟨endBit, hEnd, endVal⟩ := checked
    (U32.add_spec (x := off) (y := 64#u32) (by rw [offVal, jVal]; scalar_tac))
  have wz : (core.num.U64.leading_zeros w).val ≤ 64 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros w.bv)).toNat ≤ 64
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    split <;> omega
  have logBound := (Nat.log2_lt nz).mpr (show w.val < 2 ^ 64 from U64.lt_succ_max w)
  have zeros : (core.num.U64.leading_zeros w).val = 64 - (w.val.log2 + 1) := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros w.bv)).toNat = _
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    rw [ite_eq_right (fun h => nz (show w.bv.toNat = 0 by rw [h]; rfl)), ← Nat.log2_eq_log_two]
    change (64 - w.val.log2 - 1) % 2 ^ 32 = _
    omega
  obtain ⟨bits, hBits, bitsVal, _⟩ := checked
    (U32.sub_spec (x := endBit) (y := core.num.U64.leading_zeros w) (by rw [endVal, offVal, jVal]; change _ ≤ pre.length * 64 + 64; omega))
  have eq : bits.val = 64 * pre.length + (w.val.log2 + 1) := by
    rw [zeros] at bitsVal
    rw [bitsVal, endVal, offVal, jVal]
    change pre.length * 64 + 64 - (64 - (w.val.log2 + 1)) = _
    omega
  refine ⟨bits, ?_, ?_, ?_, ?_⟩
  · unfold ExactDecimalRef.bit_len
    dsimp only
    rw [show (Slice.len a.coefficient - 1#usize : Result Usize) = .ok last from lastRun, Std.bind_ok, Std.lift, Std.bind_ok, hOff, Std.bind_ok, hEnd,
      Std.bind_ok, show Slice.index_usize a.coefficient last = .ok w from readWord, Std.bind_ok, Std.lift, Std.bind_ok]
    exact hBits
  · simp [shape, List.concat_eq_append, eq]
  · rw [eq]
    omega
  · rw [shape, List.concat_eq_append, words_append, eq, pow_add, pow_mul]
    have small := wordsValue_lt pre
    have top := (Nat.log2_lt nz).mp (Nat.lt_succ_self w.val.log2)
    have h := Nat.mul_le_mul_left (radix ^ pre.length) top
    simp only [words_cons, words_nil, Nat.mul_zero, Nat.add_zero]
    change _ < radix ^ pre.length * 2 ^ (w.val.log2 + 1)
    change _ ≤ radix ^ pre.length * 2 ^ (w.val.log2 + 1) at h
    rw [Nat.mul_succ] at h
    omega

private def selectWidth (bits : Nat) : Width :=
  if bits ≤ 64 then .Word else if bits ≤ 128 then .DoubleWord else .EightWords

private theorem for_bits_correct (bits : U32) :
    Width.for_bits bits = .ok (selectWidth bits.val) := by
  unfold Width.for_bits selectWidth
  simp only [UScalar.le_equiv, show (0#u32).val = 0 from rfl,
    show (64#u32).val = 64 from rfl, show (65#u32).val = 65 from rfl,
    show (128#u32).val = 128 from rfl, Nat.zero_le, ite_true]
  by_cases h : bits.val ≤ 64
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, ite_eq_left (by omega : 65 ≤ bits.val)]
    split <;> rfl

private theorem product_aligned (w : Workspace (UScalar ty))
    (normal : NormalizePremise w.normalize (fun x => x.val) (fun _ => True))
    (a b : ExactDecimalRef) (e : I128)
    (ea : ∃ x, w.from_words a.coefficient = .ok x ∧ x.val = wordsValue a.coefficient.val)
    (eb : ∃ y, w.from_words b.coefficient = .ok y ∧ y.val = wordsValue b.coefficient.val)
    (productBody : w.product a.coefficient b.coefficient = (do
      let x ← w.from_words a.coefficient
      let y ← w.from_words b.coefficient
      x * y))
    (bound : wordsValue a.coefficient.val * wordsValue b.coefficient.val ≤ UScalar.max ty)
    (he : e.val = a.exponent.val + b.exponent.val) :
    Computes (product w a b e) (refValue a * refValue b) := by
  obtain ⟨x, hx, xv⟩ := ea
  obtain ⟨y, hy, yv⟩ := eb
  obtain ⟨z, hz, zv⟩ := checked (UScalar.mul_spec (x := x) (y := y) (by rw [xv, yv]; exact bound))
  have lo : -(2 ^ 64 : Int) ≤ e.val := by rw [he]; scalar_tac
  have hi : e.val ≤ 2 ^ 64 := by rw [he]; scalar_tac
  simp only [product, productBody, hx, hy, hz, Std.bind_ok]
  have h := normalized _ _ _ normal z trivial e lo hi (a.negative != b.negative)
  rw [zv, xv, yv, he] at h
  convert h using 1
  have hn : (10 : ℚ) ≠ 0 := by decide
  unfold refValue
  cases a.negative <;> cases b.negative <;>
    simp [signed, decimalValue, zpow_add₀ hn] <;> ring

private theorem product_dispatch (c : Contracts) (a b : ExactDecimalRef) (e : I128)
    (ha : ActivePrefix a.coefficient) (hb : ActivePrefix b.coefficient)
    (na : 0 < a.coefficient.val.length) (nb : 0 < b.coefficient.val.length)
    (he : e.val = a.exponent.val + b.exponent.val) :
    Computes (Std.bind (product_width a b) fun w => match w with
      | .Word => product word a b e
      | .DoubleWord => product doubleWord a b e
      | .EightWords => product eightWords a b e) (refValue a * refValue b) := by
  obtain ⟨x, hx, lx, mx, vx⟩ := ref_bit_len a ha na
  obtain ⟨y, hy, ly, my, vy⟩ := ref_bit_len b hb nb
  obtain ⟨z, hz, zv⟩ := checked (U32.add_spec (x := x) (y := y) (by scalar_tac))
  have hp : wordsValue a.coefficient.val * wordsValue b.coefficient.val < 2 ^ (x.val + y.val) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt vx vy
  unfold product_width
  simp only [hx, hy, hz, Std.bind_ok, for_bits_correct, selectWidth, zv]
  by_cases small : x.val + y.val ≤ 64
  · simp only [ite_eq_left small]
    have bound := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    apply product_aligned word c.normalizeWordHolds a b e
      (read_word _ na (by omega)) (read_word _ nb (by omega)) rfl _ he
    scalar_tac
  · simp only [ite_eq_right small]
    by_cases medium : x.val + y.val ≤ 128
    · simp only [ite_eq_left medium]
      have bound := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) medium)
      apply product_aligned doubleWord c.normalizeDoubleWordHolds a b e
        (read_double _ na (by omega)) (read_double _ nb (by omega)) rfl _ he
      scalar_tac
    · simp only [ite_eq_right medium]
      exact multiply_correct c a b e ha hb he

private theorem finish_scalar (w : Workspace (UScalar ty))
    (normal : NormalizePremise w.normalize (fun x => x.val) (fun _ => True))
    (combineBody : ∀ (x y : UScalar ty) op, w.combine x y op =
      match op with | .Add => x + y | .Subtract => x - y)
    (x y : UScalar ty) (neg : Bool) (e : I128)
    (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64) (sub : Bool)
    (bound : if sub then y.val ≤ x.val else x.val + y.val ≤ UScalar.max ty) :
    Computes (Std.bind (w.combine x y (radix_carry.LimbOp.ofSub sub))
      (fun out => w.normalize out e neg))
      (decimalValue (signed (if sub then x.val - y.val else x.val + y.val) neg) e.val) := by
  cases sub
  · change x.val + y.val ≤ UScalar.max ty at bound
    obtain ⟨z, run, value⟩ := checked (UScalar.add_spec (x := x) (y := y) bound)
    rw [combineBody]
    change Computes (Std.bind (x + y : Result (UScalar ty)) _) _
    rw [run, Std.bind_ok]
    simpa only [value, Bool.false_eq_true, ite_false, ite_true] using normalized _ _ _ normal z trivial e lo hi neg
  · change y.val ≤ x.val at bound
    obtain ⟨z, run, value, _⟩ := checked (UScalar.sub_spec (x := x) (y := y) bound)
    rw [combineBody]
    change Computes (Std.bind (x - y : Result (UScalar ty)) _) _
    rw [run, Std.bind_ok]
    simpa only [value, Bool.false_eq_true, ite_false, ite_true] using normalized _ _ _ normal z trivial e lo hi neg

private theorem signed_subtract (x y : Nat) (xn yn : Bool)
    (order : y ≤ x) (signs : xn ≠ yn) :
    signed (x - y) xn = signed x xn + signed y yn := by
  rw [signed, Int.natCast_sub order]
  cases xn <;> cases yn <;> simp_all [signed] <;> omega

private theorem sum_scalar (w : Workspace (UScalar ty))
    (normal : NormalizePremise w.normalize (fun x => x.val) (fun _ => True))
    (combineBody : ∀ (x y : UScalar ty) op, w.combine x y op =
      match op with | .Add => x + y | .Subtract => x - y)
    (cmpBody : ∀ (x y : UScalar ty), w.cmp x y = .ok (compare x.val y.val))
    (a b : ExactDecimalRef) (gap : U32) (e : I128)
    (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64)
    (readA : ∃ x, w.from_words a.coefficient = .ok x ∧ x.val = wordsValue a.coefficient.val)
    (readB : ∃ y, w.from_words b.coefficient = .ok y ∧ y.val = wordsValue b.coefficient.val)
    (scale : ∀ (x : UScalar ty),
      x.val = wordsValue a.coefficient.val →
      ∃ z, (if gap = 0#u32 then .ok x else w.scale x gap) = .ok z ∧ z.val = x.val * 10 ^ gap.val)
    (addFit : a.negative = b.negative →
      wordsValue a.coefficient.val * 10 ^ gap.val + wordsValue b.coefficient.val ≤ UScalar.max ty) :
    Computes (sum w a b gap e (if a.negative = b.negative then .Add else .Subtract))
      (decimalValue (signed (wordsValue a.coefficient.val) a.negative) (e.val + gap.val) +
        decimalValue (signed (wordsValue b.coefficient.val) b.negative) e.val) := by
  obtain ⟨x, hx, xv⟩ := readA
  obtain ⟨y, hy, yv⟩ := readB
  obtain ⟨z, hz, zv⟩ := scale x xv
  rw [xv] at zv
  have add (u v : Int) : decimalValue u e.val + decimalValue v e.val = decimalValue (u + v) e.val := by
    simp only [decimalValue, Int.cast_add, add_mul]
  rw [← shift_value, ← zv, ← yv, add]
  unfold sum
  rw [hx, Std.bind_ok, hz, Std.bind_ok, hy, Std.bind_ok]
  by_cases same : a.negative = b.negative
  · simp only [ite_eq_left same, Std.bind_ok, ↓reduceIte]
    have fit : z.val + y.val ≤ UScalar.max ty := by rw [zv, yv]; exact addFit same
    have sign : signed (z.val + y.val) a.negative = signed z.val a.negative + signed y.val b.negative := by
      rw [← same]
      cases a.negative <;> simp [signed, add_comm]
    simpa only [sign, radix_carry.LimbOp.ofSub, Bool.false_eq_true, ite_false] using finish_scalar w normal combineBody z y a.negative e lo hi false fit
  · simp only [ite_eq_right same, Std.bind_ok, Bool.false_eq_true, ite_false, cmpBody]
    cases order : compare z.val y.val with
    | lt =>
      have lt := Nat.compare_eq_lt.mp order
      have sign : signed (y.val - z.val) b.negative = signed z.val a.negative + signed y.val b.negative := by
        rw [signed_subtract _ _ _ _ lt.le (Ne.symm same), add_comm]
      simpa only [Std.bind_ok, Std.uncurry_apply_pair, ite_true, radix_carry.LimbOp.ofSub, sign] using
        finish_scalar w normal combineBody y z b.negative e lo hi true lt.le
    | eq =>
      have eq := Nat.compare_eq_eq.mp order
      have sign : signed (z.val - y.val) a.negative = signed z.val a.negative + signed y.val b.negative := by
        exact signed_subtract _ _ _ _ eq.ge same
      simpa only [Std.bind_ok, Std.uncurry_apply_pair, ite_true, radix_carry.LimbOp.ofSub, sign] using
        finish_scalar w normal combineBody z y a.negative e lo hi true eq.ge
    | gt =>
      have gt := Nat.compare_eq_gt.mp order
      have sign : signed (z.val - y.val) a.negative = signed z.val a.negative + signed y.val b.negative := by
        exact signed_subtract _ _ _ _ gt.le same
      simpa only [Std.bind_ok, Std.uncurry_apply_pair, ite_true, radix_carry.LimbOp.ofSub, sign] using
        finish_scalar w normal combineBody z y a.negative e lo hi true gt.le

private theorem scalar_scale (w : Workspace (UScalar ty))
    (power : U32 → Result (UScalar ty)) (gap : U32) (coef : Nat)
    (scaleBody : ∀ x, w.scale x gap = (do let k ← power gap; x * k))
    (table : ∃ k, power gap = .ok k ∧ k.val = 10 ^ gap.val)
    (fit : coef * 10 ^ gap.val ≤ UScalar.max ty)
    (x : UScalar ty) (hx : x.val = coef) :
    ∃ z, (if gap = 0#u32 then .ok x else w.scale x gap) = .ok z ∧ z.val = x.val * 10 ^ gap.val := by
  by_cases zero : gap = 0#u32
  · subst gap
    exact ⟨x, rfl, by simp [show (0#u32).val = 0 from rfl]⟩
  · obtain ⟨k, hk, kv⟩ := table
    obtain ⟨z, hz, zv⟩ := checked (UScalar.mul_spec (x := x) (y := k) (by rw [hx, kv]; exact fit))
    refine ⟨z, ?_, by rw [zv, kv]⟩
    simp only [ite_eq_right zero, scaleBody, hk, Std.bind_ok, hz]

private def powerBits (n : Nat) : Nat :=
  if n = 0 then 0 else (10 ^ n : Nat).log2 + 1

private def sumBits (x y gap : Nat) (an bn : Bool) : Nat :=
  max (x + powerBits gap) y + if an = bn then 1 else 0

private theorem power_le_bits (gap : Nat) : 10 ^ gap ≤ 2 ^ powerBits gap := by
  by_cases h : gap = 0
  · simp [h, powerBits]
  · rw [powerBits, ite_eq_right h]
    exact ((Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))).1 (Nat.lt_succ_self _)).le

private theorem sum_capacity (a b x y gap k : Nat) (an bn : Bool)
    (ax : a < 2 ^ x) (by' : b < 2 ^ y) (sized : sumBits x y gap an bn ≤ k) :
    a * 10 ^ gap < 2 ^ k ∧ b < 2 ^ k ∧
      (an = bn → a * 10 ^ gap + b < 2 ^ k) := by
  let m := max (x + powerBits gap) y
  have ax' : a * 10 ^ gap < 2 ^ m := by
    calc
      _ ≤ a * 2 ^ powerBits gap := Nat.mul_le_mul_left _ (power_le_bits gap)
      _ < 2 ^ x * 2 ^ powerBits gap :=
        Nat.mul_lt_mul_of_pos_right ax (Nat.pow_pos (by decide))
      _ = 2 ^ (x + powerBits gap) := (pow_add _ _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have by'' : b < 2 ^ m := by
    exact by'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  have m_le : m ≤ k := by unfold sumBits at sized; omega
  have m_bound : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) m_le
  refine ⟨ax'.trans_le m_bound, by''.trans_le m_bound, ?_⟩
  intro same
  have m_succ : m + 1 ≤ k := by simpa only [sumBits, ite_eq_left same] using sized
  have big : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) m_succ
  rw [pow_succ] at big
  omega

private theorem width_for_sum (x y gap : U32)
    (hx : x.val ≤ 256) (hy : y.val ≤ 256) (hg : gap.val ≤ 77)
    (scaled : ∃ h, decimal_limb.scaled_bit_bound x (UScalar.cast .Usize gap) = .ok h ∧
      h.val = x.val + powerBits gap.val)
    (an bn : Bool) :
    sum_width x y gap (if an = bn then .Add else .Subtract) =
      .ok (selectWidth (sumBits x.val y.val gap.val an bn)) := by
  obtain ⟨h, run, hv⟩ := scaled
  have powSize : powerBits gap.val ≤ 256 := by
    unfold powerBits
    split
    · omega
    · have powBelow : 10 ^ gap.val < 2 ^ 256 :=
        (Nat.pow_le_pow_right (by decide : 0 < 10) hg).trans_lt (by decide)
      exact (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr powBelow
  let m := core.cmp.impls.OrdU32.max h y
  have mv : m.val = max (x.val + powerBits gap.val) y.val := by
    unfold m core.cmp.impls.OrdU32.max
    simp only [UScalar.lt_equiv]
    by_cases lt : y.val < h.val
    · simp only [ite_eq_left lt, ← hv, max_eq_left lt.le]
    · simp only [ite_eq_right lt, ← hv, max_eq_right (Nat.le_of_not_gt lt)]
  let inc := core.convert.num.FromU32Bool.from (decide (an = bn))
  have iv : inc.val = if an = bn then 1 else 0 := by
    by_cases same : an = bn <;> simp [inc, same, core.convert.num.FromU32Bool.from]
  obtain ⟨bits, hr, bv⟩ := checked (U32.add_spec (x := m) (y := inc) (by
    rw [mv, iv]
    have hm : max (x.val + powerBits gap.val) y.val ≤ 512 := max_le (by omega) (by omega)
    split <;> scalar_tac))
  have step (flag : Bool) (hf : flag = decide (an = bn)) :
      Std.bind (m + core.convert.num.FromU32Bool.from flag : Result U32) Width.for_bits =
        .ok (selectWidth (sumBits x.val y.val gap.val an bn)) := by
    subst flag
    change Std.bind (m + inc : Result U32) _ = _
    rw [hr, Std.bind_ok, for_bits_correct, bv, mv, iv]
    rfl
  unfold sum_width
  simp only [Std.lift, Std.bind_ok, run]
  by_cases same : an = bn
  · simp only [ite_eq_left same, Std.bind_ok]
    exact step true (by simp [same])
  · simp only [ite_eq_right same, Std.bind_ok]
    exact step false (by simp [same])

private theorem sum_dispatch (c : Contracts) (a b : ExactDecimalRef) (gap : U32) (e : I128)
    (ha : ActivePrefix a.coefficient) (hb : ActivePrefix b.coefficient)
    (na : 0 < a.coefficient.val.length) (nb : 0 < b.coefficient.val.length)
    (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64) (hg : gap.val ≤ 77)
    (scaled : ∀ x : U32, x.val ≤ 256 → ∃ h,
      decimal_limb.scaled_bit_bound x (UScalar.cast .Usize gap) = .ok h ∧
      h.val = x.val + powerBits gap.val)
    (powers : gap.val ≤ 38 → ∃ p, decimal_limb.power10_u128 gap = .ok p ∧ p.val = 10 ^ gap.val) :
    Computes (Std.bind a.bit_len fun x => Std.bind b.bit_len fun y =>
      Std.bind (sum_width x y gap (if a.negative = b.negative then .Add else .Subtract)) fun w =>
      match w with
      | .Word => sum word a b gap e (if a.negative = b.negative then .Add else .Subtract)
      | .DoubleWord => sum doubleWord a b gap e (if a.negative = b.negative then .Add else .Subtract)
      | .EightWords => sum eightWords a b gap e (if a.negative = b.negative then .Add else .Subtract))
      (decimalValue (signed (wordsValue a.coefficient.val) a.negative) (e.val + gap.val) +
        decimalValue (signed (wordsValue b.coefficient.val) b.negative) e.val) := by
  obtain ⟨x, hx, lx, mx, vx⟩ := ref_bit_len a ha na
  obtain ⟨y, hy, ly, my, vy⟩ := ref_bit_len b hb nb
  let k := sumBits x.val y.val gap.val a.negative b.negative
  have xb : x.val ≤ k := by unfold k sumBits; have := Nat.le_max_left (x.val + powerBits gap.val) y.val; omega
  have yb : y.val ≤ k := by unfold k sumBits; have := Nat.le_max_right (x.val + powerBits gap.val) y.val; omega
  have pb : powerBits gap.val < k := by
    unfold k sumBits
    have := Nat.le_max_left (x.val + powerBits gap.val) y.val
    omega
  have shiftBound (limit : Nat) (bits : Nat) (h : k ≤ bits)
      (large : 2 ^ bits ≤ 10 ^ (limit + 1)) : gap.val ≤ limit := by
    by_contra! tooLarge
    have p := power_le_bits gap.val
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 10) tooLarge
    have h₂ := Nat.pow_lt_pow_right (by decide : 1 < 2) (pb.trans_le h)
    exact (Nat.not_lt_of_ge (large.trans h₁)) (p.trans_lt h₂)
  rw [hx, Std.bind_ok, hy, Std.bind_ok, width_for_sum x y gap mx my hg (scaled x mx), Std.bind_ok]
  change Computes (match selectWidth k with
    | .Word => _
    | .DoubleWord => _
    | .EightWords => _) _
  unfold selectWidth
  by_cases narrow : k ≤ 64
  · rw [ite_eq_left narrow]
    obtain ⟨fitsA, _, fitsAdd⟩ := sum_capacity _ _ _ _ _ _ _ _ vx vy narrow
    have low := shiftBound 19 64 narrow (by decide)
    apply sum_scalar word c.normalizeWordHolds (fun _ _ _ => rfl) (fun _ _ => rfl)
      a b gap e lo hi (read_word _ na (by omega)) (read_word _ nb (by omega))
    · exact scalar_scale word decimal_limb.small_power10 gap _ (fun _ => rfl)
        (small_power10_correct gap low) (by scalar_tac)
    · intro same
      have := fitsAdd same
      scalar_tac
  · rw [ite_eq_right narrow]
    by_cases medium : k ≤ 128
    · rw [ite_eq_left medium]
      obtain ⟨fitsA, _, fitsAdd⟩ := sum_capacity _ _ _ _ _ _ _ _ vx vy medium
      have low := shiftBound 38 128 medium (by decide)
      apply sum_scalar doubleWord c.normalizeDoubleWordHolds (fun _ _ _ => rfl) (fun _ _ => rfl)
        a b gap e lo hi (read_double _ na (by omega)) (read_double _ nb (by omega))
      · exact scalar_scale doubleWord decimal_limb.power10_u128 gap _ (fun _ => rfl)
          (powers low) (by scalar_tac)
      · intro same
        have := fitsAdd same
        scalar_tac
    · rw [ite_eq_right medium]
      exact small_gap c a b gap e ha.1 hb.1 lo hi hg


private def gapBetween (a b : ExactDecimalRef) : U64 :=
  core.num.U64.wrapping_sub (IScalar.hcast .U64 a.exponent) (IScalar.hcast .U64 b.exponent)

private def magnitudeOp (a b : ExactDecimalRef) : radix_carry.LimbOp :=
  if a.negative = b.negative then .Add else .Subtract

private noncomputable def orderedSum (a b : ExactDecimalRef) : Result RawResult :=
  let gap := gapBetween a b
  if gap > decimal_limb.MAX_POWER10_SHIFT then separated_sum a b (magnitudeOp a b)
  else
    let places := UScalar.cast .U32 gap
    let exponent := core.convert.num.FromI128I64.from b.exponent
    Std.bind a.bit_len fun x => Std.bind b.bit_len fun y =>
      Std.bind (sum_width x y places (magnitudeOp a b)) fun w =>
        match w with
        | .Word => sum word a b places exponent (magnitudeOp a b)
        | .DoubleWord => sum doubleWord a b places exponent (magnitudeOp a b)
        | .EightWords => sum eightWords a b places exponent (magnitudeOp a b)

private theorem ordered_sum (c : Contracts) (a b : ExactDecimalRef)
    (ha : ActivePrefix a.coefficient) (hb : ActivePrefix b.coefficient)
    (na : 0 < a.coefficient.val.length) (nb : 0 < b.coefficient.val.length)
    (ordered : b.exponent.val ≤ a.exponent.val)
    (scaled : ∀ (x gap : U32), x.val ≤ 256 → gap.val ≤ 77 → ∃ h,
      decimal_limb.scaled_bit_bound x (UScalar.cast .Usize gap) = .ok h ∧
      h.val = x.val + powerBits gap.val)
    (powers : ∀ gap : U32, gap.val ≤ 38 → ∃ p,
      decimal_limb.power10_u128 gap = .ok p ∧ p.val = 10 ^ gap.val) :
    Computes (orderedSum a b) (refValue a + refValue b) := by
  unfold orderedSum
  dsimp only
  by_cases far : gapBetween a b > decimal_limb.MAX_POWER10_SHIFT
  · rw [ite_eq_left far]
    exact nonzero_sum_correct c a b ha.1 hb.1
      (fun z => (Nat.ne_of_gt na) ((magnitude_zero _ ha).1 z))
      (fun z => (Nat.ne_of_gt nb) ((magnitude_zero _ hb).1 z))
  · rw [ite_eq_right far]
    have small : (gapBetween a b).val ≤ 77 := by
      rw [decimal_limb.MAX_POWER10_SHIFT] at far
      exact Nat.le_of_not_gt far
    let gap := UScalar.cast .U32 (gapBetween a b)
    let exp := core.convert.num.FromI128I64.from b.exponent
    have gapVal : gap.val = (a.exponent.val - b.exponent.val).toNat := by
      unfold gap
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by change (gapBetween a b).val < 2^32; omega)]
      exact ScalarRewrites.wrapping_sub_cast_val _ _ ordered
    have expVal : exp.val = b.exponent.val := widened _
    have shift : exp.val + (gap.val : Int) = a.exponent.val := by
      rw [gapVal, expVal]
      omega
    have gsmall : gap.val ≤ 77 := by
      rw [gapVal]
      exact (ScalarRewrites.wrapping_sub_cast_val _ _ ordered).symm ▸ small
    have lo : -(2 ^ 64 : Int) ≤ exp.val := by rw [expVal]; scalar_tac
    have hi : exp.val ≤ 2 ^ 64 := by rw [expVal]; scalar_tac
    have holds := sum_dispatch c a b gap exp ha hb na nb lo hi gsmall
      (fun x hx => scaled x gap hx gsmall) (powers gap)
    rw [shift, expVal] at holds
    exact holds

private theorem ref_negate (a : ExactDecimalRef) :
    refValue {a with negative := !a.negative} = -refValue a := by
  cases h : a.negative <;> simp [refValue, h, signed, decimalValue]

private theorem ref_is_zero (a : ExactDecimalRef) :
    a.is_zero = .ok (decide (a.coefficient.val.length = 0)) := rfl

private theorem op_eq (op other : FixedExactOperation) :
    FixedExactOperation.Insts.CoreCmpPartialEqFixedExactOperation.eq op other =
      .ok (match op, other with
      | .Add, .Add | .Subtract, .Subtract | .Multiply, .Multiply => true
      | _, _ => false) := by
  cases op <;> cases other <;>
    simp [FixedExactOperation.Insts.CoreCmpPartialEqFixedExactOperation.eq,
      FixedExactOperation.read_discriminant]

private theorem multiply_entry (c : Contracts) (a b : ExactDecimalRef)
    (ha : ActivePrefix a.coefficient) (hb : ActivePrefix b.coefficient) :
    Computes (exact_arithmetic .Multiply a b) (refValue a * refValue b) := by
  by_cases za : a.coefficient.val.length = 0
  · simp only [exact_arithmetic, ref_is_zero, op_eq, za, decide_true, Std.bind_ok, ↓reduceIte,
      ref_zero a za, zero_mul]
    exact zero_correct
  by_cases zb : b.coefficient.val.length = 0
  · simp only [exact_arithmetic, ref_is_zero, op_eq, za, zb, decide_false, decide_true,
      Std.bind_ok, ↓reduceIte, ref_zero b zb, mul_zero]
    exact zero_correct
  let x := core.convert.num.FromI128I64.from a.exponent
  let y := core.convert.num.FromI128I64.from b.exponent
  have xb : x.val = a.exponent.val := widened _
  have yb : y.val = b.exponent.val := widened _
  have range : I128.min ≤ x.val + y.val ∧ x.val + y.val ≤ I128.max := by
    rw [xb, yb]
    scalar_tac
  obtain ⟨exp, run, hv⟩ := checked (I128.add_spec (x := x) (y := y) range.1 range.2)
  have eq := (show (x + y : Result I128) = .ok exp from run)
  simp only [exact_arithmetic, ref_is_zero, op_eq, za, zb, decide_false,
    Std.bind_ok, Std.lift, ↓reduceIte]
  change Computes (Std.bind (x + y : Result I128) _) _
  rw [eq, Std.bind_ok]
  exact product_dispatch c a b exp ha hb (Nat.pos_of_ne_zero za) (Nat.pos_of_ne_zero zb)
    (by rw [hv, xb, yb])

private theorem add_sub_entry (c : Contracts) (a b : ExactDecimalRef) (sub : Bool)
    (ha : ActivePrefix a.coefficient) (hb : ActivePrefix b.coefficient)
    (ordered : ∀ x y : ExactDecimalRef, ActivePrefix x.coefficient → ActivePrefix y.coefficient →
      0 < x.coefficient.val.length → 0 < y.coefficient.val.length → y.exponent.val ≤ x.exponent.val →
      Computes (orderedSum x y) (refValue x + refValue y)) :
    Computes (exact_arithmetic (if sub then .Subtract else .Add) a b)
      (refValue a + refValue {b with negative := b.negative ^^ sub}) := by
  let right : ExactDecimalRef := {b with negative := b.negative ^^ sub}
  have shape : exact_arithmetic (if sub then .Subtract else .Add) a b =
      if a.coefficient.val.length = 0 then normalizeByLength right
      else if b.coefficient.val.length = 0 then normalizeByLength a
      else if a.exponent ≥ b.exponent then orderedSum a right else orderedSum right a := by
    have mulFlag : FixedExactOperation.Insts.CoreCmpPartialEqFixedExactOperation.eq
        (if sub then .Subtract else .Add) .Multiply = .ok false := by
      cases sub <;> simp [op_eq]
    have subFlag : FixedExactOperation.Insts.CoreCmpPartialEqFixedExactOperation.eq
        (if sub then .Subtract else .Add) .Subtract = .ok sub := by
      cases sub <;> simp [op_eq]
    simp only [exact_arithmetic, ref_is_zero, mulFlag, subFlag, Std.bind_ok, Bool.false_eq_true, ite_false]
    by_cases za : a.coefficient.val.length = 0
    · simp only [za, decide_true, Std.bind_ok, ↓reduceIte, Std.uncurry_apply_pair]
      rfl
    by_cases zb : b.coefficient.val.length = 0
    · simp only [za, zb, decide_false, decide_true, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]
      rfl
    by_cases order : a.exponent ≥ b.exponent
    · simp only [za, zb, order, decide_false, ite_false, ite_true, Bool.false_eq_true,
        Std.bind_ok, Std.uncurry_apply_pair, Std.lift]
      by_cases same : a.negative = right.negative
      · simp only [orderedSum, right, magnitudeOp, gapBetween, ite_eq_left same, Std.bind_ok]
        rfl
      · simp only [orderedSum, right, magnitudeOp, gapBetween, ite_eq_right same, Std.bind_ok]
        rfl
    · simp only [za, zb, order, decide_false, ite_false, Bool.false_eq_true,
        Std.bind_ok, Std.uncurry_apply_pair, Std.lift]
      by_cases same : right.negative = a.negative
      · simp only [orderedSum, right, magnitudeOp, gapBetween, ite_eq_left same, Std.bind_ok]
        rfl
      · simp only [orderedSum, right, magnitudeOp, gapBetween, ite_eq_right same, Std.bind_ok]
        rfl
  rw [shape]
  by_cases za : a.coefficient.val.length = 0
  · rw [ite_eq_left za, ref_zero a za, zero_add]
    exact normalizeByLength_correct c right hb.1
  rw [ite_eq_right za]
  by_cases zb : b.coefficient.val.length = 0
  · rw [ite_eq_left zb, ref_zero right zb, add_zero]
    exact normalizeByLength_correct c a ha.1
  rw [ite_eq_right zb]
  by_cases h : a.exponent ≥ b.exponent
  · rw [ite_eq_left h]
    exact ordered a right ha hb (Nat.pos_of_ne_zero za) (Nat.pos_of_ne_zero zb) h
  · rw [ite_eq_right h, add_comm]
    exact ordered right a hb ha (Nat.pos_of_ne_zero zb) (Nat.pos_of_ne_zero za)
      (le_of_lt (not_le.mp (show ¬b.exponent.val ≤ a.exponent.val from h)))

private theorem operand_value (a : FixedExactDecimal) (s : Slice U64)
    (h : wordsValue s.val = coefficientValue a.coefficient) :
    refValue ⟨s, a.exponent, a.negative⟩ = exactValue a := by
  simp only [refValue, h, exactValue, signed]

section TableEvaluation

attribute [local cbv_eval] Std.bind_ok Std.uncurry_apply_pair loop.eq_1
attribute [local cbv_opaque] Result.ok Std.bind loop
private theorem usize_bound {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with eq | eq
  · simpa only [UScalarTy.Usize_numBits_eq, eq] using h
  · simp [eq] at *
    omega

private theorem usize_check (n : Nat) :
    UScalar.tryMkOpt .Usize n =
      if h : n < 2 ^ 32 then some ((UScalar.ofNatCore (ty := .Usize) n) (usize_bound h))
      else if h : n < 2^UScalarTy.Usize.numBits then some ((UScalar.ofNatCore (ty := .Usize) n) h) else none := by
  by_cases h : n < 2 ^ 32
  · have h' := usize_bound h
    simp only [UScalar.tryMkOpt, UScalar.check_bounds, decide_eq_true_eq, dite_eq_left h, dite_eq_left h']
  · simp only [UScalar.tryMkOpt, UScalar.check_bounds, decide_eq_true_eq, dite_eq_right h]

private theorem usize_ofNat_val (n : Nat) (h : n < 2^UScalarTy.Usize.numBits) :
    ((UScalar.ofNatCore (ty := .Usize) n) h).val = n := Usize.ofNatCore_val_eq h

attribute [local cbv_opaque] UScalar.tryMkOpt
attribute [local cbv_eval] usize_check usize_ofNat_val

private theorem u32_check (n : Nat) : UScalar.tryMkOpt .U32 n =
    (if h : n < 2 ^ 32 then some ((UScalar.ofNatCore (ty := .U32) n) h) else none) := by
  simp [UScalar.tryMkOpt]
private theorem u128_check (n : Nat) : UScalar.tryMkOpt .U128 n =
    (if h : n < 2 ^ 128 then some ((UScalar.ofNatCore (ty := .U128) n) h) else none) := by
  simp [UScalar.tryMkOpt]
attribute [local cbv_eval] u32_check u128_check

private theorem usize_sub (x y : Usize) : UScalar.sub x y =
    if x.val < y.val then .fail .integerOverflow
    else .ok (UScalar.ofNatCore (x.val - y.val) (Nat.lt_of_le_of_lt (Nat.sub_le ..) (show x.val < 2 ^ UScalarTy.Usize.numBits from x.bv.toFin.isLt))) := by
  unfold UScalar.sub
  split
  · rfl
  · congr 1
    apply (UScalar.eq_equiv _ _).2
    rw [UScalar.ofNatCore_val_eq]
    change (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (show x.val < 2 ^ UScalarTy.Usize.numBits from x.bv.toFin.isLt))]

attribute [local cbv_eval] usize_sub

private def powerRow (i : Nat) : Uint256 :=
  Array.make 4#usize (ExactDecimalArithmeticCanonical.Words.encodeWords 4 (10 ^ i))
    (ExactDecimalArithmeticCanonical.Words.encodeWords_length _ _)

private def powersExpected : Array Uint256 78#usize :=
  Array.make 78#usize (List.ofFn (fun i : Fin 78 => powerRow i.val)) List.length_ofFn

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
set_option maxHeartbeats 0 in
private theorem powers_exact : decimal_limb.POWERS10 = .ok powersExpected := by
  cbv
attribute [local cbv_eval] powers_exact
attribute [local cbv_opaque] decimal_limb.POWERS10

private theorem powerRow_read (i : Usize) :
    powersExpected.index_usize i =
      if i.val < 78 then .ok (powerRow i.val) else .fail .arrayOutOfBounds := by
  by_cases h : i.val < 78
  · obtain ⟨row, hr, val⟩ := checked (Array.index_usize_spec powersExpected i (by exact h))
    rw [ite_eq_left h, hr, val]
    simp only [powersExpected, Array.make_val, List.getElem_ofFn]
  · rw [ite_eq_right h, Array.index_usize, Array.getElem?_Usize_eq,
      List.getElem?_eq_none (by rw [Array.length_eq]; exact Nat.le_of_not_gt h)]

attribute [local cbv_eval] powerRow_read
attribute [local cbv_opaque] powersExpected

private def bitWidth (i : Nat) : U32 :=
  ⟨BitVec.ofNat 32 ((10 ^ i : Nat).log2 + 1)⟩

private noncomputable def bitEntry (i : Usize) : Result U32 := do
  let word ← decimal_limb.power10_bits_loop0_loop0 i 3#usize
  let w ← Std.lift (UScalar.cast .U32 word)
  let offset ← 64#u32 * w
  let lastBit ← offset + 64#u32
  let powers ← decimal_limb.POWERS10
  let row ← powers.index_usize i
  let high ← row.index_usize word
  let zeros ← Std.lift (core.num.U64.leading_zeros high)
  lastBit - zeros

private theorem usize_to_u32 (x : Usize) :
    UScalar.cast .U32 x =
      UScalar.ofNatCore (ty := .U32) (x.val % 2 ^ 32) (Nat.mod_lt _ (by decide)) := by
  apply (UScalar.eq_equiv _ _).2
  rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
  rfl

attribute [local cbv_eval] usize_to_u32
attribute [local cbv_eval ←] Nat.log2_eq_log_two

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem bitEntry_correct_at (i : Nat) (hi : i < 78) :
    bitEntry (Usize.ofNatCore i (usize_bound (by omega))) = .ok (bitWidth i) := by
  interval_cases i
  all_goals
    conv_lhs => cbv
    apply congrArg Result.ok
    apply (UScalar.eq_equiv _ _).2
    decide

private theorem bitEntry_correct (i : Usize) (hi : i.val < 78) :
    bitEntry i = .ok (bitWidth i.val) := by
  have eq : Usize.ofNatCore i.val (usize_bound (by omega)) = i :=
    (UScalar.eq_equiv _ _).2 (Usize.ofNatCore_val_eq _)
  exact eq ▸ bitEntry_correct_at i.val hi

end TableEvaluation

private theorem bits_step (a : Array U32 78#usize) (i : Usize) :
    decimal_limb.power10_bits_loop0.body a i = (do
      if i < Slice.len a.to_slice then
        let bits ← bitEntry i
        let a' ← a.update i bits
        let next ← i + 1#usize
        .ok (.cont (a', next))
      else .ok (.done a)) := by
  unfold decimal_limb.power10_bits_loop0.body bitEntry
  simp only [Std.lift, Std.bind_ok, Std.bind_assoc]

private def ExpectedBitsBelow (a : Array U32 78#usize) (n : Nat) : Prop :=
  ∀ j, j < n → a.val[j]? = some (bitWidth j)

private theorem bits_compile :
    ∃ table, decimal_limb.POWER10_BITS = .ok table ∧ ExpectedBitsBelow table 78 := by
  let post (a : Array U32 78#usize) := ExpectedBitsBelow a 78
  let inv (s : Array U32 78#usize × Usize) :=
    s.2.val ≤ 78 ∧ ExpectedBitsBelow s.1 s.2.val
  have result : decimal_limb.POWER10_BITS ⦃ post ⦄ := by
    unfold decimal_limb.POWER10_BITS decimal_limb.power10_bits decimal_limb.power10_bits_loop0
    apply loop.spec_decr_nat (fun s : Array U32 78#usize × Usize => 78 - s.2.val) inv post
    · rintro ⟨a, i⟩ ⟨hi, agree⟩
      change i.val ≤ 78 at hi
      change ExpectedBitsBelow a i.val at agree
      simp only [bits_step]
      have len : (Slice.len a.to_slice).val = 78 := by
        rw [Slice.len_val]
        simp [Array.to_slice]
      by_cases h : i.val < 78
      · have lt : i < Slice.len a.to_slice := by
          change i.val < (Slice.len a.to_slice).val
          rw [len]
          exact h
        obtain ⟨a', run, ha⟩ := checked (Array.update_spec a i (bitWidth i.val) (by simpa [Array.length] using h))
        obtain ⟨next, hnext, nv⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        change next.val = i.val + 1 at nv
        simp only [ite_eq_left lt, bitEntry_correct i h, run, hnext, Std.bind_ok, WP.spec_ok]
        change (next.val ≤ 78 ∧ ExpectedBitsBelow a' next.val) ∧ 78 - next.val < 78 - i.val
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        rw [ha, Array.set_val_eq]
        by_cases eq : j = i.val
        · subst j
          exact List.getElem?_set_self (by rw [Array.length_eq]; exact h)
        · rw [List.getElem?_set_ne (Ne.symm eq)]
          exact agree j (by omega)
      · have nlt : ¬ i < Slice.len a.to_slice := by
          change ¬ i.val < (Slice.len a.to_slice).val
          rw [len]
          exact h
        simp only [ite_eq_right nlt, WP.spec_ok]
        exact fun j hj => agree j (by omega)
    · exact ⟨by decide, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  exact checked result

theorem powerBitTable :
    ∃ table : Array U32 78#usize, decimal_limb.POWER10_BITS = .ok table ∧
      ∀ i (hi : i < 78),
        10 ^ i < 2 ^ (table.val[i]'(by rwa [table.property])).val ∧
        (table.val[i]'(by rwa [table.property])).val ≤ 256 := by
  obtain ⟨table, run, rows⟩ := bits_compile
  refine ⟨table, run, fun i hi => ?_⟩
  have row := rows i hi
  rw [List.getElem?_eq_getElem (by rwa [table.property]), Option.some.injEq] at row
  rw [row]
  have positive : 0 < (10 : Nat) ^ i := Nat.pow_pos (by decide)
  have fit : (10 : Nat) ^ i < 2 ^ 256 :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show i ≤ 77 by omega)).trans_lt (by decide)
  have bits := (Nat.log2_lt positive.ne').mpr fit
  change 10 ^ i < 2 ^ (BitVec.ofNat 32 ((10 ^ i : Nat).log2 + 1)).toNat ∧
    (BitVec.ofNat 32 ((10 ^ i : Nat).log2 + 1)).toNat ≤ 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨(Nat.log2_lt positive.ne').mp (by omega), by omega⟩

theorem power10_double (gap : U32) (h : gap.val ≤ 38) :
    ∃ p, decimal_limb.power10_u128 gap = .ok p ∧ p.val = 10 ^ gap.val := by
  let i := UScalar.cast .Usize gap
  have iv : i.val = gap.val := U32.cast_Usize_val_eq gap
  obtain ⟨row, run, rv⟩ := checked (Array.index_usize_spec powersExpected i (by
    change i.val < 78
    rw [iv]
    exact h.trans_lt (by decide)))
  obtain ⟨low, lowRun, lv⟩ := checked (Array.index_usize_spec row 0#usize (by simp [Array.length]))
  obtain ⟨high, highRun, hv⟩ := checked (Array.index_usize_spec row 1#usize (by simp [Array.length]))
  obtain ⟨word, packed, value⟩ := pack_double low high
  refine ⟨word, ?_, ?_⟩
  · unfold decimal_limb.power10_u128
    simp only [powers_exact, Std.bind_ok, Std.lift]
    rw [show powersExpected.index_usize (UScalar.cast .Usize gap) = .ok row from run, Std.bind_ok,
      lowRun, Std.bind_ok, highRun, Std.bind_ok, packed]
  · have coeff : row.val = ExactDecimalArithmeticCanonical.Words.encodeWords 4 (10 ^ gap.val) := by
      rw [rv]
      simp only [powersExpected, Array.make_val, List.getElem_ofFn, iv, powerRow]
    let n := 10 ^ gap.val
    have fits : n < radix ^ 2 :=
      (Nat.pow_le_pow_right (by decide : 0 < 10) h).trans_lt (by decide)
    have hi : n / radix < radix :=
      (Nat.div_lt_iff_lt_mul ExactDecimalArithmeticCanonical.Words.radix_pos).2 (by simpa [pow_two] using fits)
    have ol : low.val = n % radix := by
      rw [lv, List.getElem_of_eq coeff]
      exact U64.ofNatCore_val_eq _
    have oh : high.val = n / radix := by
      rw [hv, List.getElem_of_eq coeff]
      change (U64.ofNatCore ((n / radix) % radix) (Nat.mod_lt _ ExactDecimalArithmeticCanonical.Words.radix_pos)).val = _
      exact (U64.ofNatCore_val_eq _).trans (Nat.mod_eq_of_lt hi)
    rw [value, ol, oh, Nat.mod_add_div]

private theorem scaled_bit_bound_correct (x gap : U32) (hx : x.val ≤ 256) (hg : gap.val ≤ 77) :
    ∃ out, decimal_limb.scaled_bit_bound x (UScalar.cast .Usize gap) = .ok out ∧
      out.val = x.val + powerBits gap.val := by
  let i := UScalar.cast .Usize gap
  have iv : i.val = gap.val := U32.cast_Usize_val_eq gap
  unfold decimal_limb.scaled_bit_bound
  by_cases h : gap.val = 0
  · have e : i = 0#usize := (UScalar.eq_equiv _ _).2 (iv.trans h)
    rw [show UScalar.cast .Usize gap = 0#usize from e, ite_eq_left rfl]
    exact ⟨x, rfl, by simp [h, powerBits]⟩
  · have ne : i ≠ 0#usize := by
      intro eq
      exact h (iv.symm.trans ((UScalar.eq_equiv ..).1 eq))
    obtain ⟨table, run, rows⟩ := bits_compile
    rw [ite_eq_right ne, run, Std.bind_ok]
    obtain ⟨p, pr, pv⟩ := checked (Array.index_usize_spec table i
      (by simpa [Array.length, iv] using hg.trans_lt (by decide : 77 < 78)))
    have row : p = bitWidth i.val := by
      apply Option.some.inj
      rw [← rows i.val (by rw [iv]; omega), pv, List.getElem?_eq_getElem]
    have lt : 10 ^ gap.val < 2 ^ 256 :=
      (Nat.pow_le_pow_right (by decide : 0 < 10) hg).trans_lt (by decide)
    have bits : (10 ^ gap.val : Nat).log2 < 256 :=
      (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))).2 lt
    have value : p.val = powerBits gap.val := by
      rw [row, iv, powerBits, ite_eq_right h]
      change (BitVec.ofNat 32 ((10 ^ gap.val : Nat).log2 + 1)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨out, run, ov⟩ := checked (U32.add_spec (x := x) (y := p) (by
      rw [value, powerBits, ite_eq_right h]
      scalar_tac))
    exact ⟨out, by rw [show table.index_usize (UScalar.cast .Usize gap) = .ok p from pr,
      Std.bind_ok, run], ov.trans (congrArg (x.val + ·) value)⟩

theorem kernel_correct (c : Contracts) (op : FixedExactOperation) (a b : FixedExactDecimal) :
    Computes (run op a b) (requiredValue op a b) := by
  obtain ⟨sa, hra, ha, va⟩ := operand_correct c a
  obtain ⟨sb, hrb, hb, vb⟩ := operand_correct c b
  let x : ExactDecimalRef := ⟨sa, a.exponent, a.negative⟩
  let y : ExactDecimalRef := ⟨sb, b.exponent, b.negative⟩
  have xv : refValue x = exactValue a := operand_value a sa va
  have yv : refValue y = exactValue b := operand_value b sb vb
  unfold run withOperands
  simp only [hra, hrb, Std.bind_ok]
  change Computes (exact_arithmetic op x y) (requiredValue op a b)
  have ordered (x y : ExactDecimalRef) (hx : ActivePrefix x.coefficient) (hy : ActivePrefix y.coefficient)
      (nx : 0 < x.coefficient.val.length) (ny : 0 < y.coefficient.val.length)
      (le : y.exponent.val ≤ x.exponent.val) :
      Computes (orderedSum x y) (refValue x + refValue y) :=
    ordered_sum c x y hx hy nx ny le scaled_bit_bound_correct power10_double
  cases op with
  | Add =>
    have h := add_sub_entry c x y false ha hb ordered
    simp only [Bool.false_eq_true, ite_false, Bool.xor_false] at h
    simpa only [requiredValue, xv, yv] using h
  | Subtract =>
    have h := add_sub_entry c x y true ha hb ordered
    simp only [ite_true, Bool.xor_true] at h
    simpa only [requiredValue, ref_negate, xv, yv, sub_eq_add_neg] using h
  | Multiply =>
    simpa only [requiredValue, xv, yv] using multiply_entry c x y ha hb
end Feelite.ExactDecimalArithmeticProof
