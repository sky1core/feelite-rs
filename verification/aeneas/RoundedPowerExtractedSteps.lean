import RoundedPowerExtractedSpec
import RoundedPowerMultiplyProof

/-!
Steps of the extracted `rounded_integer_power`: what a denoted bound gives, `Bound::copy_into`,
`Bound::overflow`, the scalar operations of the loops, and one call of `Bound::multiply_assign`
under its contract.
-/

namespace Feelite.RoundedPowerExtracted

open Aeneas Aeneas.Std Result ControlFlow
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint RoundedPower)
open Feelite.RoundedPowerArithmetic Feelite.RoundedPowerSpec
open Feelite.RoundedPowerBracket

theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem usize_lt : Usize.max < 2 ^ 64 := by
  rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]

theorem Denotes.bounds {b : Bound} {e : Endpoint} (h : Denotes b e) :
    10 ^ (b.len.val - 1) ≤ e.coefficient ∧ e.coefficient < 10 ^ b.len.val := by
  have hb := Feelite.PowerPrefixMultiply.decimal_bounds h.positive
  have hl : (BoundIncrementSpec.active b.digits b.len.val).val.length = b.len.val := by
    simp only [BoundIncrementSpec.active, Slice.from_val, List.length_take]
    exact Nat.min_eq_left h.range.2
  rw [hl, h.coefficient] at hb
  exact hb

theorem Denotes.pos {b : Bound} {e : Endpoint} (h : Denotes b e) : 0 < e.coefficient :=
  lt_of_lt_of_le (Nat.pow_pos (by norm_num)) h.bounds.1

theorem Denotes.width_eq {b : Bound} {e : Endpoint} (h : Denotes b e) :
    width e.coefficient = b.len.val := by
  obtain ⟨lo, hi⟩ := h.bounds
  have pos := h.range.1
  unfold width
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo (by rwa [Nat.sub_add_cancel pos])]
  omega

/-- A bound with the same length, exponent and active digits denotes the same endpoint. -/
theorem Denotes.of_prefix {b b' : Bound} {e : Endpoint} (h : Denotes b e)
    (hlen : b'.len = b.len) (hexp : b'.exp = b.exp) (hfit : b'.len.val ≤ b'.digits.val.length)
    (htake : b'.digits.val.take b.len.val = b.digits.val.take b.len.val) : Denotes b' e := by
  have same : BoundIncrementSpec.active b'.digits b'.len.val =
      BoundIncrementSpec.active b.digits b.len.val := by
    apply Slice.ext
    simp only [BoundIncrementSpec.active, Slice.from_val, hlen]
    exact htake
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlen] at hfit ⊢
    exact ⟨h.range.1, hfit⟩
  · rw [same]
    exact h.positive
  · rw [same]
    exact h.coefficient
  · rw [hexp]
    exact h.exponent

/-- Two bounds with equal exponents and equal active digits denote the same endpoint. -/
theorem Denotes.unique {a b : Bound} {ea eb : Endpoint} (ha : Denotes a ea) (hb : Denotes b eb)
    (hexp : a.exp = b.exp)
    (hdigits : a.digits.val.take a.len.val = b.digits.val.take b.len.val) : ea = eb := by
  have same : BoundIncrementSpec.active a.digits a.len.val =
      BoundIncrementSpec.active b.digits b.len.val := by
    apply Slice.ext
    simp only [BoundIncrementSpec.active, Slice.from_val]
    exact hdigits
  have hc : ea.coefficient = eb.coefficient := by
    rw [← ha.coefficient, ← hb.coefficient, same]
  have hx : ea.exponent = eb.exponent := by
    rw [← ha.exponent, ← hb.exponent, hexp]
  cases ea
  cases eb
  simp only [Endpoint.mk.injEq]
  exact ⟨hc, hx⟩

theorem prefix_spec (b : Bound) (h : b.len.val ≤ b.digits.val.length) :
    ∃ s, Bound.prefix b = .ok s ∧ s.val = b.digits.val.take b.len.val := by
  obtain ⟨s, hs, hsv, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨b.len⟩ b.digits h)
  refine ⟨s, ?_, ?_⟩
  · simp only [Bound.prefix, Slice.index_SliceIndexRangeToUsizeSliceInst, hs]
  · simpa only [List.slice_zero_j] using hsv

theorem copy_into_spec (self : Bound) (digits : Slice U8)
    (hs : self.len.val ≤ self.digits.val.length) (hd : self.len.val ≤ digits.val.length) :
    ∃ out back, Bound.copy_into self digits = .ok (out, back) ∧ out.len = self.len ∧
      out.exp = self.exp ∧ out.digits.val.length = digits.val.length ∧
      out.digits.val.take self.len.val = self.digits.val.take self.len.val := by
  obtain ⟨⟨dst, back⟩, hdst, hdv, hdl, hback⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨self.len⟩ digits hd)
  obtain ⟨src, hsrc, hsv⟩ := prefix_spec self hs
  have hsl : src.val.length = self.len.val := by
    rw [hsv, List.length_take]
    exact Nat.min_eq_left hs
  change dst.val.length = self.len.val at hdl
  obtain ⟨copied, hcopy, hc⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dst src (hdl.trans hsl.symm))
  subst hc
  have hbv : (back copied).val = copied.val ++ digits.val.drop self.len.val := by
    have fits : copied.val.length ≤ digits.val.length := by omega
    rw [hback, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
      Nat.min_eq_left fits, List.take_of_length_le le_rfl, hsl]
  refine ⟨{ self with digits := back copied }, fun b => b.digits, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [Bound.copy_into, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hdst, hsrc,
      Std.bind_ok]
    show (do
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 dst copied
      ok (({ self with digits := back s2 } : Bound), fun (b : Bound) => b.digits)) = _
    rw [hcopy, Std.bind_tc_ok]
  · change (back copied).val.length = digits.val.length
    rw [hbv, List.length_append, List.length_drop]
    omega
  · change (back copied).val.take self.len.val = _
    rw [hbv, List.take_left' hsl]
    exact hsv

theorem and_one (x : U32) : (x &&& 1#u32).val = x.val % 2 := by
  change (x.bv &&& (1 : BitVec 32)).toNat = x.bv.toNat % 2
  simp

theorem even_flag (x : U32) : (x &&& 1#u32) = 0#u32 ↔ x.val % 2 = 0 := by
  have low := and_one x
  constructor
  · intro h
    rw [← low, h]
    rfl
  · intro h
    exact UScalar.eq_of_val_eq (low.trans h)

theorem halve (x : U32) : ∃ r, (x >>> 1#i32 : Result U32) = .ok r ∧ r.val = x.val / 2 := by
  obtain ⟨r, hr, hv, _⟩ := checked (U32.ShiftRight_IScalar_spec x 1#i32 (by decide) (by decide))
  refine ⟨r, hr, ?_⟩
  change r.val = x.val >>> (1 : Nat) at hv
  rw [hv, Nat.shiftRight_eq_div_pow]

/-- `Bound::overflow` compares the exponent plus the digit count with 38. -/
theorem overflow_spec (b : Bound) (h : |b.exp.val| ≤ 2 ^ 100) :
    Bound.overflow b = .ok (decide (38 < b.exp.val + b.len.val)) := by
  have hb := abs_le.mp h
  have usize : Usize.max < 2 ^ 64 := usize_lt
  have small : b.len.val ≤ Usize.max := by scalar_tac
  have hl : (UScalar.hcast IScalarTy.I128 b.len).val = b.len.val := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (b.len.val : Int) (2 ^ 128) = _
    apply Int.bmod_eq_of_le_mul_two <;> omega
  have lo : I128.min = -2 ^ 127 := by scalar_tac
  have hi : I128.max = 2 ^ 127 - 1 := by scalar_tac
  obtain ⟨sum, hsum, hv⟩ := checked (I128.add_spec (x := b.exp)
    (y := UScalar.hcast IScalarTy.I128 b.len) (by rw [hl]; omega) (by rw [hl]; omega))
  simp only [Bound.overflow, Std.lift, Std.bind_ok, hsum]
  congr 1
  rw [hl] at hv
  have : (38#i128).val = 38 := rfl
  simp only [gt_iff_lt, decide_eq_decide]
  constructor
  · intro lt
    have := (IScalar.lt_equiv _ _).mp lt
    scalar_tac
  · intro lt
    apply (IScalar.lt_equiv _ _).mpr
    scalar_tac

/-- The exponent of an endpoint product at precision `p` is at most `p + 1` above the sum of the
exponents of factors of at most `p` digits. -/
theorem multiply_exponent (p : ℕ) (up : Bool) (a b : Endpoint) (ha : 0 < a.coefficient)
    (hb : 0 < b.coefficient) (wa : width a.coefficient ≤ p) (wb : width b.coefficient ≤ p) :
    a.exponent + b.exponent ≤ (multiply p up a b).exponent ∧
      (multiply p up a b).exponent ≤ a.exponent + b.exponent + p + 1 := by
  have wide : width (a.coefficient * b.coefficient) ≤ p + p := by
    refine le_trans (width_le_of_lt (Nat.mul_pos ha hb).ne' ?_) (Nat.add_le_add wa wb)
    rw [pow_add]
    exact Nat.mul_lt_mul'' (lt_width _) (lt_width _)
  have cut : ((width (a.coefficient * b.coefficient) - p : ℕ) : ℤ) ≤ p := by omega
  have nonneg : (0 : ℤ) ≤ ((width (a.coefficient * b.coefficient) - p : ℕ) : ℤ) := by omega
  unfold multiply truncate
  split_ifs <;> dsimp only <;> omega

/-- The magnitude of the exponent plus the room that one product may add. -/
def weight (p : ℕ) (e : Endpoint) : ℤ := |e.exponent| + p + 1

theorem weight_multiply (p : ℕ) (up : Bool) (a b : Endpoint) (ha : 0 < a.coefficient)
    (hb : 0 < b.coefficient) (wa : width a.coefficient ≤ p) (wb : width b.coefficient ≤ p) :
    weight p (multiply p up a b) ≤ weight p a + weight p b := by
  obtain ⟨lo, hi⟩ := multiply_exponent p up a b ha hb wa wb
  unfold weight
  have := abs_le.mp (le_refl |a.exponent|)
  have := abs_le.mp (le_refl |b.exponent|)
  have : |(multiply p up a b).exponent| ≤ |a.exponent| + |b.exponent| + p + 1 := by
    apply abs_le.mpr
    constructor <;> omega
  omega

/-- A bound in a region of `p + 1` digits that denotes an endpoint of at most `p` digits. -/
structure Holds (p : ℕ) (b : Bound) (e : Endpoint) : Prop where
  denotes : Denotes b e
  storage : b.digits.val.length = p + 1
  fits : b.len.val ≤ p

theorem standalone_getD (self : Bound) (rhs : Option Bound) :
    (rhs.map standalone).getD (standalone self) = standalone (rhs.getD self) := by
  cases rhs <;> rfl

/-- `Bound::multiply_assign` leaves the endpoint product at the precision of the ring. -/
theorem multiply_contract (k : Contracts) (self : Bound) (rhs : Option Bound) (up : Bool)
    (ring : Slice U8) (a b : Endpoint) (h : MultiplyInputs self rhs ring a b) :
    ∃ out back rhs1 ring1, Bound.multiply_assign self rhs up ring = .ok (out, back, rhs1, ring1) ∧
      Denotes out (multiply ring.val.length up a b) ∧ out.len.val ≤ ring.val.length ∧
      out.digits.val.length = self.digits.val.length ∧ ring1.val.length = ring.val.length := by
  have e := standalone_getD self rhs
  have domain := h
  obtain ⟨left, right, precision, position, diagonal, exponent⟩ := h
  have inputs : RoundedPowerMultiplySpec.Inputs (standalone self) (rhs.map standalone) ring
      a b := by
    refine ⟨⟨left.range, left.positive, left.coefficient, left.exponent⟩, ?_, precision, ?_, ?_,
      ?_⟩
    · rw [e]
      exact ⟨right.range, right.positive, right.coefficient, right.exponent⟩
    · rw [e]
      exact position
    · rw [e]
      exact diagonal
    · rw [e]
      exact exponent
  obtain ⟨out, ring1, run, den, fit, store, ringLen⟩ :=
    RoundedPowerMultiplyProof.multiply_assign_model (standalone self) (rhs.map standalone) up
      ring a b inputs
  obtain ⟨back, rhs1, eq⟩ := k.multiply self rhs up ring a b out ring1 domain run
  exact ⟨staged out, back, rhs1, ring1, eq,
    ⟨den.range, den.positive, den.coefficient, den.exponent⟩, fit, store, ringLen⟩

/-- One call of `Bound::multiply_assign` on bounds of a stage. -/
theorem multiply_step (k : Contracts) {p : ℕ} (hp : 0 < p) (hcol : 90 * p ≤ U64.max)
    (hpos : 2 * p ≤ Usize.max) {self : Bound} {rhs : Option Bound} {a b : Endpoint}
    (ha : Holds p self a) (hb : Holds p (rhs.getD self) b)
    (hw : weight p a + weight p b ≤ 2 ^ 100) (up : Bool) (ring : Slice U8)
    (hr : ring.val.length = p) :
    ∃ out back rhs1 ring1, Bound.multiply_assign self rhs up ring = .ok (out, back, rhs1, ring1) ∧
      Holds p out (multiply p up a b) ∧ ring1.val.length = p ∧
      weight p (multiply p up a b) ≤ weight p a + weight p b := by
  have la := ha.fits
  have lb := hb.fits
  have xa := abs_le.mp (le_refl |a.exponent|)
  have xb := abs_le.mp (le_refl |b.exponent|)
  unfold weight at hw
  have inputs : MultiplyInputs self rhs ring a b := by
    refine ⟨ha.denotes, hb.denotes, ?_, ?_, ?_, ?_⟩
    · rw [hr, ha.storage]
      omega
    · omega
    · have : min self.len.val (rhs.getD self).len.val ≤ p := le_trans (Nat.min_le_left _ _) la
      omega
    · have : I128.min = -2 ^ 127 := by scalar_tac
      have : I128.max = 2 ^ 127 - 1 := by scalar_tac
      constructor <;> omega
  obtain ⟨out, back, rhs1, ring1, run, den, fit, store, ringLen⟩ :=
    multiply_contract k self rhs up ring a b inputs
  rw [hr] at den fit ringLen
  refine ⟨out, back, rhs1, ring1, run, ⟨den, store.trans ha.storage, fit⟩, ringLen, ?_⟩
  exact weight_multiply p up a b ha.denotes.pos hb.denotes.pos
    (by rw [ha.denotes.width_eq]; exact la) (by rw [hb.denotes.width_eq]; exact lb)

end Feelite.RoundedPowerExtracted

namespace Feelite.RoundedPowerComposition

open Aeneas Aeneas.Std RoundedPowerExtracted

section
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint)
open RoundedPowerBracket (Endpoint)

structure Control : Prop where
  multiply : ∀ (self : Bound) (rhs : Option Bound) (up : Bool) (ring : Slice U8) (a b : Endpoint)
    (out : feelite_decnum.rounded_power.Bound) (ring1 : Slice U8),
    MultiplyInputs self rhs ring a b →
    RoundedPowerMultiplySpec.multiplyAssign (standalone self) (rhs.map standalone) up ring =
      .ok (out, ring1) →
    ∃ back rhs1, Bound.multiply_assign self rhs up ring = .ok (staged out, back, rhs1, ring1)
  quantize : ∀ (b : Bound) (e : Endpoint) (s : ℕ) (quantum : I64) (limit : Uint256)
      (r : RoundedEndpoint),
    Denotes b e → s ≤ 38 → quantum.val = -(s : ℤ) → limbs limit.val = 10 ^ (38 + s) →
    |e.exponent| ≤ 2 ^ 100 →
    quantizeModel b quantum limit = .ok r → Bound.quantize b quantum limit = .ok r
  reciprocal : ∀ (b : Bound) (e : Endpoint) (s : ℕ) (scale : I32) (limit : Uint256)
      (remainder : Slice U8) (r : RoundedEndpoint) (remainder1 : Slice U8),
    Denotes b e → s ≤ 38 → scale.val = (s : ℤ) → limbs limit.val = 10 ^ (38 + s) →
    b.len.val + 1 ≤ remainder.val.length → |e.exponent| ≤ 2 ^ 100 →
    reciprocalModel b scale limit remainder = .ok (r, remainder1) →
    ∃ remainder2, rounded_power.reciprocal_endpoint b scale limit remainder =
        .ok (r, remainder2) ∧
      remainder2.val.length = remainder1.val.length
  convert : ∀ (T0 : Type) (inst : core.ops.function.FnMut T0 Bound RoundedEndpoint)
      (lo hi : Bound) (image : T0),
    rounded_power.convert_bracket inst lo hi image = convertModel inst lo hi image

end

end Feelite.RoundedPowerComposition
