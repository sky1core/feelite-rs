import RoundedPowerExtractedLoops
import RoundedPowerQuantizeProof
import RoundedPowerReciprocalProof

/-!
Under `Contracts`, the extracted `rounded_integer_power` returns the report of
`RoundedPowerStage.stage`, and so what the exact power requires of one stage.
-/

namespace Feelite.RoundedPowerExtracted

open Aeneas Aeneas.Std Result ControlFlow
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint RoundedPower)
open Feelite.RoundedPowerArithmetic Feelite.RoundedPowerSpec
open Feelite.RoundedPowerBracket
open Feelite.RoundedPowerStage
open Feelite.RoundedPowerQuantize (quantized quantized_image)
open Feelite.RoundedPowerReciprocal (reciprocated reciprocated_image)
open Feelite.RoundedPowerRounding (large_iff)

/-- A rounded endpoint has the image: that many units of `10^-s`, or an overflow. -/
def Rounded (s : ℕ) : RoundedEndpoint → Option ℤ → Prop
  | .Value c x, some u => fixedValue c x = (u : ℚ) / (10 : ℚ) ^ s
  | .Overflow, none => True
  | _, _ => False

theorem rounded_of_quantized (s : ℕ) (r : RoundedEndpoint) (e : Endpoint)
    (he : 0 < e.coefficient) (h : Image r (quantized s e.coefficient e.exponent)) :
    Rounded s r (image s e.value) := by
  obtain ⟨overflow, value⟩ := quantized_image s e.coefficient e.exponent he
  unfold Endpoint.value
  cases q : quantized s e.coefficient e.exponent with
  | none =>
    rw [q] at h
    rw [overflow q]
    cases r with
    | Value c x => exact False.elim h
    | Overflow => exact trivial
  | some m =>
    rw [q] at h
    obtain ⟨u, hu, same⟩ := value m q
    rw [hu]
    cases r with
    | Value c x =>
      change limbs c.val = m.1 ∧ x.val = m.2 at h
      change fixedValue c x = (u : ℚ) / (10 : ℚ) ^ s
      unfold fixedValue
      rw [h.1, h.2, same]
    | Overflow => exact False.elim h

theorem rounded_of_reciprocated (s : ℕ) (r : RoundedEndpoint) (e : Endpoint)
    (he : 0 < e.coefficient)
    (h : Image r ((reciprocated s e.coefficient e.exponent).map fun u => (u, -(s : ℤ)))) :
    Rounded s r (image s e.value⁻¹) := by
  obtain ⟨overflow, value⟩ := reciprocated_image s e.coefficient e.exponent he
  unfold Endpoint.value
  cases q : reciprocated s e.coefficient e.exponent with
  | none =>
    rw [q] at h
    rw [overflow q]
    cases r with
    | Value c x => exact False.elim h
    | Overflow => exact trivial
  | some u =>
    rw [q] at h
    rw [value u q]
    cases r with
    | Value c x =>
      change limbs c.val = u ∧ x.val = -(s : ℤ) at h
      change fixedValue c x = ((u : ℤ) : ℚ) / (10 : ℚ) ^ s
      unfold fixedValue endpointValue
      rw [h.1, h.2, zpow_neg, zpow_natCast, div_eq_mul_inv]
      push_cast
      rfl
    | Overflow => exact False.elim h

/-- `rounded_bracket` of two rounded endpoints reports the agreement of their images. -/
theorem bracket_reports (k : Contracts) (s : ℕ) (lower upper : RoundedEndpoint) (l u : Option ℤ)
    (hl : Rounded s lower l) (hu : Rounded s upper u) :
    ∃ rp, rounded_power.rounded_bracket lower upper = .ok rp ∧ Reports s rp (agree l u) := by
  have ten : (0 : ℚ) < (10 : ℚ) ^ s := by positivity
  cases lower with
  | Value a ea =>
    cases l with
    | none => exact False.elim hl
    | some x =>
      cases upper with
      | Value b eb =>
        cases u with
        | none => exact False.elim hu
        | some y =>
          obtain ⟨i, order, zero⟩ := k.order a ea b eb
          change fixedValue a ea = (x : ℚ) / (10 : ℚ) ^ s at hl
          change fixedValue b eb = (y : ℚ) / (10 : ℚ) ^ s at hu
          have same : i = 0#i8 ↔ x = y := by
            rw [zero, hl, hu, div_left_inj₀ ten.ne']
            exact Int.cast_inj
          by_cases e : i = 0#i8
          · obtain ⟨n, pad, value⟩ := k.padding a ea
            refine ⟨.Value n.coefficient n.exponent, ?_, ?_⟩
            · simp only [rounded_power.rounded_bracket, order, Std.bind_ok, e, ↓reduceIte,
                rounded_power.normalized_image, pad]
            · have xy := same.mp e
              subst xy
              unfold agree
              rw [ite_eq_left rfl]
              change fixedValue n.coefficient n.exponent = (x : ℚ) / (10 : ℚ) ^ s
              rw [value, hl]
          · refine ⟨.NeedsMorePrecision, ?_, ?_⟩
            · simp only [rounded_power.rounded_bracket, order, Std.bind_ok, e, ↓reduceIte]
            · unfold agree
              rw [ite_eq_right (fun c => e (same.mpr (Option.some.inj c)))]
              exact trivial
      | Overflow =>
        cases u with
        | some y => exact False.elim hu
        | none =>
          refine ⟨.NeedsMorePrecision, rfl, ?_⟩
          unfold agree
          rw [ite_eq_right (by simp)]
          exact trivial
  | Overflow =>
    cases l with
    | some x => exact False.elim hl
    | none =>
      cases upper with
      | Value b eb =>
        cases u with
        | none => exact False.elim hu
        | some y =>
          refine ⟨.NeedsMorePrecision, rfl, ?_⟩
          unfold agree
          rw [ite_eq_right (by simp)]
          exact trivial
      | Overflow =>
        cases u with
        | some y => exact False.elim hu
        | none =>
          refine ⟨.Overflow, rfl, ?_⟩
          unfold agree
          rw [ite_eq_left rfl]
          exact trivial

/-- `convert_bracket` over an image function that rounds every fitting bound reports the
agreement of the two images. -/
theorem convert_reports (k : Contracts) (s : ℕ) {T0 : Type}
    (inst : core.ops.function.FnMut T0 Bound RoundedEndpoint) (img : Endpoint → Option ℤ)
    (Good : T0 → Prop) (Fit : Bound → Endpoint → Prop)
    (call : ∀ st, Good st → ∀ b e, Fit b e →
      ∃ r st', inst.call_mut st b = .ok (r, st') ∧ Good st' ∧ Rounded s r (img e))
    (lo hi : Bound) (elo ehi : Endpoint) (dlo : Denotes lo elo) (dhi : Denotes hi ehi)
    (flo : Fit lo elo) (fhi : Fit hi ehi) (state : T0) (good : Good state) :
    ∃ rp state', rounded_power.convert_bracket inst lo hi state = .ok (rp, state') ∧
      Reports s rp (agree (img elo) (img ehi)) := by
  rw [k.convert]
  obtain ⟨lower, st1, run1, good1, r1⟩ := call state good lo elo flo
  obtain ⟨p, hp, pv⟩ := prefix_spec lo dlo.range.2
  obtain ⟨q, hq, qv⟩ := prefix_spec hi dhi.range.2
  unfold convertModel
  by_cases same : lo.exp = hi.exp ∧ p.val = q.val
  · have eq : elo = ehi := Denotes.unique dlo dhi same.1 (by rw [← pv, ← qv]; exact same.2)
    obtain ⟨rp, run, rep⟩ := bracket_reports k s lower lower _ _ r1 r1
    refine ⟨rp, st1, ?_, ?_⟩
    · simp only [run1, same.1, ↓reduceIte, hp, hq, Std.bind_ok, same.2, decide_true,
        Std.uncurry_apply_pair, run]
    · rw [← eq]
      exact rep
  · obtain ⟨upper, st2, run2, _, r2⟩ := call st1 good1 hi ehi fhi
    obtain ⟨rp, run, rep⟩ := bracket_reports k s lower upper _ _ r1 r2
    refine ⟨rp, st2, ?_, rep⟩
    by_cases hx : lo.exp = hi.exp
    · have ne : ¬ p.val = q.val := fun c => same ⟨hx, c⟩
      simp only [run1, hx, ↓reduceIte, hp, hq, Std.bind_ok, ne, decide_false,
        Std.uncurry_apply_pair, run2, run, Bool.false_eq_true]
    · simp only [run1, hx, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, run2, run,
        Bool.false_eq_true]

theorem quantize_call (k : Contracts) (w : WordPremises) (s : ℕ) (quantum : I64) (limit : Uint256) (hs : s ≤ 38)
    (hq : quantum.val = -(s : ℤ)) (hlimit : limbs limit.val = 10 ^ (38 + s))
    (st : rounded_power.rounded_integer_power.closure_1) (hst : st = (quantum, limit))
    (b : Bound) (e : Endpoint) (fit : Denotes b e ∧ |e.exponent| ≤ 2 ^ 100) :
    ∃ r st', core.ops.function.FnMut.call_mut
        rounded_power.rounded_integer_power.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3BoundRoundedEndpoint
        st b = .ok (r, st') ∧ st' = (quantum, limit) ∧ Rounded s r (image s e.value) := by
  subst hst
  obtain ⟨r, run, img⟩ := quantize_contract k w b e s quantum limit fit.1 hs hq hlimit fit.2
  refine ⟨r, (quantum, limit), ?_, rfl, rounded_of_quantized s r e fit.1.pos img⟩
  simp only [
    rounded_power.rounded_integer_power.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3BoundRoundedEndpoint.call_mut,
    Std.uncurry_apply_pair, run, Std.bind_ok]

theorem reciprocal_call (k : Contracts) (c : CoreOrder) (w : WordPremises) (s p : ℕ) (scale : I32) (limit : Uint256) (hs : s ≤ 38)
    (hscale : scale.val = (s : ℤ)) (hlimit : limbs limit.val = 10 ^ (38 + s))
    (st : rounded_power.rounded_integer_power.closure)
    (hst : ∃ rem : Slice U8, st = (scale, limit, rem) ∧ rem.val.length = p + 1)
    (b : Bound) (e : Endpoint) (fit : Holds p b e ∧ |e.exponent| ≤ 2 ^ 100) :
    ∃ r st', core.ops.function.FnMut.call_mut
        rounded_power.rounded_integer_power.closure.Insts.CoreOpsFunctionFnMutTupleShared4BoundRoundedEndpoint
        st b = .ok (r, st') ∧
      (∃ rem : Slice U8, st' = (scale, limit, rem) ∧ rem.val.length = p + 1) ∧
      Rounded s r (image s e.value⁻¹) := by
  obtain ⟨rem, rfl, hrem⟩ := hst
  have fits := fit.1.fits
  obtain ⟨r, rem1, run, len1, img⟩ := reciprocal_contract k c w b e s scale limit rem
    fit.1.denotes hs hscale hlimit (by omega) fit.2
  refine ⟨r, (scale, limit, rem1), ?_, ⟨rem1, rfl, len1.trans hrem⟩,
    rounded_of_reciprocated s r e fit.1.denotes.pos img⟩
  simp only [
    rounded_power.rounded_integer_power.closure.Insts.CoreOpsFunctionFnMutTupleShared4BoundRoundedEndpoint.call_mut,
    Std.uncurry_apply_pair, run, Std.bind_ok]
  rfl

/-- The quantum `-s` and the limit `10^(38+s)` that the function computes for the scale. -/
theorem limit_spec (k : Contracts) (scale : I32) (s : ℕ) (hs : scale.val = (s : ℤ))
    (h38 : s ≤ 38) :
    ∃ quantum i9 r s7,
      (-. (core.convert.num.FromI64I32.from scale) : Result I64) = .ok quantum ∧
      quantum.val = -(s : ℤ) ∧ (38#i32 + scale : Result I32) = .ok i9 ∧
      decimal_limb.scale_words (Array.to_slice (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]))
        1#usize (IScalar.hcast .U64 i9) = .ok (r, s7) ∧
      limbs (Array.from_slice (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) s7).val =
        10 ^ (38 + s) := by
  have wideVal := core.convert.num.FromI64I32.from_val_eq scale
  have notMin : (core.convert.num.FromI64I32.from scale) ≠ IScalar.min .I64 := by
    intro h
    rw [wideVal, hs] at h
    have negative : (IScalar.min .I64 : Int) = -9223372036854775808 := by
      rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
    omega
  obtain ⟨quantum, negRun, qv⟩ := checked (IScalar.neg_step _ notMin)
  have qv' : quantum.val = -(s : ℤ) := by rw [qv, wideVal, hs]
  have i32min : I32.min = -2 ^ 31 := by scalar_tac
  have i32max : I32.max = 2 ^ 31 - 1 := by scalar_tac
  have c38 : (38#i32).val = 38 := rfl
  obtain ⟨i9, addRun, av⟩ := checked (I32.add_spec (x := 38#i32) (y := scale)
    (by rw [c38, hs]; omega) (by rw [c38, hs]; omega))
  rw [c38, hs] at av
  have kv : (IScalar.hcast UScalarTy.U64 i9).val = 38 + s := by
    rw [IScalar.hcast_val_eq, av]
    change (((38 : ℤ) + s) % (2 ^ 64)).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  obtain ⟨r, s7, run, len, value⟩ := k.scale
    (Array.to_slice (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]))
    (IScalar.hcast UScalarTy.U64 i9) (by simp only [Array.val_to_slice, Array.make_val])
    (by rw [kv]; omega)
  refine ⟨quantum, i9, r, s7, negRun, qv', addRun, run, ?_⟩
  rw [Array.from_slice_val _ _ (by rw [len]; rfl), value, kv]

theorem split_spec (s : Slice U8) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ first rest back, core.slice.Slice.split_at_mut s n = .ok ((first, rest), back) ∧
      first.val.length = n.val ∧ rest.val.length = s.val.length - n.val := by
  obtain ⟨⟨⟨first, rest⟩, back⟩, run, l, r, -⟩ := checked
    (core.slice.Slice.split_at_mut.spec s n h)
  exact ⟨first, rest, back, run, l, r⟩

theorem copy_holds {p : ℕ} {self : Bound} {e : Endpoint} (h : Holds p self e) (digits : Slice U8)
    (hd : digits.val.length = p + 1) :
    ∃ out back, Bound.copy_into self digits = .ok (out, back) ∧ Holds p out e := by
  have fits := h.fits
  obtain ⟨out, back, run, len, exp, store, take⟩ :=
    copy_into_spec self digits h.denotes.range.2 (by omega)
  exact ⟨out, back, run, h.denotes.of_prefix len exp (by rw [len, store]; omega) take,
    store.trans hd, by rw [len]; exact fits⟩

theorem seed_weight {w limit : ℤ} {r : ℕ} (odd : r % 2 = 1) (h : w * (r : ℤ) ≤ limit) :
    w + 2 * w * ((r / 2 : ℕ) : ℤ) ≤ limit := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [hk]
  push_cast at h
  nlinarith

/-- The extracted function returns the report of the stage model for an endpoint with the
value of the base. -/
theorem stage_reports (k : Contracts) (c : CoreOrder) (w : WordPremises) (words : Array U64 4#usize) (exp : I64) (exponent : U32)
    (scale : I32) (inverse : Bool) (precision : Usize) (scratch : Slice U8)
    (h : Inputs words exponent scale precision scratch) :
    ∃ rp b, (∃ scratch1, rounded_power.rounded_integer_power words exp exponent scale inverse
        precision scratch = .ok (rp, scratch1)) ∧
      0 < b.coefficient ∧ b.value = endpointValue (limbs words.val) exp.val ∧
      exp.val ≤ b.exponent ∧ ¬ 10 ∣ b.coefficient ∧
      Reports scale.val.toNat rp (stage precision.val scale.val.toNat b exponent.val inverse) := by
  obtain ⟨hbase, hpower, ⟨s0, s38⟩, hdigits, hcol, hwork⟩ := h
  obtain ⟨s, hs⟩ : ∃ s : ℕ, scale.val = (s : ℤ) :=
    ⟨scale.val.toNat, (Int.toNat_of_nonneg s0).symm⟩
  have hsNat : scale.val.toNat = s := by omega
  rw [hsNat]
  have h38 : s ≤ 38 := by omega
  have usize := usize_lt
  have u64 : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have room : 5 * (precision.val + 1) ≤ Usize.max := by
    rw [← hwork]
    exact scratch.property
  have hp : 0 < precision.val := by omega
  have hpos : 2 * precision.val ≤ Usize.max := by omega
  have one : (1#usize).val = 1 := rfl
  obtain ⟨stride, hstride, sv⟩ := checked (Usize.add_spec (x := precision) (y := 1#usize)
    (by omega))
  rw [one] at sv
  obtain ⟨lb, rest, back0, split0, l0, r0⟩ := split_spec scratch stride (by omega)
  obtain ⟨ub, rest1, back1, split1, l1, r1⟩ := split_spec rest stride (by omega)
  obtain ⟨lo, rest2, back2, split2, l2, r2⟩ := split_spec rest1 stride (by omega)
  obtain ⟨up, rest3, back3, split3, l3, r3⟩ := split_spec rest2 stride (by omega)
  obtain ⟨⟨ring, ringBack⟩, hring, -, ringLen, -⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨precision⟩ rest3 (by
      change precision.val ≤ rest3.val.length
      omega))
  change ring.val.length = precision.val at ringLen
  obtain ⟨lb1, fromBack, b0, hfrom, den0, store0, len0, value0, coeff0, xlo, xhi, bare0⟩ :=
    k.fromWords lb words exp hbase (by omega)
  have hold0 : Holds precision.val lb1 b0 := ⟨den0, by omega, by omega⟩
  obtain ⟨ub1, copyBack0, hcopy0, hold1⟩ := copy_holds hold0 ub (by omega)
  have xe := exp.hBounds
  change -(2 ^ 63 : Int) ≤ exp.val ∧ exp.val < 2 ^ 63 at xe
  have nb := exponent.hBounds
  change exponent.val < 2 ^ 32 at nb
  have wb : weight precision.val b0 ≤ 2 ^ 65 := by
    unfold weight
    have : |b0.exponent| ≤ 2 ^ 63 + 78 := abs_le.mpr ⟨by omega, by omega⟩
    omega
  have hlimit : weight precision.val b0 * (exponent.val : ℤ) ≤ 2 ^ 100 := by
    have nb' : (exponent.val : ℤ) ≤ 2 ^ 32 := by exact_mod_cast nb.le
    calc weight precision.val b0 * (exponent.val : ℤ) ≤ 2 ^ 65 * 2 ^ 32 :=
          mul_le_mul wb nb' (by positivity) (by positivity)
      _ ≤ 2 ^ 100 := by norm_num
  obtain ⟨⟨ring1, d, i, i1, d1, i2, i3, remaining1, backA, backB⟩, hloop0, post0⟩ := checked
    (reduce_loop k hp hcol hpos _ hlimit (reduce precision.val ⟨b0, b0⟩ exponent.val)
      (fun s2 => s2) (fun s2 => s2) ring lb1 ub1 exponent ⟨b0, b0⟩ ⟨hold0, hold1, ringLen⟩ hpower
      rfl le_rfl le_rfl)
  obtain ⟨holdsR, remEq, remOdd, wl0, wu0⟩ := post0
  obtain ⟨lo1, copyBack1, hcopy1, holdL⟩ := copy_holds holdsR.lower lo (by omega)
  obtain ⟨up1, copyBack2, hcopy2, holdU⟩ := copy_holds holdsR.upper up (by omega)
  obtain ⟨remaining2, shift, r2v⟩ := halve remaining1
  obtain ⟨⟨ring2, t0, spare, d4, i4, i5, d5, i6, i7, bk2, bk3, bk4, bk5⟩, hloop1, post1⟩ := checked
    (accumulate_loop k hp hcol hpos _ hlimit (bracket precision.val b0 exponent.val)
      (fun s6 => s6) (fun s6 => s6) (fun s6 => s6) (fun s6 => s6) ring1 ⟨d, i, i1⟩ ⟨d1, i2, i3⟩
      remaining2 lo1 up1 _ _ holdsR holdL holdU (by rw [r2v, remEq]; rfl)
      (by rw [r2v]; exact seed_weight remOdd wl0) (by rw [r2v]; exact seed_weight remOdd wu0))
  dsimp only at hloop1
  obtain ⟨holdLo, holdHi, spareLen, wlo, whi⟩ := post1
  have xlo' : |(bracket precision.val b0 exponent.val).lower.exponent| ≤ 2 ^ 100 := by
    have := le_trans wlo hlimit
    unfold weight at this
    omega
  have xhi' : |(bracket precision.val b0 exponent.val).upper.exponent| ≤ 2 ^ 100 := by
    have := le_trans whi hlimit
    unfold weight at this
    omega
  unfold rounded_power.rounded_integer_power
  simp only [hstride, split0, split1, split2, split3,
    Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hring, hfrom, hcopy0,
    rounded_power.PowerExponent.get, hloop0, hcopy1, hcopy2, shift, hloop1, Std.bind_ok,
    Std.uncurry_apply_pair]
  obtain ⟨quantum, i9, r, s7, negRun, qv, addRun, scaleRun, limitValue⟩ :=
    limit_spec k scale s hs h38
  cases inverse with
  | true =>
    obtain ⟨rp, st', conv, rep⟩ := convert_reports k s
      rounded_power.rounded_integer_power.closure.Insts.CoreOpsFunctionFnMutTupleShared4BoundRoundedEndpoint
      (fun e => image s e.value⁻¹)
      (fun st => ∃ rem : Slice U8,
        st = (scale, Array.from_slice (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) s7, rem) ∧
          rem.val.length = precision.val + 1)
      (fun b e => Holds precision.val b e ∧ |e.exponent| ≤ 2 ^ 100)
      (fun st good b e fit =>
        reciprocal_call k c w s precision.val scale _ h38 hs limitValue st good b e fit)
      ⟨d5, i6, i7⟩ ⟨d4, i4, i5⟩ _ _ holdHi.denotes holdLo.denotes ⟨holdHi, xhi'⟩ ⟨holdLo, xlo'⟩
      (scale, _, spare) ⟨spare, rfl, spareLen⟩
    refine ⟨rp, b0, ?_, den0.pos, value0, xlo, bare0, ?_⟩
    · simp only [↓reduceIte, Std.lift, Std.bind_ok, negRun, Array.to_slice_mut,
        Std.uncurry_apply_pair, addRun, scaleRun, conv]
      exact ⟨_, rfl⟩
    · unfold stage
      rw [ite_eq_left rfl]
      exact rep
  | false =>
    have over := overflow_spec ⟨d4, i4, i5⟩ (by
      rw [holdLo.denotes.exponent]
      exact xlo')
    by_cases big : 38 < i5.val + i4.val
    · refine ⟨.Overflow, b0, ?_, den0.pos, value0, xlo, bare0, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, over, Std.bind_ok, big, decide_true]
        exact ⟨_, rfl⟩
      · have big' : 38 < (bracket precision.val b0 exponent.val).lower.exponent + (i4.val : ℤ) := by
          rw [← holdLo.denotes.exponent]
          exact big
        have large : (10 : ℚ) ^ 38 ≤ (bracket precision.val b0 exponent.val).lower.value :=
          (large_iff _ i4.val _ holdLo.denotes.range.1 holdLo.denotes.bounds.1
            holdLo.denotes.bounds.2).mpr big'
        unfold stage
        rw [ite_eq_right Bool.false_ne_true, ite_eq_left large]
        exact trivial
    · obtain ⟨rp, st', conv, rep⟩ := convert_reports k s
        rounded_power.rounded_integer_power.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3BoundRoundedEndpoint
        (fun e => image s e.value)
        (fun st => st =
          (quantum, Array.from_slice (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) s7))
        (fun b e => Denotes b e ∧ |e.exponent| ≤ 2 ^ 100)
        (fun st good b e fit => quantize_call k w s quantum _ h38 qv limitValue st good b e fit)
        ⟨d4, i4, i5⟩ ⟨d5, i6, i7⟩ _ _ holdLo.denotes holdHi.denotes ⟨holdLo.denotes, xlo'⟩
        ⟨holdHi.denotes, xhi'⟩ (quantum, _) rfl
      refine ⟨rp, b0, ?_, den0.pos, value0, xlo, bare0, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, over, Std.bind_ok, big, decide_false,
          Std.lift, negRun, Array.to_slice_mut, Std.uncurry_apply_pair, addRun, scaleRun, conv]
        exact ⟨_, rfl⟩
      · have small : ¬ (10 : ℚ) ^ 38 ≤ (bracket precision.val b0 exponent.val).lower.value :=
          fun c => big (by
            have := (large_iff _ i4.val _ holdLo.denotes.range.1 holdLo.denotes.bounds.1
              holdLo.denotes.bounds.2).mp c
            rw [← holdLo.denotes.exponent] at this
            exact this)
        unfold stage
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right small]
        exact rep

theorem meets_of_reports {s : ℕ} {q : ℚ} {rp : RoundedPower} {r : Report} (h : Reports s rp r)
    (hr : Required s q r) : Meets s q rp := by
  cases rp with
  | Value c x =>
    cases r with
    | value units =>
      obtain ⟨no, eq⟩ := hr
      change fixedValue c x = (units : ℚ) / (10 : ℚ) ^ s at h
      refine ⟨no, ?_⟩
      rw [h, eq]
      rfl
    | overflow => exact False.elim h
    | needsMorePrecision => exact False.elim h
  | Overflow =>
    cases r with
    | overflow => exact hr
    | value units => exact False.elim h
    | needsMorePrecision => exact False.elim h
  | NeedsMorePrecision => exact trivial

/-- A coefficient has one decomposition into a factor that 10 does not divide and a power of
10. -/
theorem bare_unique {a c d t : ℕ} (h : a * 10 ^ d = c * 10 ^ t) (ha : ¬ 10 ∣ a) (hc : ¬ 10 ∣ c) :
    a = c := by
  rcases Nat.lt_trichotomy d t with lt | eq | gt
  · exfalso
    apply ha
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have : a * 10 ^ d = c * 10 ^ (j + 1) * 10 ^ d := by rw [h]; ring
    have cut := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num : 0 < 10)) this
    exact ⟨c * 10 ^ j, by rw [cut]; ring⟩
  · rw [eq] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num : 0 < 10)) h
  · exfalso
    apply hc
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
    have : c * 10 ^ t = a * 10 ^ (j + 1) * 10 ^ t := by rw [← h]; ring
    have cut := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num : 0 < 10)) this
    exact ⟨a * 10 ^ j, by rw [cut]; ring⟩

theorem target (k : Contracts) (c : CoreOrder) (w : WordPremises) : Target := by
  intro words exp exponent scale inverse precision scratch h
  obtain ⟨rp, b, ⟨scratch1, run⟩, bpos, bvalue, bexp, bare, rep⟩ :=
    stage_reports k c w words exp exponent scale inverse precision scratch h
  have hp : 0 < precision.val := by
    have := h.digits
    omega
  refine ⟨rp, scratch1, run, ?_, ?_⟩
  · have req := stage_required precision.val scale.val.toNat b exponent.val inverse hp bpos h.power
    have same : Feelite.RoundedPowerStage.exact b exponent.val inverse =
        exactPower words exp exponent inverse := by
      unfold Feelite.RoundedPowerStage.exact exactPower
      rw [bvalue]
    rw [same] at req
    exact meets_of_reports rep req
  · intro c t split cbare wide final
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr bexp)
    have same : b.coefficient * 10 ^ d = c * 10 ^ t := by
      have value : (b.coefficient : ℚ) * (10 : ℚ) ^ b.exponent =
          (limbs words.val : ℚ) * (10 : ℚ) ^ exp.val := bvalue
      have shift : b.exponent = exp.val + (d : ℤ) := by omega
      rw [shift, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast, ← mul_assoc,
        mul_right_comm] at value
      have ten : (10 : ℚ) ^ exp.val ≠ 0 := zpow_ne_zero _ (by norm_num)
      have cut := mul_right_cancel₀ ten value
      rw [← split]
      exact_mod_cast cut
    have coefficient : b.coefficient = c := bare_unique same bare cbare
    have complete := stage_complete precision.val scale.val.toNat b exponent.val inverse bpos
      h.power (by rw [coefficient]; exact wide)
    rw [final] at rep
    cases r : stage precision.val scale.val.toNat b exponent.val inverse with
    | needsMorePrecision => exact complete r
    | value units =>
      rw [r] at rep
      exact False.elim rep
    | overflow =>
      rw [r] at rep
      exact False.elim rep

theorem stage_target (k : Contracts) (c : CoreOrder) (w : WordPremises) (widen : Widen) : StageTarget := by
  intro base power scale inverse workspace h
  obtain ⟨i, wide, iv⟩ := widen scale
  have places : (0 : ℤ) ≤ i.val ∧ i.val ≤ 38 := by
    have := h.places
    omega
  obtain ⟨rp, scratch1, run, meets, complete⟩ := target k c w base.coefficient base.exponent power i
    inverse workspace.precision workspace.storage.slice
    ⟨h.base, h.power, places, h.digits, h.columns, h.storage⟩
  have toNat : i.val.toNat = scale.val := by omega
  rw [toNat] at meets
  have whole : ∃ workspace1, rounded_power.fixed_integer_power_stage base power scale inverse
      workspace = .ok (rp, workspace1) := by
    simp only [rounded_power.fixed_integer_power_stage, positive_decimal.PositiveDecimal.get,
      DecimalScale.get, wide, rounded_power.PowerPrecision.get, Std.lift,
      alloc.vec.Vec.deref_mut, Std.bind_ok, Std.uncurry_apply_pair, run]
    exact ⟨_, rfl⟩
  obtain ⟨workspace1, whole⟩ := whole
  exact ⟨rp, workspace1, whole, meets, complete⟩

end Feelite.RoundedPowerExtracted
