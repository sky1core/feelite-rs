import RoundedPowerExtractedSteps

/-!
The two loops of the extracted `rounded_integer_power` compute `RoundedPowerBracket.reduce` and
`RoundedPowerBracket.accumulate` on the endpoints that their bounds denote.
-/

namespace Feelite.RoundedPowerExtracted

open Aeneas Aeneas.Std Result ControlFlow
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint RoundedPower)
open Feelite.RoundedPowerArithmetic Feelite.RoundedPowerSpec
open Feelite.RoundedPowerBracket

abbrev Back := Slice U8 → Slice U8

theorem weight_pos (p : ℕ) (e : Endpoint) : 0 < weight p e := by
  unfold weight
  have := abs_nonneg e.exponent
  omega

theorem odd_flag (x : U32) : ((x &&& 1#u32) != 0#u32) = decide (x.val % 2 = 1) := by
  have low := and_one x
  have small : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases odd : x.val % 2 = 1
  · rw [decide_eq_true odd, bne_iff_ne]
    intro same
    have zero : (x &&& 1#u32).val = 0 := by rw [same]; rfl
    omega
  · rw [decide_eq_false odd, bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (low.trans (show x.val % 2 = 0 by omega))

/-- The bounds of a pair in two regions of a stage, and the ring. -/
structure PairHolds (p : ℕ) (ring : Slice U8) (lower upper : Bound) (pair : Pair) : Prop where
  lower : Holds p lower pair.lower
  upper : Holds p upper pair.upper
  ring : ring.val.length = p

abbrev ReduceState :=
  Back × Back × Slice U8 × Slice U8 × Usize × I128 × Slice U8 × Usize × I128 × U32

abbrev ReduceResult :=
  Slice U8 × Slice U8 × Usize × I128 × Slice U8 × Usize × I128 × U32 × Back × Back

@[reducible] def ReduceInv (p : ℕ) (limit : ℤ) (target : Pair × ℕ) : ReduceState → Prop
  | (_, _, ring, s, i, i1, s1, i2, i3, remaining) =>
    ∃ pair : Pair, PairHolds p ring ⟨s, i, i1⟩ ⟨s1, i2, i3⟩ pair ∧ 0 < remaining.val ∧
      reduce p pair remaining.val = target ∧
      weight p pair.lower * (remaining.val : ℤ) ≤ limit ∧
      weight p pair.upper * (remaining.val : ℤ) ≤ limit

@[reducible] def ReducePost (p : ℕ) (limit : ℤ) (target : Pair × ℕ) : ReduceResult → Prop
  | (ring, s, i, i1, s1, i2, i3, remaining, _, _) =>
    PairHolds p ring ⟨s, i, i1⟩ ⟨s1, i2, i3⟩ target.1 ∧ remaining.val = target.2 ∧
      remaining.val % 2 = 1 ∧
      weight p target.1.lower * (remaining.val : ℤ) ≤ limit ∧
      weight p target.1.upper * (remaining.val : ℤ) ≤ limit

theorem double_fits {w limit : ℤ} {r : ℕ} (hw : 0 < w) (hr : 2 ≤ r) (hl : w * (r : ℤ) ≤ limit)
    (hlimit : limit ≤ 2 ^ 100) : w + w ≤ 2 ^ 100 := by
  have two : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_left two hw.le]

theorem double_step {w w' limit : ℤ} {r : ℕ} (h : w' ≤ w + w) (even : r % 2 = 0)
    (hl : w * (r : ℤ) ≤ limit) : w' * ((r / 2 : ℕ) : ℤ) ≤ limit := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
  have hk : 2 * k / 2 = k := by omega
  rw [hk]
  have step : w' * (k : ℤ) ≤ (w + w) * (k : ℤ) := mul_le_mul_of_nonneg_right h (by positivity)
  push_cast at hl
  nlinarith

/-- The first loop squares both bounds while the remaining exponent is even. -/
theorem reduce_loop (k : Contracts) {p : ℕ} (hp : 0 < p) (hcol : 90 * p ≤ U64.max)
    (hpos : 2 * p ≤ Usize.max) (limit : ℤ) (hlimit : limit ≤ 2 ^ 100) (target : Pair × ℕ)
    (back back1 : Back) (ring : Slice U8) (lower upper : Bound) (remaining : U32) (pair : Pair)
    (h : PairHolds p ring lower upper pair) (hr : 0 < remaining.val)
    (model : reduce p pair remaining.val = target)
    (wl : weight p pair.lower * (remaining.val : ℤ) ≤ limit)
    (wu : weight p pair.upper * (remaining.val : ℤ) ≤ limit) :
    rounded_power.rounded_integer_power_loop0 back back1 ring lower.digits lower.len lower.exp
      upper.digits upper.len upper.exp remaining ⦃ ReducePost p limit target ⦄ := by
  unfold rounded_power.rounded_integer_power_loop0
  apply loop.spec_decr_nat
    (fun st : ReduceState => match st with | (_, _, _, _, _, _, _, _, _, r) => r.val)
    (ReduceInv p limit target) (ReducePost p limit target)
  · rintro ⟨back, back1, ring, s, i, i1, s1, i2, i3, remaining⟩ ⟨pair, holds, pos, model, wl, wu⟩
    unfold rounded_power.rounded_integer_power_loop0.body
    simp only [Std.lift, Std.bind_ok]
    by_cases even : remaining.val % 2 = 0
    · rw [ite_eq_left ((even_flag remaining).mpr even)]
      have two : 2 ≤ remaining.val := by omega
      obtain ⟨lb, mb, o1, ring1, run1, hl1, rl1, w1⟩ := multiply_step k hp hcol hpos
        (self := ⟨s, i, i1⟩) (rhs := none) holds.lower holds.lower
        (double_fits (weight_pos p _) two wl hlimit) false ring holds.ring
      obtain ⟨ub, mb1, o2, ring2, run2, hl2, rl2, w2⟩ := multiply_step k hp hcol hpos
        (self := ⟨s1, i2, i3⟩) (rhs := none) holds.upper holds.upper
        (double_fits (weight_pos p _) two wu hlimit) true ring1 rl1
      obtain ⟨r1, shift, hr1⟩ := halve remaining
      simp only [Bound.multiply_assign, Bool.false_eq_true, ↓reduceIte] at run1 run2
      simp only [run1, run2, shift, Std.bind_ok, Std.uncurry_apply_pair]
      apply (WP.spec_ok _).2
      refine ⟨⟨times p pair pair, ⟨hl1, hl2, rl2⟩, by omega, ?_, ?_, ?_⟩, ?_⟩
      · rw [reduce, dite_eq_left ⟨even, pos⟩] at model
        rw [hr1]
        exact model
      · rw [hr1]
        exact double_step w1 even wl
      · rw [hr1]
        exact double_step w2 even wu
      · show r1.val < remaining.val
        omega
    · have flag : ¬ (remaining &&& 1#u32) = 0#u32 := fun f => even ((even_flag remaining).mp f)
      rw [ite_eq_right flag]
      apply (WP.spec_ok _).2
      rw [reduce, dite_eq_right (fun c => even c.1)] at model
      subst model
      exact ⟨holds, rfl, by omega, wl, wu⟩
  · exact ⟨pair, h, hr, model, wl, wu⟩

abbrev AccumulateState :=
  Back × Back × Back × Back × Slice U8 × Slice U8 × Usize × I128 × Slice U8 × Usize × I128 ×
    U32 × Slice U8 × Usize × I128 × Slice U8 × Usize × I128

abbrev AccumulateResult :=
  Slice U8 × Slice U8 × Slice U8 × Slice U8 × Usize × I128 × Slice U8 × Usize × I128 ×
    Back × Back × Back × Back

@[reducible] def AccumulateInv (p : ℕ) (limit : ℤ) (target : Pair) : AccumulateState → Prop
  | (_, _, _, _, ring, s, i, i1, s1, i2, i3, remaining, s2, i4, i5, s3, i6, i7) =>
    ∃ base acc : Pair, PairHolds p ring ⟨s, i, i1⟩ ⟨s1, i2, i3⟩ base ∧
      Holds p ⟨s2, i4, i5⟩ acc.lower ∧ Holds p ⟨s3, i6, i7⟩ acc.upper ∧
      accumulate p base acc remaining.val = target ∧
      weight p acc.lower + 2 * weight p base.lower * (remaining.val : ℤ) ≤ limit ∧
      weight p acc.upper + 2 * weight p base.upper * (remaining.val : ℤ) ≤ limit

@[reducible] def AccumulatePost (p : ℕ) (limit : ℤ) (target : Pair) : AccumulateResult → Prop
  | (_, _, spare, s2, i4, i5, s3, i6, i7, _, _, _, _) =>
    Holds p ⟨s2, i4, i5⟩ target.lower ∧ Holds p ⟨s3, i6, i7⟩ target.upper ∧
      spare.val.length = p + 1 ∧ weight p target.lower ≤ limit ∧ weight p target.upper ≤ limit

theorem square_fits {a w limit : ℤ} {r : ℕ} (ha : 0 < a) (hw : 0 < w) (hr : r ≠ 0)
    (hl : a + 2 * w * (r : ℤ) ≤ limit) (hlimit : limit ≤ 2 ^ 100) :
    w + w ≤ 2 ^ 100 ∧ a + (w + w) ≤ limit := by
  have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  constructor <;> nlinarith

theorem accumulate_odd {a a' w w' limit : ℤ} {r : ℕ} (hw : w' ≤ w + w) (ha : a' ≤ a + w')
    (odd : r % 2 = 1) (hl : a + 2 * w * (r : ℤ) ≤ limit) :
    a' + 2 * w' * ((r / 2 : ℕ) : ℤ) ≤ limit := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [hk]
  have step : w' * (2 * (k : ℤ) + 1) ≤ (w + w) * (2 * (k : ℤ) + 1) :=
    mul_le_mul_of_nonneg_right hw (by positivity)
  push_cast at hl
  nlinarith

theorem accumulate_even {a w w' limit : ℤ} {r : ℕ} (hw : w' ≤ w + w) (even : ¬ r % 2 = 1)
    (hl : a + 2 * w * (r : ℤ) ≤ limit) : a + 2 * w' * ((r / 2 : ℕ) : ℤ) ≤ limit := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
  have hk : 2 * k / 2 = k := by omega
  rw [hk]
  have step : w' * (k : ℤ) ≤ (w + w) * (k : ℤ) := mul_le_mul_of_nonneg_right hw (by positivity)
  push_cast at hl
  nlinarith

/-- The second loop squares both base bounds for each remaining bit and multiplies them into
the result bounds for a set bit. -/
theorem accumulate_loop (k : Contracts) {p : ℕ} (hp : 0 < p) (hcol : 90 * p ≤ U64.max)
    (hpos : 2 * p ≤ Usize.max) (limit : ℤ) (hlimit : limit ≤ 2 ^ 100) (target : Pair)
    (back back1 back2 back3 : Back) (ring : Slice U8) (lowerBase upperBase : Bound)
    (remaining : U32) (lower upper : Bound) (base acc : Pair)
    (hbase : PairHolds p ring lowerBase upperBase base) (hl : Holds p lower acc.lower)
    (hu : Holds p upper acc.upper) (model : accumulate p base acc remaining.val = target)
    (wl : weight p acc.lower + 2 * weight p base.lower * (remaining.val : ℤ) ≤ limit)
    (wu : weight p acc.upper + 2 * weight p base.upper * (remaining.val : ℤ) ≤ limit) :
    rounded_power.rounded_integer_power_loop1 back back1 back2 back3 ring lowerBase.digits
      lowerBase.len lowerBase.exp upperBase.digits upperBase.len upperBase.exp remaining
      lower.digits lower.len lower.exp upper.digits upper.len upper.exp
      ⦃ AccumulatePost p limit target ⦄ := by
  unfold rounded_power.rounded_integer_power_loop1
  apply loop.spec_decr_nat
    (fun st : AccumulateState =>
      match st with | (_, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _) => r.val)
    (AccumulateInv p limit target) (AccumulatePost p limit target)
  · rintro ⟨back, back1, back2, back3, ring, s, i, i1, s1, i2, i3, remaining, s2, i4, i5, s3, i6,
      i7⟩ ⟨base, acc, holds, hl, hu, model, wl, wu⟩
    unfold rounded_power.rounded_integer_power_loop1.body
    dsimp only
    by_cases zero : remaining = 0#u32
    · have flag : ¬ (remaining != 0#u32) = true := by
        rw [zero]
        decide
      rw [ite_eq_right flag]
      apply (WP.spec_ok _).2
      have rz : remaining.val = 0 := by rw [zero]; rfl
      rw [rz, accumulate, dite_eq_left rfl] at model
      subst model
      rw [rz] at wl wu
      refine ⟨hl, hu, holds.upper.storage, ?_, ?_⟩
      · simpa using wl
      · simpa using wu
    · rw [ite_eq_left (bne_iff_ne.mpr zero)]
      have nz : remaining.val ≠ 0 := fun z => zero (UScalar.eq_of_val_eq z)
      obtain ⟨fl, al⟩ := square_fits (weight_pos p acc.lower) (weight_pos p base.lower) nz wl hlimit
      obtain ⟨fu, au⟩ := square_fits (weight_pos p acc.upper) (weight_pos p base.upper) nz wu hlimit
      obtain ⟨lb, mb, o1, ring1, run1, hl1, rl1, w1⟩ := multiply_step k hp hcol hpos
        (self := ⟨s, i, i1⟩) (rhs := none) holds.lower holds.lower fl false ring holds.ring
      obtain ⟨ub, mb1, o2, ring2, run2, hl2, rl2, w2⟩ := multiply_step k hp hcol hpos
        (self := ⟨s1, i2, i3⟩) (rhs := none) holds.upper holds.upper fu true ring1 rl1
      obtain ⟨r1, shift, hr1⟩ := halve remaining
      simp only [Bound.multiply_assign, Bool.false_eq_true, ↓reduceIte] at run1 run2
      simp only [run1, run2, Std.lift, Std.bind_ok, Std.uncurry_apply_pair]
      by_cases odd : remaining.val % 2 = 1
      · have flag : ((remaining &&& 1#u32) != 0#u32) = true := by
          rw [odd_flag]
          exact decide_eq_true odd
        rw [ite_eq_left flag]
        obtain ⟨la, mb2, o3, ring3, run3, hl3, rl3, w3⟩ := multiply_step k hp hcol hpos
          (self := ⟨s2, i4, i5⟩) (rhs := some lb) hl hl1
          (le_trans (by linarith) (le_trans al hlimit)) false ring2 rl2
        obtain ⟨ua, mb3, o4, ring4, run4, hl4, rl4, w4⟩ := multiply_step k hp hcol hpos
          (self := ⟨s3, i6, i7⟩) (rhs := some ub) hu hl2
          (le_trans (by linarith) (le_trans au hlimit)) true ring3 rl3
        simp only [Bound.multiply_assign, Bool.false_eq_true, ↓reduceIte] at run3 run4
        simp only [run3, run4, shift, Std.bind_ok, Std.uncurry_apply_pair]
        apply (WP.spec_ok _).2
        refine ⟨⟨times p base base, times p acc (times p base base), ⟨hl1, hl2, rl4⟩, hl3, hl4,
          ?_, ?_, ?_⟩, ?_⟩
        · rw [accumulate, dite_eq_right nz, ite_eq_left odd] at model
          rw [hr1]
          exact model
        · rw [hr1]
          exact accumulate_odd w1 w3 odd wl
        · rw [hr1]
          exact accumulate_odd w2 w4 odd wu
        · show r1.val < remaining.val
          omega
      · have flag : ¬ ((remaining &&& 1#u32) != 0#u32) = true := by
          rw [odd_flag]
          simpa using odd
        rw [ite_eq_right flag]
        simp only [shift, Std.bind_ok, Std.uncurry_apply_pair]
        apply (WP.spec_ok _).2
        refine ⟨⟨times p base base, acc, ⟨hl1, hl2, rl2⟩, hl, hu, ?_, ?_, ?_⟩, ?_⟩
        · rw [accumulate, dite_eq_right nz, ite_eq_right odd] at model
          rw [hr1]
          exact model
        · rw [hr1]
          exact accumulate_even w1 odd wl
        · rw [hr1]
          exact accumulate_even w2 odd wu
        · show r1.val < remaining.val
          omega
  · exact ⟨base, acc, hbase, hl, hu, model, wl, wu⟩

end Feelite.RoundedPowerExtracted
