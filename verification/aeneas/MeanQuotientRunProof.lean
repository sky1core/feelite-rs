import MeanQuotientRunLimits
import AggregateDecimalExpansionChoice

namespace Feelite.MeanQuotientRun

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue capacity)
open DivisionProof (checked)
open AggregateDecimalDownshiftSpec (Nearest rounded)
open AggregateDecimalExpansionSpec (numerator)
open MeanQuotientSpec (Start ticks extra)
open MeanQuotientRunSpec
open DecimalNormalization (NonzeroEnd)
open DivisionLimbQuotientNarrow (IterCmpPremise)
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient

theorem finish_eq_normalize_words (words : Buffer) (exponent : I64) (negative : Bool) :
    finish words exponent negative =
      fixed_exact.normalized.normalize_words words (alloc.vec.Vec.len words)
        (core.convert.num.FromI128I64.from exponent) negative := by
  have cast : core.convert.IntoFrom.into core.convert.FromI128I64 exponent =
      ok (core.convert.num.FromI128I64.from exponent) := rfl
  simp only [finish, cast, Std.bind_ok]

theorem divide_run_from_start
    (buffer : BufferFor (alloc.vec.Vec.reserve_exact alloc.alloc.Global)
      (alloc.vec.Vec.truncate alloc.alloc.Global) core.slice.Slice.first)
    {n : Divisor} {d : U64} (get : core.num.nonzero.NonZero.get word n = ok d)
    {s w : Buffer} {r : U64} (start : Start s.slice d w r) :
    divide_and_trim s n = ok (r, w) := by
  obtain ⟨q, used, _, run, usedRun, _, data⟩ := MeanQuotient.start_steps start
  obtain ⟨out, truncated, taken⟩ := buffer.truncate ⟨q⟩ used
  have same : out = w := by
    rw [alloc.vec.Vec.eq_iff, taken, data]
    rfl
  have deref : alloc.vec.Vec.deref (⟨q⟩ : Buffer) = q := by
    rw [Slice.eq_iff]
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    rfl
  unfold divide_and_trim
  simp only [Std.lift, alloc.vec.Vec.deref_mut, Std.bind_ok, get]
  change (do
    let (remainder, s1) ← div_word.div_word_in_place s.slice d
    let i1 ← payload.integer_words (alloc.vec.Vec.deref (⟨s1⟩ : Buffer))
    let words2 ← alloc.vec.Vec.truncate alloc.alloc.Global (⟨s1⟩ : Buffer) i1
    ok (remainder, words2)) = _
  rw [run]
  simp only [bind_tc_ok, deref, usedRun, truncated, same]

theorem divide_run (p : Premises) {n : Divisor} {d : U64}
    (get : core.num.nonzero.NonZero.get word n = ok d) (_positive : 0 < d.val)
    {s w : Buffer} {r : U64} (start : Start s.slice d w r) :
    divide_and_trim s n = ok (r, w) :=
  divide_run_from_start p.buffer get start

theorem word_nonzero (r : U64) : (r != 0#u64) = decide (r.val ≠ 0) := by
  by_cases zero : r = 0#u64
  · subst zero
    simp
  · have value : r.val ≠ 0 := by
      intro h
      apply zero
      scalar_tac
    simp [zero, value]

theorem exact_iff {q r d y : Nat} (lt : r < d)
    (near : Nearest (q * d + r) d y) : q * d + r = y * d ↔ r = 0 := by
  constructor
  · intro eq
    have md := congrArg (· % d) eq
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt lt] using md
  · rintro rfl
    have close := (near false q).1
    simp [AggregateDecimalDownshiftSpec.signed] at close
    omega

theorem finish_rounded (c : AggregateDecimalDownshiftSpec.Contracts) (cmp : IterCmpPremise) (v : Buffer)
    (inc : Bool) (t : I64) (negative : Bool) (trim : NonzeroEnd v.val)
    (room : v.val.length < Usize.max) {num den : Nat}
    (near : Nearest num den (rounded (wordsValue v.val) inc)) (inexact : Bool)
    (flag : inexact = true ↔ num ≠ rounded (wordsValue v.val) inc * den) :
    roundedAt num den t.val negative
      (if inexact then checkedFinish v inc t negative else carryFinish v inc t negative) := by
  obtain ⟨out, applied, val, _⟩ := AggregateDecimalExpansion.carry v inc room
  refine ⟨_, near, ?_⟩
  rw [checked_run c cmp, carry_run applied]
  by_cases fit : withinRange num den (rounded (wordsValue v.val) inc)
  · left
    refine ⟨fit, out, t, MeanAccumulatorTrim.applied_trimmed applied trim, le_rfl,
      by simp [ticks, val], ?_⟩
    split
    · next h => rw [ite_eq_left (fit.resolve_left (flag.mp h))]
    · rfl
  · right
    refine ⟨Or.inl fit, ?_⟩
    have yes := flag.mpr (fun same => fit (Or.inl same))
    rw [ite_eq_left yes, ite_eq_right (fun small => fit (Or.inr small))]

theorem after_loop_run (contracts : MeanQuotientSpec.Contracts) (p : Premises) (cmp : IterCmpPremise)
    {n : Divisor} {d : U64} (get : core.num.nonzero.NonZero.get word n = ok d)
    (v : Buffer) (u : U64) (t f : I64) (negative : Bool) (trim : NonzeroEnd v.val)
    (bound : u.val < d.val) (above : t.val ≤ f.val)
    (stop : u = 0#u64 ∨ f = t ∨ 4 < v.val.length) :
    roundedAt (numerator v u d * 10 ^ (f.val - t.val).toNat) d.val t.val negative
      (afterLoop n t negative v u f) := by
  by_cases zero : u = 0#u64
  · have same : numerator v u d * 10 ^ (f.val - t.val).toNat =
        ticks (wordsValue v.val) f.val t.val * d.val := by
      simp only [numerator, zero, show (0#u64).val = 0 from rfl, Nat.add_zero, ticks]
      ring
    exact ⟨_, MeanQuotient.value.2 _ _ _ (Nat.zero_lt_of_lt bound) same,
      Or.inl ⟨Or.inl same, v, f, trim, above, rfl, by rw [afterLoop, ite_eq_left zero]⟩⟩
  have nz : u.val ≠ 0 := fun h => zero ((UScalar.eq_equiv ..).mpr h)
  obtain ⟨b, inc, ⟨sub, _, choose⟩, near⟩ := AggregateDecimalExpansion.choice (wordsValue v.val) u d bound
  have endRun : afterLoop n t negative v u f = checkedFinish v inc t negative := by
    unfold afterLoop
    simp only [ite_eq_right zero, first_run p v, Std.bind_ok, odd_run v, round_up_words,
      get, sub, choose]
  rw [endRun]
  by_cases width : 4 < v.val.length
  · have wide := wide_value trim width
    have full : ¬ rounded (wordsValue v.val) inc < 10 ^ 76 := by
      have := (show 10 ^ 76 ≤ capacity by decide).trans wide
      unfold rounded
      split <;> omega
    rw [checked_run contracts.1 cmp, ite_eq_right full]
    exact wide_failure wide nz bound _ _
  · have same : f = t := (stop.resolve_left zero).resolve_right width
    rw [same, sub_self, Int.toNat_zero, pow_zero, Nat.mul_one]
    have ne := mt (exact_iff bound near).mp nz
    exact finish_rounded contracts.1 cmp v inc t negative trim (by scalar_tac) near true
      ⟨fun _ => ne, fun _ => rfl⟩

theorem forward_run (contracts : MeanQuotientSpec.Contracts) (p : Premises) (cmp : IterCmpPremise)
    {n : Divisor} {d : U64} (get : core.num.nonzero.NonZero.get word n = ok d)
    (w : Buffer) (r : U64) (e t : I64) (negative : Bool) (trim : NonzeroEnd w.val)
    (bound : r.val < d.val) (above : t.val ≤ e.val) (room : w.val.length * 8 ≤ Isize.max) :
    roundedAt (numerator w r d * 10 ^ (e.val - t.val).toNat) d.val t.val negative
      (afterDivide n w r e t negative) := by
  obtain ⟨v, u, f, loop, last, small, lo, hi, eq, stop⟩ :=
    loop_run contracts.2.2 get w t r e trim bound above
  rw [show (e.val - t.val).toNat = (e.val - f.val).toNat + (f.val - t.val).toNat by omega,
    pow_add, ← Nat.mul_assoc, eq]
  have ge : e ≥ t := above
  simp only [afterDivide, ite_eq_left ge, reserve_run p w r e t room, loop, Std.bind_ok,
    Std.uncurry_apply_pair]
  exact after_loop_run contracts p cmp get v u t f negative last small lo stop

theorem discarded {q u r d k y : Nat} (bound : u < 10 ^ k) (hr : r < d)
    (near : Nearest ((q * 10 ^ k + u) * d + r) (d * 10 ^ k) y) :
    (if decide (u ≠ 0) then true else decide (r ≠ 0)) = true ↔
      (q * 10 ^ k + u) * d + r ≠ y * (d * 10 ^ k) := by
  have lt : d * u + r < d * 10 ^ k := by
    calc
      _ < d * u + d := Nat.add_lt_add_left hr _
      _ = d * (u + 1) := (Nat.mul_succ ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ bound
  have eq : (q * 10 ^ k + u) * d + r = q * (d * 10 ^ k) + (d * u + r) := by ring
  rw [eq] at near ⊢
  have inv := not_congr (exact_iff lt near)
  refine Iff.trans ?_ inv.symm
  simp only [ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  by_cases zero : u = 0 <;> simp [zero, Nat.ne_of_gt (Nat.zero_lt_of_lt hr)]

theorem backward_run (contracts : MeanQuotientSpec.Contracts) (p : Premises) (cmp : IterCmpPremise)
    (n : Divisor) (w : Buffer) (r d : U64) (e t : I64) (negative : Bool)
    (bound : r.val < d.val) (lt : e.val < t.val) (room : w.val.length < Usize.max) :
    roundedAt (numerator w r d) (d.val * 10 ^ (t.val - e.val).toNat) t.val negative
      (afterDivide n w r e t negative) := by
  obtain ⟨gap, sub, diff⟩ := checked (I128.sub_spec
    (x := core.convert.num.FromI128I64.from t) (y := core.convert.num.FromI128I64.from e)
    (by simp only [core.convert.num.FromI128I64.from_val_eq]; scalar_tac)
    (by simp only [core.convert.num.FromI128I64.from_val_eq]; scalar_tac))
  simp only [core.convert.num.FromI128I64.from_val_eq] at diff
  obtain ⟨q, cast, val⟩ :=
    checked (IScalar.hcast_inBounds_spec UScalarTy.U128 gap (by scalar_tac))
  simp only [Std.lift, ok.injEq] at cast
  subst cast
  let places := IScalar.hcast UScalarTy.U128 gap
  have size : places.val = (t.val - e.val).toNat := by unfold places; omega
  obtain ⟨drop, rest, side, inc, run, ⟨len, trim, u, division, small, leading⟩,
    mid, choose, near⟩ := AggregateDecimalDownshift.statement contracts.1 w.slice places d r (by omega) bound
  obtain ⟨v, trunc, data⟩ := p.buffer.truncate ⟨rest⟩ drop.used
  have data' : v.val = rest.val.take drop.used.val := data
  have last : NonzeroEnd v.val := by rw [data']; exact trim.2.2
  have space : v.val.length < Usize.max := by
    rw [data', List.length_take]
    exact lt_of_le_of_lt (min_le_right _ _) (len.le.trans_lt room)
  change wordsValue w.val = _ at division
  change Nearest (numerator w r d) _ (rounded (wordsValue (rest.val.take drop.used.val)) inc) at near
  rw [← data'] at choose near
  have flag := AggregateDecimalDownshift.nonzeroFromLeading leading
  have notGe : ¬ e ≥ t := not_le_of_gt lt
  rw [← size]
  unfold places at run
  simp only [afterDivide, ite_eq_right notGe, Std.lift, Std.bind_ok, sub, alloc.vec.Vec.deref_mut,
    run, Std.uncurry_apply_pair, trunc, word_nonzero, mid, first_run p v, odd_run_down v,
    p.word.isGt, p.word.isEq, choose, flag]
  have eq : (if decide (u ≠ 0) then (ok true : Result Bool) else ok (decide (r.val ≠ 0))) =
      ok (if decide (u ≠ 0) then true else decide (r.val ≠ 0)) := by split <;> rfl
  rw [eq, Std.bind_ok]
  apply finish_rounded contracts.1 cmp v inc t negative last space near
  unfold numerator at near ⊢
  rw [division] at near ⊢
  exact discarded small bound near

theorem statement : MeanQuotientRunSpec.Statement := by
  intro contracts p cmp s e negative t n d get room
  have positive : 0 < d.val := by
    obtain ⟨v, getV, nonzero⟩ := p.nonzero.positive n
    rw [get] at getV
    simp only [ok.injEq] at getV
    subst getV
    exact Nat.pos_of_ne_zero nonzero
  dsimp only
  rw [calculate_eq]
  by_cases empty : s.val = []
  · have length : s.length = 0 := by simp [alloc.vec.Vec.length, empty]
    simp only [Std.lift, Std.bind_ok, alloc.vec.Vec.is_empty, length, decide_true, ite_true, empty]
  · rw [ite_eq_right empty]
    have length : s.length ≠ 0 := by simp [alloc.vec.Vec.length, empty]
    obtain ⟨w, r, start⟩ := MeanQuotient.start_positive contracts.1 s.slice d positive
    refine ⟨w, r, start, ?_⟩
    have count : wordsValue s.val = numerator w r d := start.value
    have width : w.val.length ≤ s.val.length := start.width
    have targetVal := core.convert.num.FromI64I32.from_val_eq t
    simp only [Std.lift, Std.bind_ok, alloc.vec.Vec.is_empty, length, decide_false,
      Bool.false_eq_true, ite_false, divide_run_from_start p.buffer get start, Std.uncurry_apply_pair, count]
    rcases le_or_gt t.val e.val with above | below
    · rw [show (t.val - e.val).toNat = 0 by omega, pow_zero, Nat.mul_one]
      have h := forward_run contracts p cmp get w r e (core.convert.num.FromI64I32.from t)
        negative (MeanAccumulatorTrim.start_trimmed start) start.bound (by omega) (by omega)
      rw [targetVal] at h
      exact h
    · rw [show (e.val - t.val).toNat = 0 by omega, pow_zero, Nat.mul_one]
      have h := backward_run contracts p cmp n w r d e (core.convert.num.FromI64I32.from t)
        negative start.bound (by omega) (by
          have := isize_le_usize
          have positiveMax : 0 < Usize.max := by scalar_tac
          omega)
      rw [targetVal] at h
      exact h

end Feelite.MeanQuotientRun
