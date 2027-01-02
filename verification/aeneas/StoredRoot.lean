import DecimalRootGrid
import DecimalSumSpan
import DecimalSqrtProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.StoredRoot

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open SumGroupsSpec (Reduced coeff magnitude)
open DivisionSpec (FixedExactDecimal exactValue)
open DivisionCorePremises (wordsValue)
open feelite_decnum
open private reduced_bounds from DecimalSumSpan

private theorem within {v : FixedExactDecimal} (nonzero : Reduced v)
    (fits : Fits 76 (exactValue v)) :
    wordsValue v.coefficient.val < 10 ^ 76 ∧ -76 ≤ v.exponent.val ∧ v.exponent.val < 76 := by
  have bounds := reduced_bounds v nonzero fits
  have mag : (coeff v).natAbs = magnitude v := by
    cases h : v.negative <;> simp [coeff, h]
  have ten : ¬ (10 : ℤ) ∣ coeff v := by
    have lt := bounds.2.trans (show (76 : ℤ) < I64.max by rw [I64.max_eq]; decide)
    intro dvd
    have divides := Int.natAbs_dvd_natAbs.mpr dvd
    rw [mag] at divides
    exact nonzero.2 lt (Nat.mod_eq_zero_of_dvd divides)
  change Fits 76 (DivisionSpec.decimalValue (coeff v) v.exponent.val) at fits
  rw [DivisionProof.decimalValue_eq] at fits
  have cap := ((DecimalStorage.normalized ten 76).mp fits).1
  rw [mag] at cap
  exact ⟨cap, bounds⟩

theorem inputs (p : SampleRatio.Premises) (padding : SumGroupsSpec.Padding)
    (v : FixedExactDecimal) (scale : DecimalScale)
    (fits : Fits 76 (exactValue v)) :
    ∃ (r : FixedExactDecimal) (s : Slice U64) (one : SampleRatioCompose.Divisor) (u : Usize),
      fixed_sqrt.NonnegativeRadicand.without_padding v = .ok r ∧ exactValue r = exactValue v ∧
      core.num.nonzero.NonZero.get SampleRatioCompose.divisorWord one = .ok 1#u128 ∧
      s.val.length ≤ 4 ∧ wordsValue s.val = wordsValue r.coefficient.val ∧
      fixed_sqrt.decimal_sqrt r scale =
        fixed_sqrt.sample_ratio.sample_ratio s one (core.convert.num.FromI128I64.from r.exponent) scale ∧
      payload.integer_words s = .ok u ∧
      (u = 0#usize ↔ wordsValue s.val = 0) ∧
      (u ≠ 0#usize → wordsValue s.val < 10 ^ 76 ∧ -76 ≤ r.exponent.val ∧ r.exponent.val < 76) := by
  obtain ⟨r, logical⟩ := SumGroups.padding padding v
  obtain ⟨s, one, get, value, length, call⟩ := DecimalSqrt.arguments p r scale
  have drop := p.prepare.2.1
  obtain ⟨u, read, isZero⟩ := SquareRootScaleGrid.count ⟨drop.searchLast, drop.usedLength⟩ s
  have empty : u = 0#usize ↔ wordsValue s.val = 0 := by
    rw [UScalar.eq_equiv]
    exact isZero
  refine ⟨r, s, one, u, ?_, logical.exact, get, length, value, call, read, empty, ?_⟩
  · unfold fixed_sqrt.NonnegativeRadicand.without_padding
    rw [logical.call, Std.bind_ok]
  · intro present
    have nz : magnitude v ≠ 0 := by
      intro h
      apply present
      rw [empty, value, logical.zero h]
      exact h
    rw [value]
    exact within (logical.nonzero nz) (logical.exact ▸ fits)

open fixed_sqrt.sample_ratio
open SampleRatioScalingSpec (Chosen shift)

theorem paths (p : SampleRatio.Premises) (padding : SumGroupsSpec.Padding)
    (v : FixedExactDecimal) (scale : DecimalScale)
    (fits : Fits 76 (exactValue v)) (legal : scale.val ≤ 38) :
    ∃ r, fixed_sqrt.NonnegativeRadicand.without_padding v = .ok r ∧
      exactValue r = exactValue v ∧
      ((∃ z, fixed_sqrt.decimal_sqrt r scale = .ok (.Ok z) ∧
        z.coefficient.val = List.replicate 4 0#u64 ∧ z.exponent = 0#i64 ∧ z.negative = false) ∨
       ∃ (s : Slice U64) (one : SampleRatioCompose.Divisor) (g : ScaleDirection),
         let e := core.convert.num.FromI128I64.from r.exponent
         fixed_sqrt.decimal_sqrt r scale = sample_ratio s one e scale ∧
         core.num.nonzero.NonZero.get SampleRatioCompose.divisorWord one = .ok 1#u128 ∧
         wordsValue s.val = wordsValue r.coefficient.val ∧ wordsValue s.val ≠ 0 ∧
         ratio_scaling s e scale = .ok (.Scaled g) ∧
         Chosen s (shift e scale) (.Scaled g)) := by
  obtain ⟨r, s, one, u, reduce, value, get, _, same, call, read, zero, bounded⟩ :=
    inputs p padding v scale fits
  refine ⟨r, reduce, value, ?_⟩
  obtain ⟨z, runZ, coeffZ, expZ, signZ⟩ := SquareRootScaleGrid.zero
  have asserted := SampleRatioCompose.bounded (words := s)
    (e := core.convert.num.FromI128I64.from r.exponent) (fun nonzero => by
      rw [core.convert.num.FromI128I64.from_val_eq]
      have := (bounded (mt zero.mp nonzero)).2.2
      omega) zero.mpr
  by_cases empty : u = 0#usize
  · left
    refine ⟨z, ?_, coeffZ, expZ, signZ⟩
    rw [call]
    unfold sample_ratio
    simp only [read, Std.bind_ok, asserted]
    simp only [empty, ite_true, runZ, Std.bind_ok]
  obtain ⟨_, lower, upper⟩ := bounded empty
  obtain ⟨out, run, chosen⟩ :=
    DecimalRootGrid.sqrt_grid s
      (core.convert.num.FromI128I64.from r.exponent) scale legal
      (by rw [core.convert.num.FromI128I64.from_val_eq]; exact abs_le.mpr ⟨by omega, by omega⟩)
  cases out with
  | RoundedZero =>
    left
    refine ⟨z, ?_, coeffZ, expZ, signZ⟩
    rw [call]
    unfold sample_ratio
    simp only [read, Std.bind_ok, asserted]
    simp only [empty, ite_false, run, runZ, Std.bind_ok]
  | Scaled g =>
    right
    exact ⟨s, one, g, call, get, same, mt zero.mpr empty, run, chosen⟩

end Feelite.StoredRoot

#print axioms Feelite.StoredRoot.inputs
#print axioms Feelite.StoredRoot.paths
