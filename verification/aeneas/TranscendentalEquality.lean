import TranscendentalCaller
import DivisionNormalizeCanonical
import SquareRootScaleGridZero
import SumGroupsPadding
import AggregateDecimalDownshiftPrefix

namespace Feelite.TranscendentalEquality

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal exactValue coefficientValue)
open DivisionProof (checked exactValue_zero_iff signedCoefficient)
open DivisionNormalizeCanonical (Canonical canonical_unique)
open DivisionCorePremises (wordsValue)
open TranscendentalCaller (ThenSome)
open RootCall.diagnostic (Span)
open feelite_decnum
open private trimmed_zero from SquareRootScaleGridZero

theorem reduced {x : FixedExactDecimal} (h : SumGroupsSpec.Reduced x) : Canonical x := by
  refine ⟨fun hz => (h.1 hz).elim, ?_⟩
  intro _ ne
  have range : I64.min ≤ x.exponent.val ∧ x.exponent.val ≤ I64.max := by
    simpa only [IScalar.rMin_eq_min, IScalar.rMax_eq_max,
      IScalar.min_IScalarTy_I64_eq, IScalar.max_IScalarTy_I64_eq] using x.exponent.hrBounds
  have bound : x.exponent.val < I64.max := by
    apply lt_of_le_of_ne range.2
    rw [I64.max_eq]
    exact ne
  have nd : ¬ 10 ∣ coefficientValue x.coefficient := fun dvd => h.2 bound (Nat.mod_eq_zero_of_dvd dvd)
  have nz : ¬ (10 : ℤ) ∣ (coefficientValue x.coefficient : ℤ) := by exact_mod_cast nd
  cases s : x.negative <;> simp [signedCoefficient, nz]

theorem same_nonzero (padding : SumGroupsSpec.Padding) (x y : FixedExactDecimal)
    (eq : exactValue x = exactValue y) (nonzero : exactValue x ≠ 0) :
    fixed_sqrt.NonnegativeRadicand.without_padding x =
      fixed_sqrt.NonnegativeRadicand.without_padding y := by
  obtain ⟨u, hu⟩ := SumGroups.padding padding x
  obtain ⟨v, hv⟩ := SumGroups.padding padding y
  have xu := reduced (hu.nonzero ((exactValue_zero_iff x).not.mp nonzero))
  have yv := reduced (hv.nonzero ((exactValue_zero_iff y).not.mp (eq ▸ nonzero)))
  have same := canonical_unique xu yv (hu.exact.trans (eq.trans hv.exact.symm))
  simp only [fixed_sqrt.NonnegativeRadicand.without_padding, hu.call, hv.call, same, Std.bind_ok]

theorem zero_kernel (drop : AggregateDecimalDownshiftSpec.Contracts) (x : FixedExactDecimal) (scale : DecimalScale)
    (zero : exactValue x = 0) :
    fixed_sqrt.decimal_sqrt x scale = (do
      let _ ← core.num.nonzero.NonZeroU128NonZeroU128Inner.MIN
      let z ← fixed_exact.normalized.FixedExactDecimal.from_u64 0#u64
      ok (.Ok z)) := by
  obtain ⟨u, run, trim⟩ := AggregateDecimalDownshift.used_correct drop (Array.to_slice x.coefficient)
  have zeroWords : wordsValue (Array.to_slice x.coefficient).val = 0 := by
    have h : wordsValue x.coefficient.val = 0 := (exactValue_zero_iff x).mp zero
    simpa [Array.to_slice] using h
  have top := (trimmed_zero trim).mpr zeroWords
  have range : u ≤ (Array.to_slice x.coefficient).length := trim.1
  obtain ⟨s, indexRun, sVal, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ (Array.to_slice x.coefficient) range)
  change s.val = (Array.to_slice x.coefficient).val.slice 0 u.val at sVal
  have empty : s.val = [] := by rw [sVal, List.slice_zero_j, top, List.take_zero]
  obtain ⟨j, active, h⟩ := AggregateDecimalDownshift.used_correct drop s
  have jzero : j = 0#usize := by
    apply (UScalar.eq_equiv ..).mpr
    exact (trimmed_zero h).mpr (by rw [empty]; rfl)
  have indexRun' : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U64) (Array.to_slice x.coefficient) ⟨u⟩ = ok s := indexRun
  have asserted (e : I128) : massert (j = 0#usize || e ≤ 152#i128) = ok () :=
    (massert_ok _).2 (by simp [jzero])
  unfold fixed_sqrt.decimal_sqrt
  simp only [lift, run, core.array.Array.index, core.ops.index.IndexSlice, indexRun',
    Std.bind_ok, fixed_sqrt.sample_ratio.sample_ratio, active, asserted]
  simp only [jzero, ite_true]

theorem sqrt_accepts (someFn : ThenSome) (x : FixedExactDecimal) (ok : 0 ≤ exactValue x) :
    fixed_sqrt.NonnegativeRadicand.new x = .ok (some x) := by
  cases sign : x.negative with
  | false => simp [fixed_sqrt.NonnegativeRadicand.new, sign, someFn, Std.bind_ok]
  | true =>
    have z : exactValue x = 0 := by
      by_contra ne
      have h := (TranscendentalCaller.positive_iff x).mp (lt_of_le_of_ne ok (Ne.symm ne))
      simp [sign] at h
    have zero := (exactValue_zero_iff x).mp z
    simp [fixed_sqrt.NonnegativeRadicand.new, sign, zero, someFn, DivisionProof.is_zero_correct, Std.bind_ok]

theorem same_root (padding : SumGroupsSpec.Padding) (drop : AggregateDecimalDownshiftSpec.Contracts)
    (s : DecimalScale) (span : Span) (op : Str)
    (x y : FixedExactDecimal) (eq : exactValue x = exactValue y) :
    RootCall.eval.builtin_transcendental.sqrt span op x s =
      RootCall.eval.builtin_transcendental.sqrt span op y s := by
  unfold RootCall.eval.builtin_transcendental.sqrt
  by_cases zero : exactValue x = 0
  · have zero' := eq.symm.trans zero
    obtain ⟨u, hu⟩ := SumGroups.padding padding x
    obtain ⟨v, hv⟩ := SumGroups.padding padding y
    simp only [fixed_sqrt.NonnegativeRadicand.without_padding, hu.call, hv.call, Std.bind_ok,
      zero_kernel drop u s (hu.exact.trans zero), zero_kernel drop v s (hv.exact.trans zero')]
  · rw [same_nonzero padding x y eq zero]

end Feelite.TranscendentalEquality

#print axioms Feelite.TranscendentalEquality.reduced
#print axioms Feelite.TranscendentalEquality.same_nonzero
#print axioms Feelite.TranscendentalEquality.zero_kernel
#print axioms Feelite.TranscendentalEquality.sqrt_accepts
#print axioms Feelite.TranscendentalEquality.same_root
