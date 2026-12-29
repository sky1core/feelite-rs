import SampleRatioScalingSpec

namespace Feelite.SampleRatioScaling

open Aeneas Aeneas.Std Result ControlFlow
open DivisionProof (checked)
open SampleRatioScalingSpec
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

theorem imin : IScalar.min .I128 = -170141183460469231731687303715884105728 := by
  rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]

theorem imax : IScalar.max .I128 = 170141183460469231731687303715884105727 := by
  rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]

theorem add_run (x y : I128) (lo : -(2 ^ 120 : Int) ≤ x.val + y.val)
    (hi : x.val + y.val ≤ 2 ^ 120) : ∃ z : I128, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, run, value⟩ := checked (IScalar.add_spec (x := x) (y := y)
    (by rw [imin]; omega) (by rw [imax]; omega))
  exact ⟨z, run, value⟩

theorem mul_run (x y : I128) (lo : -(2 ^ 120 : Int) ≤ x.val * y.val)
    (hi : x.val * y.val ≤ 2 ^ 120) : ∃ z : I128, x * y = ok z ∧ z.val = x.val * y.val := by
  obtain ⟨z, run, value⟩ := checked (IScalar.mul_spec (x := x) (y := y)
    (by rw [imin]; omega) (by rw [imax]; omega))
  exact ⟨z, run, value⟩

theorem neg_run (x : I128) (lo : -(2 ^ 120 : Int) ≤ x.val) :
    ∃ z : I128, (-. x) = ok z ∧ z.val = -x.val := by
  have notMin : (x.val : Int) ≠ IScalar.min .I128 := by rw [imin]; omega
  obtain ⟨z, run, value⟩ := checked (IScalar.neg_step x notMin)
  exact ⟨z, run, value⟩

theorem length_val (words : Slice U64) :
    (UScalar.hcast .I128 (Slice.len words)).val = (words.val.length : Int) := by
  have usize : Usize.max < 2 ^ 64 := by
    rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]
  have bound : words.val.length ≤ Usize.max := words.property
  have len : (Slice.len words).val = words.val.length := rfl
  rw [UScalar.hcast_val_eq, len]
  change Int.bmod (words.val.length : Int) (2 ^ 128) = _
  rw [Int.bmod_def]
  split <;> omega

theorem scale_run (scale : DecimalScale) :
    ∃ i : I32, DecimalScale.get scale = ok i ∧ i.val = (scale.val : Int) := by
  refine ⟨UScalar.hcast .I32 scale, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U8.lt_succ_max scale
  change scale.val < 256 at h
  change Int.bmod (scale.val : Int) (2 ^ 32) = _
  rw [Int.bmod_eq_of_le] <;> omega

theorem length_bound (words : Slice U64) : (words.val.length : Int) < 18446744073709551616 := by
  have usize : Usize.max < 2 ^ 64 := by
    rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]
  have bound : words.val.length ≤ Usize.max := words.property
  omega

theorem statement : Target ratio_scaling := by
  intro s e scale scaleBound exponent
  obtain ⟨elo, ehi⟩ := abs_le.mp exponent
  obtain ⟨i, scaleRun, iv⟩ := scale_run scale
  have i1v : (core.convert.num.FromI128I32.from i).val = (scale.val : Int) := by
    rw [core.convert.num.FromI128I32.from_val_eq, iv]
  obtain ⟨offset, offsetRun, offsetV⟩ := mul_run 2#i128 (core.convert.num.FromI128I32.from i)
    (by rw [i1v]; change _ ≤ (2 : Int) * _; omega) (by rw [i1v]; change (2 : Int) * _ ≤ _; omega)
  rw [i1v] at offsetV
  change offset.val = 2 * (scale.val : Int) at offsetV
  have lenV := length_val s
  have wBound := length_bound s
  obtain ⟨sh, shRun, shV⟩ := add_run e offset (by omega) (by omega)
  have shZ : shift e scale = sh.val := by rw [shV, offsetV]; rfl
  obtain ⟨i5, i5Run, i5V⟩ := mul_run (UScalar.hcast .I128 (Slice.len s)) 20#i128
    (by rw [lenV]; change _ ≤ (s.val.length : Int) * 20; omega)
    (by rw [lenV]; change (s.val.length : Int) * 20 ≤ _; omega)
  rw [lenV] at i5V
  change i5.val = (s.val.length : Int) * 20 at i5V
  obtain ⟨i6, i6Run, i6V⟩ := add_run i5 2#i128
    (by rw [i5V]; change _ ≤ _ + (2 : Int); omega) (by rw [i5V]; change _ + (2 : Int) ≤ _; omega)
  change i6.val = i5.val + 2 at i6V
  obtain ⟨i7, i7Run, i7V⟩ := neg_run i6 (by omega)
  by_cases tiny : sh.val < i7.val
  · have cond : sh < i7 := (IScalar.lt_equiv _ _).mpr tiny
    refine ⟨.RoundedZero, ?_, ?_⟩
    · simp only [ratio_scaling, lift, scaleRun, offsetRun, shRun, i5Run, i6Run, i7Run,
        Std.bind_ok, ite_eq_left cond]
    · change shift e scale < -(20 * (s.val.length : Int) + 2)
      omega
  · have cond : ¬ sh < i7 := fun h => tiny ((IScalar.lt_equiv _ _).mp h)
    by_cases down : sh.val < 0
    · have cond2 : sh < 0#i128 := (IScalar.lt_equiv _ _).mpr down
      obtain ⟨k, kRun, kV⟩ := neg_run sh (by omega)
      refine ⟨.Scaled (.Down k), ?_, ?_⟩
      · simp only [ratio_scaling, lift, scaleRun, offsetRun, shRun, i5Run, i6Run, i7Run,
          Std.bind_ok, ite_eq_right cond, ite_eq_left cond2, kRun]
      · change _ ≤ shift e scale ∧ shift e scale < 0 ∧ k.val = -shift e scale
        rw [shZ]
        exact ⟨by omega, down, kV⟩
    · have cond2 : ¬ sh < 0#i128 := fun h => down ((IScalar.lt_equiv _ _).mp h)
      refine ⟨.Scaled (.Up sh), ?_, ?_⟩
      · simp only [ratio_scaling, lift, scaleRun, offsetRun, shRun, i5Run, i6Run, i7Run,
          Std.bind_ok, ite_eq_right cond, ite_eq_right cond2]
      · change _ ≤ shift e scale ∧ 0 ≤ shift e scale ∧ sh.val = shift e scale
        rw [shZ]
        exact ⟨by omega, by omega, rfl⟩

#print axioms statement

end Feelite.SampleRatioScaling
