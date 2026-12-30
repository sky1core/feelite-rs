import SumScalarAccumulate
import SumScalarScale
import DivisionSpec

namespace Feelite.SumByWidth

open Aeneas Aeneas.Std
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open StackExtract.feelite_decnum.fixed_exact.sum
open SumAlignment (nonzero)
open SumScalarScale (aligned signed aligned_abs)
open IteratorOrder (wordsValue)
open DivisionSpec (decimalValue)

def value (t : NarrowSum) : ℚ :=
  decimalValue (signed t.coefficient.val t.negative) t.exponent.val

def refValue (r : ExactDecimalRef) : ℚ :=
  decimalValue (signed (wordsValue r.coefficient.val) r.negative) r.exponent.val

def zeroFields (t : NarrowSum) : Prop :=
  t.coefficient.val = 0 ∧ t.exponent.val = 0 ∧ t.negative = false

private theorem mem_nonzero (refs : List ExactDecimalRef) (r : ExactDecimalRef) :
    r ∈ nonzero refs ↔ r ∈ refs ∧ r.coefficient.val ≠ [] := by
  simp [nonzero, List.isEmpty_eq_false_iff]

private theorem aligned_eq_zero (min : I64) (x : ExactDecimalRef) (empty : x.coefficient.val = []) :
    aligned min x = 0 := by
  simp [aligned, SumWidth.alignedMagnitude, signed, empty, wordsValue]

private theorem refValue_eq_zero (x : ExactDecimalRef) (empty : x.coefficient.val = []) :
    refValue x = 0 := by
  simp [refValue, decimalValue, signed, empty, wordsValue]

private theorem sum_filter (refs : List ExactDecimalRef) (min : I64) :
    (refs.map fun x => (aligned min x).natAbs).sum =
      ((nonzero refs).map fun x => (aligned min x).natAbs).sum := by
  induction refs with
  | nil => rfl
  | cons x xs ih =>
    unfold nonzero at ih
    by_cases empty : x.coefficient.val = []
    · simp [nonzero, empty, aligned_eq_zero min x empty, ih]
    · simp [nonzero, List.isEmpty_eq_false_iff, empty, ih]

private theorem sum_below (xs : List Nat) (bound : Nat)
    (pos : 0 < xs.length) (each : ∀ x ∈ xs, x < bound) :
    xs.sum < xs.length * bound := by
  have le : xs.sum ≤ xs.length * (bound - 1) := by
    clear pos
    induction xs with
    | nil => simp
    | cons x tail ih =>
      have head := each x List.mem_cons_self
      have h := ih (fun y hy => each y (List.mem_cons_of_mem x hy))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have positive : 0 < bound := by
    obtain ⟨x, mem⟩ := List.length_pos_iff_exists_mem.mp pos
    exact Nat.zero_le x |>.trans_lt (each x mem)
  exact le.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) pos)

private theorem total_fits (refs : List ExactDecimalRef) (min : I64) (extra signedBits : Nat)
    (positive : 0 < (nonzero refs).length) (count : (nonzero refs).length ≤ 2 ^ extra)
    (fits : SumWidth.FitsWidth (nonzero refs) min extra signedBits) :
    (refs.map fun x => (aligned min x).natAbs).sum < 2 ^ signedBits := by
  obtain ⟨bits, width, each⟩ := fits
  rw [sum_filter]
  have h := sum_below ((nonzero refs).map fun x => (aligned min x).natAbs) (2 ^ bits)
    (by simpa only [List.length_map]) (by
      intro k hk
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hk
      exact (aligned_abs min x).symm ▸ (each x mem).2)
  rw [List.length_map] at h
  calc
    _ < (nonzero refs).length * 2 ^ bits := h
    _ ≤ 2 ^ extra * 2 ^ bits := Nat.mul_le_mul_right _ count
    _ = 2 ^ (bits + extra) := by rw [pow_add, Nat.mul_comm]
    _ ≤ 2 ^ signedBits := Nat.pow_le_pow_right (by decide) width

private theorem signed_of_abs (z : Int) : signed z.natAbs (decide (z < 0)) = z := by
  unfold signed
  by_cases neg : z < 0
  · simp only [neg, decide_true, ite_true]
    rw [← Int.natAbs_neg, Int.ofNat_natAbs_of_nonneg (by omega), neg_neg]
  · simp only [neg, decide_false, Bool.false_eq_true, ite_false]
    exact Int.ofNat_natAbs_of_nonneg (by omega)

private theorem decimalValue_eq (k e : Int) :
    decimalValue k e = (k : ℚ) * 10 ^ e := by
  unfold decimalValue
  split <;> simp_all

private theorem read_aligned (min : I64) (refs : List ExactDecimalRef)
    (ordered : ∀ x ∈ nonzero refs, min.val ≤ x.exponent.val) :
    (((refs.map (aligned min)).sum : Int) : ℚ) * 10 ^ min.val = (refs.map refValue).sum := by
  induction refs with
  | nil => simp
  | cons x xs ih =>
    have tail : ∀ y ∈ nonzero xs, min.val ≤ y.exponent.val := by
      intro y hy
      obtain ⟨mem, ne⟩ := (mem_nonzero _ _).1 hy
      exact ordered y ((mem_nonzero _ _).2 ⟨List.mem_cons_of_mem x mem, ne⟩)
    have head : ((aligned min x : Int) : ℚ) * 10 ^ min.val = refValue x := by
      by_cases empty : x.coefficient.val = []
      · simp [aligned_eq_zero min x empty, refValue_eq_zero x empty]
      · have lo := ordered x ((mem_nonzero _ _).2 ⟨List.mem_cons_self, empty⟩)
        have place : (10 : ℚ) ^ x.exponent.val =
            (10 : ℚ) ^ (x.exponent.val - min.val).toNat * 10 ^ min.val := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr lo),
            ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), sub_add_cancel]
        simp only [aligned, SumWidth.alignedMagnitude, refValue, decimalValue_eq, place]
        cases x.negative <;> simp [signed, mul_assoc]
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, head, ih tail]

private theorem scalar_value (refs : List ExactDecimalRef) (min : I64) (t : NarrowSum)
    (ordered : ∀ x ∈ nonzero refs, min.val ≤ x.exponent.val)
    (coef : t.coefficient.val = ((refs.map (aligned min)).sum).natAbs)
    (sign : t.negative = decide ((refs.map (aligned min)).sum < 0))
    (exp : t.exponent = if (refs.map (aligned min)).sum = 0 then 0#i64 else min) :
    value t = (refs.map refValue).sum := by
  unfold value
  rw [coef, sign, signed_of_abs]
  by_cases zero : (refs.map (aligned min)).sum = 0
  · have eq := read_aligned min refs ordered
    rw [zero] at eq ⊢
    simpa [decimalValue] using eq
  · rw [exp, ite_eq_right zero, decimalValue_eq]
    exact read_aligned min refs ordered

private theorem empty_alignment (refs : List ExactDecimalRef) (h : nonzero refs = []) :
    (refs.map refValue).sum = 0 := by
  have each : ∀ x ∈ refs, refValue x = 0 := by
    intro x mem
    by_cases empty : x.coefficient.val = []
    · exact refValue_eq_zero x empty
    · have hit := (mem_nonzero refs x).2 ⟨mem, empty⟩
      simp [h] at hit
  apply List.sum_eq_zero
  intro x mem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  exact each r hr

theorem by_width {I : Type} (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (copy : core.clone.Clone I) (it : I) (refs : List ExactDecimalRef)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (copyRun : copy.clone it = .ok it) (valid : SumAlignment.Valid refs)
    (bounded : refs.length ≤ 2 ^ 20) :
    ∃ path, sum_by_width reader copy it = .ok path ∧
      (match path with
      | .Scalar t => value t = (refs.map refValue).sum
      | .Expanded => True) ∧
      (nonzero refs = [] → ∃ z, path = .Scalar z ∧ zeroFields z) := by
  obtain ⟨a, inspected, summary⟩ := SumAlignment.inspect reader it refs items valid bounded
  unfold sum_by_width
  simp only [copyRun, Std.bind_ok, inspected]
  by_cases empty : a.nonzero = 0#usize
  · let z : NarrowSum := { coefficient := 0#u128, exponent := 0#i64, negative := false }
    have noTerms : nonzero refs = [] := by
      apply List.length_eq_zero_iff.mp
      rw [← summary.count, empty]
      rfl
    exact ⟨.Scalar z, by rw [ite_eq_left empty], by rw [empty_alignment _ noTerms]; rfl,
      fun _ => ⟨z, rfl, rfl, rfl, rfl⟩⟩
  rw [ite_eq_right empty]
  have pos : 0 < a.nonzero.val :=
    Nat.pos_of_ne_zero fun h => empty ((UScalar.eq_equiv ..).mpr h)
  have cap : a.nonzero.val ≤ 2 ^ 20 := by
    rw [summary.count]
    exact (List.length_filter_le ..).trans bounded
  obtain ⟨prior, extra, sub, bitsRun, bitsCap, bitsCount⟩ := SumWidth.count_bits a.nonzero pos cap
  obtain ⟨width, selected, enough⟩ := SumWidth.choose a refs summary empty extra bitsCap
  simp only [sub, Std.bind_ok, Std.lift, bitsRun, selected]
  have ordered (x : ExactDecimalRef) (mem : x ∈ nonzero refs) :=
    (summary.terms x mem).1
  have nz : 0 < (nonzero refs).length := summary.count ▸ pos
  have count : (nonzero refs).length ≤ 2 ^ extra.val := summary.count ▸ bitsCount
  have impossible : nonzero refs = [] → False := by
    intro h
    simp [h] at nz
  cases width with
  | EightWords =>
    exact ⟨.Expanded, by simp only [Std.bind_ok, Std.uncurry_apply_pair, ite_true],
      trivial, fun h => (impossible h).elim⟩
  | Word =>
    obtain ⟨bits, room, alignedBound⟩ := enough
    let ops := StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient
    obtain ⟨t, run, coef, sign, exp⟩ := SumScalarAccumulate.accumulate_fields
      ops reader a.minimum (fun x : I64 => x.val) (aligned a.minimum) (2 ^ 63) it refs items
      ⟨0#i64, rfl, rfl⟩
      (by
        intro x mem
        by_cases noWords : x.coefficient.val = []
        · refine ⟨0#i64, ?_, by rw [aligned_eq_zero _ _ noWords]; rfl⟩
          simp [ops, StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient,
            StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled,
            ExactDecimalRef.parts, core.slice.Slice.is_empty, noWords, Std.bind_ok]
        · obtain ⟨lo, fit⟩ := alignedBound x ((mem_nonzero _ _).2 ⟨mem, noWords⟩)
          exact SumScalarScale.scaled_word x a.minimum noWords (valid x mem).2 lo
            (fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun x y fit => SumScalarAccumulate.plusWord x y (by scalar_tac) (by scalar_tac))
      SumScalarAccumulate.magnitude_word
      (total_fits refs a.minimum extra.val 63 nz count ⟨bits, room, alignedBound⟩)
    refine ⟨.Scalar t, ?_, scalar_value refs a.minimum t ordered coef sign exp, fun h => (impossible h).elim⟩
    simp only [ops] at run
    simp only [run]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]
  | DoubleWord =>
    obtain ⟨bits, room, alignedBound⟩ := enough
    let ops := StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient
    obtain ⟨t, run, coef, sign, exp⟩ := SumScalarAccumulate.accumulate_fields
      ops reader a.minimum (fun x : I128 => x.val) (aligned a.minimum) (2 ^ 127) it refs items
      ⟨0#i128, rfl, rfl⟩
      (by
        intro x mem
        by_cases noWords : x.coefficient.val = []
        · refine ⟨0#i128, ?_, by rw [aligned_eq_zero _ _ noWords]; rfl⟩
          simp [ops, StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient,
            StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled,
            ExactDecimalRef.parts, core.slice.Slice.is_empty, noWords, Std.bind_ok]
        · obtain ⟨lo, fit⟩ := alignedBound x ((mem_nonzero _ _).2 ⟨mem, noWords⟩)
          exact SumScalarScale.scaled_double x a.minimum noWords (valid x mem).2 lo
            (fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun x y fit => SumScalarAccumulate.plusDoubleWord x y (by scalar_tac) (by scalar_tac))
      SumScalarAccumulate.magnitude_double
      (total_fits refs a.minimum extra.val 127 nz count ⟨bits, room, alignedBound⟩)
    refine ⟨.Scalar t, ?_, scalar_value refs a.minimum t ordered coef sign exp, fun h => (impossible h).elim⟩
    simp only [ops] at run
    simp only [run]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]

end Feelite.SumByWidth
