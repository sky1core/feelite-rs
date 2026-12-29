import TranscendentalIntervalKernelCore
import TranscendentalIntervalKernelExp
import TranscendentalIntervalScale
import TranscendentalInputCopy
import DivisionNormalize

namespace Feelite.ExpLogKernelInputs

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open DivisionCorePremises (capacity)
open DivisionProof (is_zero_correct decimalValue_eq checked)
open TranscendentalIntervalKernelCore (mag Scaled Ln10)
open TranscendentalIntervalKernelMath (NI U)
open TranscendentalIntervalKernelSpec (V toNI)
open TranscendentalInputSpec (widened)
open feelite_decnum feelite_decnum.fixed_exp_log

private theorem decimalValue_cast (c : ℕ) (e : ℤ) :
    ((decimalValue c e : ℚ) : ℝ) = mag c e := by
  rw [decimalValue_eq, mag]
  push_cast
  rfl

theorem guard_cast (c : ℕ) (e : ℤ) :
    (100 : ℚ) ≤ decimalValue c e ↔ 100 ≤ mag c e := by
  rw [← decimalValue_cast]
  exact_mod_cast (Iff.rfl : ((100 : ℚ) ≤ decimalValue c e) ↔ _)

theorem exactValue_cast (x : FixedExactDecimal) :
    ((exactValue x : ℚ) : ℝ) =
      if x.negative then -mag (coefficientValue x.coefficient) x.exponent.val
      else mag (coefficientValue x.coefficient) x.exponent.val := by
  unfold exactValue
  cases h : x.negative
  · simpa only [h, Bool.false_eq_true, ite_false] using
      decimalValue_cast (coefficientValue x.coefficient) x.exponent.val
  · simp only [ite_true, decimalValue_eq, mag]
    push_cast
    ring

theorem from_u64_value (n : U64) :
    ∃ y, fixed_exact.normalized.FixedExactDecimal.from_u64 n = .ok y ∧
      exactValue y = (n.val : ℚ) := by
  let words : Uint256 := Array.make 4#usize [n, 0#u64, 0#u64, 0#u64]
  have hw : coefficientValue words = n.val := by
    change n.val + (2 ^ 64 : ℕ) * 0 = n.val
    simp
  refine ⟨⟨words, 0#i64, false⟩, ?_, ?_⟩
  · change fixed_exact.normalized.FixedExactDecimal.from_parts words 0#i64 false = _
    rw [fixed_exact.normalized.FixedExactDecimal.from_parts, is_zero_correct, Std.bind_ok]
    split <;> rw [Std.bind_ok]
  · change decimalValue (coefficientValue words) 0 = _
    rw [hw, decimalValue_eq]
    simp

theorem convert_exponent (e : I64) :
    core.convert.num.FromI128I64.from e = widened e := by
  apply (IScalar.eq_equiv _ _).2
  rw [widened, I128.ofInt_val_eq]
  scalar_tac

theorem scaled_input_correct (drop : AggregateDecimalDownshiftSpec.Contracts)
    (align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted) (x : FixedExactDecimal)
    (w : TranscendentalIntervalKernelSpec.W7) (hw : V w = coefficientValue x.coefficient)
    (hm : mag (coefficientValue x.coefficient) x.exponent.val < 100) :
    ∃ i, scaled_input w (widened x.exponent) = .ok i ∧
      Scaled (coefficientValue x.coefficient) x.exponent.val (toNI i) := by
  have he : (widened x.exponent).val = x.exponent.val := by
    rw [widened, I128.ofInt_val_eq]
  have hb := x.exponent.hBounds
  change -(2 ^ 63 : ℤ) ≤ x.exponent.val ∧ x.exponent.val < 2 ^ 63 at hb
  by_cases h : -100 ≤ x.exponent.val
  · have hf := TranscendentalIntervalKernelCore.scaled_fits h hm
    obtain ⟨i, hi, hlo, hhi⟩ := TranscendentalIntervalScale.scaleUp align w (widened x.exponent)
      (by rwa [he]) (he ▸ hb.2) (by rwa [he, hw])
    rw [he, hw] at hlo
    exact ⟨i, hi, Or.inl ⟨h, hlo, hhi⟩⟩
  · obtain ⟨i, hi, hlo, hhi⟩ := TranscendentalIntervalScale.scaleDown drop w (widened x.exponent)
      (by rw [he]; omega) (he ▸ hb.1)
    rw [he, hw] at hlo hhi
    exact ⟨i, hi, Or.inr ⟨by omega, hlo, hhi⟩⟩

theorem ln10_correct :
    ∃ l, interval_const LN10 = .ok l ∧ Ln10 (toNI l) := by
  have h : LogSeriesBoundsSpec.LogConstants interval_const := LogSeriesBounds.grid_correct
  obtain ⟨l, hr, hlo, hhi, hbelow, habove⟩ := h.2.2.2
  rw [← hlo] at hhi
  change (V l.lo : ℝ) < Real.log 10 * (V GRID : ℝ) at hbelow
  change Real.log 10 * (V GRID : ℝ) < (V l.hi : ℝ) at habove
  rw [TranscendentalIntervalKernelExp.V_grid] at hbelow habove
  exact ⟨l, hr, ⟨congrArg V hlo, hhi, hbelow, habove⟩⟩

theorem digits_bound {c d : ℕ} (hc : c < capacity) (hlow : 10 ^ (d - 1) ≤ c) :
    d ≤ 78 := by
  have hc78 : capacity ≤ 10 ^ 78 := by unfold capacity; decide +kernel
  by_contra hd
  have hpow : 10 ^ 78 ≤ 10 ^ (d - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge (hc78.trans (hpow.trans hlow))) hc

theorem decade_arithmetic (e d : I64) (hd1 : 1 ≤ d.val) (hd78 : d.val ≤ 78) :
    ∃ a D shift : I128,
      (core.convert.num.FromI128I64.from e + core.convert.num.FromI128I64.from d :
        Result I128) = .ok a ∧
      (a - 1#i128 : Result I128) = .ok D ∧
      (1#i128 - core.convert.num.FromI128I64.from d : Result I128) = .ok shift ∧
      D.val = e.val + d.val - 1 ∧ shift.val = 1 - d.val ∧ D.val.natAbs < 2 ^ 64 := by
  let ew := core.convert.num.FromI128I64.from e
  let dw := core.convert.num.FromI128I64.from d
  have he : ew.val = e.val := core.convert.num.FromI128I64.from_val_eq e
  have hd : dw.val = d.val := core.convert.num.FromI128I64.from_val_eq d
  have heBound := e.hBounds
  change -(2 ^ 63 : ℤ) ≤ e.val ∧ e.val < 2 ^ 63 at heBound
  have hOne : (1#i128).val = 1 := rfl
  obtain ⟨a, ha, hav⟩ := checked (I128.add_spec (x := ew) (y := dw)
    (by rw [he, hd, I128.min_eq]; omega) (by rw [he, hd, I128.max_eq]; omega))
  rw [he, hd] at hav
  obtain ⟨D, hD, hDv⟩ := checked (I128.sub_spec (x := a) (y := 1#i128)
    (by rw [hav, hOne, I128.min_eq]; omega) (by rw [hav, hOne, I128.max_eq]; omega))
  obtain ⟨shift, hsh, hsv⟩ := checked (I128.sub_spec (x := 1#i128) (y := dw)
    (by rw [hOne, hd, I128.min_eq]; omega) (by rw [hOne, hd, I128.max_eq]; omega))
  rw [hav, hOne] at hDv
  rw [hOne, hd] at hsv
  exact ⟨a, D, shift, ha, hD, hsh, hDv, hsv, by rw [hDv]; omega⟩

#print axioms from_u64_value
#print axioms scaled_input_correct
#print axioms ln10_correct
#print axioms decade_arithmetic

end Feelite.ExpLogKernelInputs
