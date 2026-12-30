import DivisionWordProofs

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionSpec
open feelite_decnum feelite_decnum.fixed_division

def signedCoefficient (magnitude : Nat) (negative : Bool) : Int :=
  if negative then -(magnitude : Int) else (magnitude : Int)

def ExponentInNormalizeDomain (e : Int) : Prop :=
  -(2 ^ 64 + 512 : Int) ≤ e ∧ e ≤ 2 ^ 64 + 512

def normalizationValue (n : Uint256) (e : I128) (negative : Bool) : ℚ :=
  decimalValue (signedCoefficient (coefficientValue n) negative) e.val

theorem decimalValue_eq (m e : Int) :
    decimalValue m e = (m : ℚ) * (10 : ℚ) ^ e := by
  by_cases h : m = 0 <;> simp [decimalValue, h]

theorem exactValue_zero_iff (x : FixedExactDecimal) :
    exactValue x = 0 ↔ coefficientValue x.coefficient = 0 := by
  unfold exactValue
  rw [decimalValue_eq, mul_eq_zero]
  have h : (10 : ℚ) ^ x.exponent.val ≠ 0 := zpow_ne_zero _ (by decide)
  cases x.negative <;> simp [h]

theorem stored_iff_fits (value : ℚ) : (∃ stored, exactValue stored = value) ↔ FitsStorage value := by
  constructor
  · rintro ⟨stored, rfl⟩
    refine ⟨signedCoefficient (coefficientValue stored.coefficient) stored.negative,
      stored.exponent.val, ?_, stored.exponent.hBounds, rfl⟩
    have h := coefficientValue_lt stored.coefficient
    cases stored.negative <;> simpa [capacity, signedCoefficient] using h
  · rintro ⟨m, e, hm, he, rfl⟩
    unfold FitsI64 at he
    let out : FixedExactDecimal :=
      ⟨encode256 m.natAbs, I64.ofIntCore e he, decide (m < 0)⟩
    have hval : signedCoefficient m.natAbs (decide (m < 0)) = m := by
      unfold signedCoefficient
      by_cases h : m < 0
      · simp only [h, decide_true, ite_true]
        have ha := Int.natAbs_of_nonneg (a := -m) (by omega)
        rw [Int.natAbs_neg] at ha
        omega
      · simpa [h] using Int.natAbs_of_nonneg (a := m) (by omega)
    refine ⟨out, ?_⟩
    change decimalValue (signedCoefficient (coefficientValue (encode256 m.natAbs))
      (decide (m < 0))) (I64.ofIntCore e he).val = _
    rw [coefficientValue_encode256 hm, I64.ofInt_val_eq, hval]

def ResultForValue (value : ℚ) : DivisionResult → Prop
  | .Ok stored => exactValue stored = value
  | .Err .Unrepresentable => ¬ FitsStorage value
  | _ => False

theorem result_correct (c : Contracts) (n : Uint256) (e : I128) (negative : Bool)
    (h : ExponentInNormalizeDomain e.val) :
    ∃ r, wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
        n e negative = .ok r ∧
      ResultForValue (normalizationValue n e negative) (resultView r) := by
  obtain ⟨r, hr, observation⟩ := c.2.normalize.valueOrUnrepresentable n e negative h
  change fixed_exact.normalized.normalize
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative = .ok r at hr
  unfold wide.result
  rw [hr, Std.bind_ok]
  cases r with
  | Ok stored => exact ⟨.Ok stored, rfl, observation.1⟩
  | Err err =>
    cases err
    refine ⟨.Err .Unrepresentable, ?_, fun fits => observation ((stored_iff_fits _).2 fits)⟩
    simp only [core.result.Result.map_err,
      wide.result.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorCompactDivisionError.call_once,
      Std.bind_tc_ok]

theorem result_cohort (c : Contracts) {n n' : Uint256} {e e' : I128} {b b' : Bool}
    (h : ExponentInNormalizeDomain e.val) (h' : ExponentInNormalizeDomain e'.val)
    (eq : normalizationValue n e b = normalizationValue n' e' b') :
    wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n e b =
      wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n' e' b' := by
  obtain ⟨r, hr, _⟩ := c.2.normalize.valueOrUnrepresentable n e b h
  obtain ⟨r', hr', _⟩ := c.2.normalize.valueOrUnrepresentable n' e' b' h'
  have equal := c.2.normalize.result_eq_of_value_eq h h' eq hr hr'
  change fixed_exact.normalized.normalize
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e b = .ok r at hr
  change fixed_exact.normalized.normalize
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n' e' b' = .ok r' at hr'
  unfold wide.result
  rw [hr, hr', equal]

end Feelite.DivisionProof
