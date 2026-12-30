import TranscendentalCalls
import ExpLogExactness

namespace Feelite.TranscendentalCaller

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal exactValue decimalValue coefficientValue)
open feelite_decnum
open private positive from ExpLogExactness

abbrev ThenSome := ∀ (b : Bool) (v : FixedExactDecimal),
  core.bool.Bool.then_some b v = .ok (if b then some v else none)

theorem positive_iff (x : FixedExactDecimal) :
    0 < exactValue x ↔ coefficientValue x.coefficient ≠ 0 ∧ x.negative = false := by
  constructor
  · intro pos
    have ne : coefficientValue x.coefficient ≠ 0 := by
      intro zero
      simp [exactValue, decimalValue, zero] at pos
    refine ⟨ne, ?_⟩
    cases sign : x.negative with
    | false => rfl
    | true =>
      have h := Nat.pos_of_ne_zero ne
      simp [exactValue, decimalValue, sign, ne] at pos
      have hi : (0 : ℚ) < coefficientValue x.coefficient * (10 : ℚ) ^ x.exponent.val := by
        positivity
      linarith
  · rintro ⟨nz, s⟩
    exact positive x nz s

theorem log_guard (choose : ThenSome) (x : FixedExactDecimal) :
    TransCall.feelite_decnum.positive_decimal.PositiveDecimal.new x =
      .ok (if 0 < exactValue x then some x else none) := by
  cases s : x.negative <;> simp [TransCall.feelite_decnum.positive_decimal.PositiveDecimal.new,
    positive_iff, s, DivisionProof.is_zero_correct, choose, Std.bind_ok]

theorem sqrt_guard (choose : ThenSome) (x : FixedExactDecimal) (neg : exactValue x < 0) :
    fixed_sqrt.NonnegativeRadicand.new x = .ok none := by
  have ne : coefficientValue x.coefficient ≠ 0 := by
    intro zero
    simp [exactValue, decimalValue, zero] at neg
  have sign : x.negative = true := by
    cases s : x.negative with
    | true => rfl
    | false => exact absurd (positive x ne s) (not_lt.mpr neg.le)
  simp [fixed_sqrt.NonnegativeRadicand.new, DivisionProof.is_zero_correct, sign, ne, choose, Std.bind_ok]

end Feelite.TranscendentalCaller

#print axioms Feelite.TranscendentalCaller.positive_iff
#print axioms Feelite.TranscendentalCaller.log_guard
#print axioms Feelite.TranscendentalCaller.sqrt_guard
