import NormalizeStorage
import TrailingZeroPadding

namespace Feelite.DecimalNormalization
set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]
open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec
open DecimalNormalizeExtract.fixed_exact.normalized

def I128ToI64Contract : Prop :=
  ∀ e : I128,
    (FitsI64 e.val →
      ∃ x, DecimalNormalizeExtract.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Ok x) ∧
        x.val = e.val) ∧
    (¬ FitsI64 e.val →
      ∃ err, DecimalNormalizeExtract.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Err err))

def I128ToU64Contract : Prop :=
  ∀ e : I128, 0 ≤ e.val → e.val < 2^64 →
    ∃ x, DecimalNormalizeExtract.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Ok x) ∧
      (x.val : Int) = e.val

def I128ToU64Refusal : Prop :=
  ∀ e : I128, 2 ^ 64 ≤ e.val →
    ∃ err, DecimalNormalizeExtract.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Err err)

def ScaleModelContract : Prop :=
  ∀ (c : feelite_decnum.Uint256) (n : U64), ∃ (out : feelite_decnum.Uint256) (fits : Bool),
    DecimalNormalizeExtract.decimal_limb.Uint256.scale c n = .ok (out, fits) ∧
    (fits = true ↔ coefficientValue c * 10 ^ n.val < 2 ^ 256) ∧
    (fits = true → coefficientValue out = coefficientValue c * 10 ^ n.val)

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem nonzero_signed_no_ten {n : Nat} (sign : Bool) (reduced : n % 10 ≠ 0) :
    ¬ (10 : Int) ∣ signedCoefficient n sign := by
  intro hd
  have nd : (10 : Nat) ∣ n := by
    cases sign with
    | false => exact_mod_cast (show (10 : Int) ∣ (n : Int) from hd)
    | true =>
      have hn : (10 : Int) ∣ -(n : Int) := hd
      have hp : (10 : Int) ∣ (n : Int) := by simpa using hn
      exact_mod_cast hp
  exact reduced (Nat.mod_eq_zero_of_dvd nd)

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem canonical_nonzero (c : feelite_decnum.Uint256) (e : I64) (negative : Bool)
    (nonzero : coefficientValue c ≠ 0)
    (reduced_or_cap : coefficientValue c % 10 ≠ 0 ∨ e.val = MaxExponent) :
    Canonical ⟨c,e,negative⟩ := by
  constructor
  · change coefficientValue c = 0 → _
    exact fun h => (nonzero h).elim
  · intro _ below
    rcases reduced_or_cap with reduced | cap
    · exact fun div => reduced (Nat.mod_eq_zero_of_dvd div)
    · exact (below cap).elim

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem storedExponentVal : (core.num.I64.MAX : I64).val = MaxExponent := by
  unfold core.num.I64.MAX
  rw [IScalar.ofInt_val_eq]
  decide +kernel

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem extracted_from_parts_nonzero (c : feelite_decnum.Uint256) (e : I64) (sign : Bool)
    (nz : coefficientValue c ≠ 0) :
    feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts c e sign = .ok ⟨c,e,sign⟩ := by
  have hz : feelite_decnum.Uint256.is_zero c = .ok false := by
    rw [is_zero_correct]
    simp [nz]
  simp only [feelite_decnum.fixed_exact.normalized.FixedExactDecimal.from_parts, hz,
    Std.bind_ok, Bool.false_eq_true, ite_false]

#print axioms coefficient_copy_value
#print axioms canonical_nonzero
#print axioms extracted_from_parts_nonzero
end Feelite.DecimalNormalization
