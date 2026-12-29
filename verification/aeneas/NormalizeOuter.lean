import TrailingZeroKernel
import DivisionNormalize

namespace Feelite.DecimalNormalization
open Aeneas Aeneas.Std
open Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec

def MaxExponent : Int := 2^63 - 1

/-- `i64::MAX - e` fits `i128`. -/
def DistanceFits (e : Int) : Prop := MaxExponent - (2 ^ 127 - 1) ≤ e

def stateValue (w : Slice U64) (e : I128) (sign : Bool) : ℚ :=
  decimalValue (signedCoefficient (wordsValue w.val) sign) e.val

/-- An exponent domain preserved by removal of decimal zeros. -/
structure ExponentDomain (D : Int → Prop) : Prop where
  floor : ∀ e, D e → DistanceFits e
  rise : ∀ e e', D e → e ≤ e' → e' ≤ MaxExponent → D e'

theorem normalizeDomain : ExponentDomain ExponentInNormalizeDomain := by
  constructor
  · intro e h
    unfold ExponentInNormalizeDomain DistanceFits MaxExponent at *
    omega
  · intro e e' h lo hi
    unfold ExponentInNormalizeDomain MaxExponent at *
    omega

theorem distanceDomain : ExponentDomain DistanceFits :=
  ⟨fun _ h => h, fun _ _ h lo _ => le_trans h lo⟩

theorem scale_value_by_removal {n q p : Nat} (e : Int) (sign : Bool)
    (h : n = q * 10 ^ p) :
    decimalValue (signedCoefficient n sign) e =
      decimalValue (signedCoefficient q sign) (e + p) := by
  rw [decimalValue_eq, decimalValue_eq, zpow_add₀ (by decide : (10 : ℚ) ≠ 0), h]
  cases sign <;> simp [signedCoefficient, zpow_natCast] <;> ring

#print axioms scale_value_by_removal
end Feelite.DecimalNormalization
