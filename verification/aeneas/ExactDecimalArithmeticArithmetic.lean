import ExactDecimalArithmeticWordOperations
import ExactDecimalArithmeticGap

namespace Feelite.ExactDecimalArithmeticProof

open Aeneas Aeneas.Std Result
open ExactDecimalArithmeticPremises ExactDecimalArithmeticSpec
open feelite_decnum
open fixed_exact.normalized

def Computes (run : Result RawResult) (q : ℚ) : Prop :=
  ∃ r, run = .ok r ∧ Correct q (resultView r) ∧ WidthCanonical r

def value (a : Uint256) (e : Int) (neg : Bool) : ℚ :=
  decimalValue (signed (coefficientValue a) neg) e

theorem zero_value (a : Uint256) (e : Int) (neg : Bool) (h : coefficientValue a = 0) :
    value a e neg = 0 := by
  simp [value, signed, h, decimalValue]

theorem negate_value (a : Uint256) (e : Int) (neg : Bool) :
    value a e (!neg) = -value a e neg := by
  cases neg <;> simp [value, decimalValue, signed]

theorem signed_natAbs (n : Nat) (neg : Bool) : (signed n neg).natAbs = n := by
  cases neg <;> simp [signed]

theorem shift_value (a : Nat) (e : Int) (neg : Bool) (places : Nat) :
    decimalValue (signed (a * 10 ^ places) neg) e =
      decimalValue (signed a neg) (e + (places : Int)) := by
  have hn : (10 : ℚ) ≠ 0 := by decide
  cases neg <;> simp [decimalValue, signed, zpow_add₀ hn] <;> ring

theorem zero_correct :
    Computes (.ok (.Ok ExactDecimal.ZERO)) 0 := by
  with_unfolding_all change Computes (.ok (.Ok (.Narrow ⟨0#u128, 0#i64, false⟩))) 0
  let z := toFixed (.Narrow ⟨0#u128, 0#i64, false⟩)
  have hz : coefficientValue z.coefficient = 0 := rfl
  exact ⟨_, rfl, ⟨zero_value z.coefficient 0 false hz,
    ⟨fun _ => ⟨rfl, rfl⟩, fun hn => (hn hz).elim⟩⟩, trivial⟩

theorem widened (e : I64) : (core.convert.num.FromI128I64.from e).val = e.val :=
  core.convert.num.FromI128I64.from_val_eq e

theorem multiply_correct (c : Contracts) (a b : ExactDecimalRef) (e : I128)
    (ha : ActivePrefix a.coefficient) (hb : ActivePrefix b.coefficient)
    (he : e.val = a.exponent.val + b.exponent.val) :
    Computes (product ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace a b e)
      (decimalValue (signed (wordsValue a.coefficient.val) a.negative) a.exponent.val *
        decimalValue (signed (wordsValue b.coefficient.val) b.negative) b.exponent.val) := by
  obtain ⟨w, hw, hp⟩ := product_correct c a.coefficient b.coefficient ha hb
  have al := a.exponent.hBounds
  have bl := b.exponent.hBounds
  have range : -(2 ^ 64 : Int) ≤ e.val ∧ e.val ≤ 2 ^ 64 := by rw [he]; scalar_tac
  obtain ⟨r, hr, hc, width⟩ := normalize_correct c w e (a.negative != b.negative) range.1 range.2
  refine ⟨r, ?_, ?_, width⟩
  · unfold product
    change Std.bind (ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.product
      a.coefficient b.coefficient) _ = _
    rw [hw, Std.bind_ok]
    exact hr
  · rw [hp, he] at hc
    convert hc using 2
    have hn : (10 : ℚ) ≠ 0 := by decide
    cases a.negative <;> cases b.negative <;>
      simp [ signed, decimalValue, zpow_add₀ hn] <;> ring

end Feelite.ExactDecimalArithmeticProof
