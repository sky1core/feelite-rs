import SumGroupsSpec
import DivisionNormalize

namespace Feelite.SumGroups

open SumGroupsSpec
open Aeneas Aeneas.Std
open DivisionSpec (coefficientValue decimalValue exactValue)
open DivisionProof (checked decimalValue_eq is_zero_correct wordsValue_injective)
open feelite_decnum

private theorem padding_preserves_value (original reduced count : Nat) (exponent : Int)
    (negative : Bool) (h : original = reduced * 10 ^ count) :
    decimalValue (if negative then -(reduced : Int) else reduced) (exponent + count) =
      decimalValue (if negative then -(original : Int) else original) exponent := by
  rw [decimalValue_eq, decimalValue_eq, h, zpow_add₀ (by decide : (10 : ℚ) ≠ 0),
    zpow_natCast]
  cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> ring

theorem padding : PaddingStatement := by
  rintro ⟨hpad, hdiff, hcast⟩ x
  let ceiling := core.num.I64.MAX
  obtain ⟨gap, hgapCall, hgap⟩ := hdiff ceiling x.exponent
  obtain ⟨q, removed, hremove, hle, _, hvalue, hcountZero, hmod⟩ := hpad x.coefficient gap
  obtain ⟨increment, hfrom, hinc⟩ := hcast removed
  have hmax : ceiling.val = I64.max := by
    rw [I64.max_eq]
    simp only [ceiling, core.num.I64.MAX, IScalar.ofInt, IScalar.ofInt_val_eq]
    rfl
  have hx : I64.min ≤ x.exponent.val ∧ x.exponent.val ≤ I64.max := by
    simpa only [IScalar.rMin_eq_min, IScalar.rMax_eq_max,
      IScalar.min_IScalarTy_I64_eq, IScalar.max_IScalarTy_I64_eq] using x.exponent.hrBounds
  have hgapInt : (gap.val : Int) = ceiling.val - x.exponent.val :=
    (congrArg Int.ofNat hgap).trans (Int.natAbs_of_nonneg (by omega))
  obtain ⟨e, hadd, he⟩ := checked (I64.add_spec (x := x.exponent) (y := increment)
    (by omega) (by omega))
  let y : Decimal := { x with coefficient := q, exponent := e }
  refine ⟨y, ?_, is_zero_correct q, ?_, rfl, ?_, ?_⟩
  · unfold fixed_exact.normalized.FixedExactDecimal.without_padding
    rw [hgapCall, Std.bind_ok, hremove, Std.bind_ok]
    change Std.bind (I64.Insts.CoreConvertFromU32.from removed) (fun delta =>
      Std.bind (x.exponent + delta) (fun resultExponent =>
        .ok { x with coefficient := q, exponent := resultExponent })) = .ok y
    rw [hfrom, Std.bind_ok, hadd, Std.bind_ok]
  · change decimalValue (if x.negative then -(coefficientValue q : Int) else coefficientValue q)
      e.val = exactValue x
    rw [he, hinc]
    exact padding_preserves_value _ _ _ _ _ hvalue
  · intro hz
    have zeroCount := hcountZero hz
    have sameCoefficient : q = x.coefficient := by
      apply Aeneas.Std.Array.ext
      apply wordsValue_injective (q.property.trans x.coefficient.property.symm)
      change coefficientValue q = coefficientValue x.coefficient
      simpa [zeroCount] using hvalue.symm
    have sameExponent : e = x.exponent := by
      apply (IScalar.eq_equiv ..).2
      omega
    change { x with coefficient := q, exponent := e } = x
    rw [sameCoefficient, sameExponent]
  · intro nonzero
    refine ⟨?_, ?_⟩
    · intro zero
      change coefficientValue q = 0 at zero
      apply nonzero
      change coefficientValue x.coefficient = 0
      rw [hvalue, zero, Nat.zero_mul]
    · intro hbelow
      change e.val < I64.max at hbelow
      exact hmod nonzero (by omega)

end Feelite.SumGroups
