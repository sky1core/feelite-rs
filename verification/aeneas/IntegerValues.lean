import RestatementView
import IntegerValueCalls
import NumberConstructionProof

namespace Feelite.IntegerValues

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PublicClassificationSpecIndependent (signedValue Publishable allowed_publishable)

noncomputable section

def Returned (q : ℚ) (action : Result Value) : Prop :=
  ∃ n, action = .ok (.Number n) ∧ RestatementView.value (RestatementView.stored n).1 = q ∧
    (RestatementView.stored n).2 = .Ok () ∧ Publishable q

def Checks.signed : Prop :=
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ x : I64, Returned (x.val : ℚ) (core.convert.From.«from» Value.Insts.CoreConvertFromI64 x)

def Checks.count : Prop :=
  ∀ rows : Slice Value,
    Returned (rows.val.length : ℚ) (OperandCall.eval.builtin_list.count rows)

private theorem within (word : U64) : Publishable (word.val : ℚ) := by
  apply NumberInputs.small
  have h := UScalar.hBounds word
  simp only [UScalarTy.U64_numBits_eq] at h
  omega

private theorem value_eq (d : PublicClassificationSpecIndependent.Decimal) :
    RestatementView.value d = signedValue d := by
  have limbs (words : List U64) :
      PublicClassificationSpecIndependent.limbsValue words =
        words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 := by
    induction words with
    | nil => rfl
    | cons w ws ih => simp only [PublicClassificationSpecIndependent.limbsValue, List.foldr_cons, ih]
  unfold RestatementView.value signedValue PublicClassificationSpecIndependent.exactValue
    PublicClassificationSpecIndependent.valueOf PublicClassificationSpecIndependent.coefficientValue
    RestatementView.coefficientValue
  rw [limbs, mul_assoc]

theorem signed : Checks.signed := by
  intro absolute x
  obtain ⟨n, run, value, valid⟩ := NumberConstructionProof.integers_holds.1 absolute x
  have fits : Publishable (x.val : ℚ) := by
    obtain ⟨word, _, mag⟩ := absolute x
    have bound := within word
    rw [mag] at bound
    rcases le_total 0 x.val with h | h
    · rw [← Int.ofNat_natAbs_of_nonneg h, Int.cast_natCast]
      exact bound
    · rw [Int.eq_neg_natAbs_of_nonpos h, Int.cast_neg, Int.cast_natCast]
      exact (PublicClassificationSpecIndependent.publishable_neg _).2 bound
  refine ⟨n, ?_, (value_eq _).trans value, allowed_publishable _ _ fits valid, fits⟩
  simp only [Value.Insts.CoreConvertFromI64.from, run, Std.bind_ok]

theorem count : Checks.count := by
  intro rows
  have bound : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq, U64.max_eq]; decide
    · rw [h]
  have cast : (UScalar.cast .U64 (Slice.len rows)).val = rows.val.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq, Slice.len_val]
    rw [Slice.len_val]
    exact lt_of_le_of_lt (rows.property.trans bound) (by rw [U64.max_eq]; decide)
  let word := UScalar.cast .U64 (Slice.len rows)
  have fits := within word
  have parsed : NumberConstructionSpec.parsedValue
      (core.convert.num.FromU128U64.from word) 0#i32 false = (word.val : ℚ) := by
    simp [NumberConstructionSpec.parsedValue, PublicClassificationSpecIndependent.valueOf,
      core.convert.num.FromU128U64.from_val_eq, show (0#i32).val = 0 from rfl]
  obtain ⟨n, run, value, valid⟩ := NumberConstructionProof.parsed_holds
    (core.convert.num.FromU128U64.from word) 0#i32 false (parsed ▸ fits)
  rw [parsed] at value valid
  change word.val = rows.val.length at cast
  rw [cast] at value valid fits
  refine ⟨n, ?_, (value_eq _).trans value, allowed_publishable _ _ fits valid, fits⟩
  simp only [OperandCall.eval.builtin_list.count, feelite.number.Number.from_u64, lift, Std.bind_ok]
  change Std.bind (feelite.number.Number.from_parsed_literal
    (core.convert.num.FromU128U64.from word) 0#i32 false) _ = _
  rw [run, Std.bind_ok]

end
end Feelite.IntegerValues

#print axioms Feelite.IntegerValues.signed
#print axioms Feelite.IntegerValues.count
