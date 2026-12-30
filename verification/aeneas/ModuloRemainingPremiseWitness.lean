import ModuloExtractedWordProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.ModuloRemainingPremiseWitness
open Aeneas Aeneas.Std
open Feelite.DecimalModuloPremises
open Feelite.RadixCombineChecked (BorrowWord)
open private i128ToI64Model i128ToI64Model_satisfies trailingModel trailing_correct from DecimalModuloPremises

set_option linter.concreteInstances false

abbrev CarryFn := U64 → U64 → Bool → Result (U64 × Bool)

def MulCarryPremise (f : CarryingMulAddFn) : Prop :=
  ∀ x y c w : U64, ∃ lo hi, f x y c w = .ok (lo, hi) ∧
    lo.val + (2 ^ 64 : Nat) * hi.val = x.val * y.val + c.val + w.val

structure PremisesFor
    (carry : CarryingMulAddFn) (first : FirstMutFn) (cmp : IterCmpFn)
    (search : RPositionFn) (zeros : TrailingZerosFn) (sub : CarryFn)
    (toI64 : I128ToI64Fn) : Prop where
  carryHolds : MulCarryPremise carry
  firstHolds : FirstMutPremise first
  cmpHolds : IterCmpPremise cmp
  searchHolds : RPositionPremise search
  zerosHolds : TrailingZerosContract zeros
  subHolds : BorrowWord sub
  toI64Holds : I128ToI64Contract toI64

private def B : Nat := 2^64

private theorem B_pos : 0 < B := by decide

private def subModel (a b : U64) (c : Bool) : Result (U64 × Bool) :=
  let rhs := b.val + RadixCombineChecked.bit c
  if h : a.val < rhs then
    .ok (U64.ofNatCore (a.val + B - rhs) (by
      have hb : b.val < B := U64.lt_succ_max b
      change a.val + B - rhs < B
      omega), true)
  else
    .ok (U64.ofNatCore (a.val - rhs) (by
      have ha := U64.lt_succ_max a
      exact (Nat.sub_le ..).trans_lt ha), false)

private theorem subModelHolds : RadixCombineChecked.BorrowWord subModel := by
  intro a b c
  let rhs := b.val + RadixCombineChecked.bit c
  have ha : a.val < B := U64.lt_succ_max a
  have hb : b.val < B := U64.lt_succ_max b
  have hc : RadixCombineChecked.bit c ≤ 1 := by cases c <;> decide
  change ∃ r next, subModel a b c = .ok (r, next) ∧
    r.val + b.val + RadixCombineChecked.bit c = a.val + B * RadixCombineChecked.bit next
  by_cases h : a.val < rhs
  · let r := U64.ofNatCore (a.val + B - rhs) (by
        change a.val + B - rhs < B
        omega)
    refine ⟨r, true, ?_, ?_⟩
    · unfold subModel
      rw [dite_eq_left h]
    · rw [Nat.add_assoc]
      change a.val + B - rhs + rhs = a.val + B * RadixCombineChecked.bit true
      rw [show RadixCombineChecked.bit true = 1 from rfl, Nat.mul_one]
      apply Nat.sub_add_cancel
      dsimp [rhs]
      omega
  · let r := U64.ofNatCore (a.val - rhs) (by
        change a.val - rhs < B
        omega)
    refine ⟨r, false, ?_, ?_⟩
    · unfold subModel
      rw [dite_eq_right h]
    · rw [Nat.add_assoc]
      change a.val - rhs + rhs = a.val + B * RadixCombineChecked.bit false
      rw [show RadixCombineChecked.bit false = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      exact Nat.sub_add_cancel (by omega)

private theorem mulBound (x y c w : U64) :
    x.val*y.val + c.val + w.val < B * B := by
  have hx : x.val < B := U64.lt_succ_max x
  have hy : y.val < B := U64.lt_succ_max y
  have hc : c.val < B := U64.lt_succ_max c
  have hw : w.val < B := U64.lt_succ_max w
  have hm : x.val * y.val ≤ (B - 1) * (B - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold B at *
  norm_num at *
  omega

private def mulModel (x y c w : U64) : Result (U64 × U64) :=
  let n := x.val*y.val + c.val + w.val
  .ok (U64.ofNatCore (n % B) (Nat.mod_lt _ B_pos),
    U64.ofNatCore (n / B) ((Nat.div_lt_iff_lt_mul B_pos).mpr (mulBound x y c w)))

private theorem mulModelHolds (x y c w : U64) :
    ∃ lo hi, mulModel x y c w = .ok (lo,hi) ∧
      lo.val + B * hi.val = x.val*y.val + c.val + w.val :=
  ⟨_, _, rfl, Nat.mod_add_div ..⟩

abbrev ForActualFunctions :=
  PremisesFor feelite_decnum.core.num.U64.carrying_mul_add
    feelite_decnum.core.slice.Slice.first_mut extractedIterCmp extractedRPosition
    feelite_decnum.core.num.U64.trailing_zeros
    feelite_decnum.core.num.U64.borrowing_sub
    feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from

theorem preservesExactlyResidualFields :
    ForActualFunctions ↔ Feelite.ModuloExtractedWordProof.RemainingPremises := by
  constructor
  · intro p
    exact ⟨p.carryHolds, p.firstHolds, p.cmpHolds, p.searchHolds,
      p.zerosHolds, p.subHolds, p.toI64Holds⟩
  · intro p
    exact ⟨p.carry, p.firstMut, p.iterCmp, p.rPosition, p.zeros, p.sub, p.toI64⟩

theorem premisesJointlySatisfiable :
    ∃ (carry : CarryingMulAddFn) (first : FirstMutFn) (cmp : IterCmpFn)
      (search : RPositionFn) (zeros : TrailingZerosFn) (sub : CarryFn) (toI64 : I128ToI64Fn),
      PremisesFor carry first cmp search zeros sub toI64 := by
  exact ⟨mulModel, firstMutModel, iterCmpModel, rPositionModel,
    (fun w => .ok (trailingModel w)), subModel, i128ToI64Model,
    mulModelHolds, fun _ _ => ⟨_, rfl, by split <;> intros <;> rfl⟩, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ rest h => ⟨rest, h⟩,
    fun w => ⟨trailingModel w, rfl, trailing_correct w⟩,
    subModelHolds, i128ToI64Model_satisfies⟩

set_option pp.fullNames true

#print axioms preservesExactlyResidualFields
#print axioms premisesJointlySatisfiable
end Feelite.ModuloRemainingPremiseWitness
