import ExpLogScalarPremises
import ExpLogKernelPremiseModel
import DivisionPremiseWitness

namespace Feelite.ExpLogScalarPremiseModel

open Aeneas Aeneas.Std
open ExpLogScalarKernels (Premises ExpPremises LogPremises)
open RadixCombineChecked (CarryWord BorrowWord)
open TranscendentalIntervalKernelSpec (DivideWord IsGe)
open TranscendentalIntervalGuard (FirstMutEmpty)
open LogIntervalKernelSpec (Digits UnsignedAbs)
open TranscendentalIntervalKernelModel (IteratorCompare WordCompare)
open DivisionCorePremises (DivWordFn radix)
open feelite_decnum
open private extractedRPosition extractedMapOr from DivisionCorePremises
open private addModel subModel addModelHolds subModelHolds from DivisionPremiseWitness
open private sharedWordOrder extractedIteratorCompare from TranscendentalIntervalKernelModel

abbrev CarryFn := U64 → U64 → Bool → Result (U64 × Bool)
abbrev MulCarryFn := U64 → U64 → U64 → U64 → Result (U64 × U64)

def MulCarryFor (f : MulCarryFn) : Prop :=
  ∀ x y c w : U64, ∃ lo hi, f x y c w = .ok (lo, hi) ∧
    lo.val + (2 ^ 64 : Nat) * hi.val = x.val * y.val + c.val + w.val

structure PremisesFor (search : AggregateDecimalDownshiftSpec.Search) (index : AggregateDecimalDownshiftSpec.Index)
    (iterCmp : IteratorCompare) (wordCmp : WordCompare)
    (orderEq : Ordering → Ordering → Result Bool)
    (carryWords borrowWords : CarryFn) (divideWords : DivWordFn)
    (removePadding : DecimalPadding.RemoveFn) (mulCarryWords : MulCarryFn)
    (orderingIsGe : Ordering → Result Bool)
    (first : Slice U64 → Result (Option U64 × (Option U64 → Slice U64)))
    (absDiff : I64 → I64 → Result U64) (fromU32 : U32 → Result I64)
    (fromU8 : U8 → Result I32) (countDigits : Uint256 → Result I64)
    (unsignedAbsI128 : I128 → Result U128) : Prop where
  align : SumDecimalAlignmentSpec.ContractsFor ⟨search, index, mulCarryWords, first⟩
  comparison : SignedSumAccumulatorSpec.ComparisonFor (iterCmp (sharedWordOrder wordCmp)) orderEq
  carry : CarryWord carryWords
  borrow : BorrowWord borrowWords
  divideWord : DivideWord divideWords
  padding : DecimalPadding.RemovesZeros DivisionSpec.coefficientValue removePadding
  absDiff : ∀ x y : I64, ∃ z, absDiff x y = .ok z ∧ z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, fromU32 x = .ok z ∧ z.val = (x.val : ℤ)
  mulCarry : MulCarryFor mulCarryWords
  isGe : IsGe orderingIsGe
  firstMut : FirstMutEmpty first
  scaleOf : ∀ x : U8, ∃ y, fromU8 x = .ok y ∧ y.val = (x.val : ℤ)
  digits : Digits countDigits
  unsignedAbs : UnsignedAbs unsignedAbsI128

theorem premises_iff : (ExpPremises ∧ LogPremises) ↔
    PremisesFor extractedRPosition extractedMapOr extractedIteratorCompare
      (Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq core.num.U64.carrying_add
      core.num.U64.borrowing_sub div_word.div_word_in_place decimal_factors.Uint256.remove_decimal_padding
      core.num.U64.carrying_mul_add
      core.cmp.Ordering.is_ge core.slice.Slice.first_mut
      core.num.I64.abs_diff I64.Insts.CoreConvertFromU32.from
      I32.Insts.CoreConvertFromU8.from decimal_limb.Uint256.digits core.num.I128.unsigned_abs := by
  constructor
  · rintro ⟨exp, log⟩
    exact ⟨exp.align, exp.comparison, exp.carry, exp.borrow, exp.divideWord, exp.padding,
      exp.absDiff, exp.fromU32, exp.mulCarry, exp.isGe, exp.firstMut, exp.scaleOf, log.digits,
      log.unsignedAbs⟩
  · intro p
    have common : Premises :=
      ⟨p.align, p.comparison, p.carry, p.borrow, p.divideWord, p.padding, p.absDiff,
        p.fromU32, p.mulCarry, p.isGe, p.scaleOf⟩
    exact ⟨⟨common, p.firstMut⟩, ⟨common, p.digits, p.unsignedAbs⟩⟩

private def B : Nat := 2^64

private theorem B_pos : 0 < B := by decide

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

/-- A joint model of all premises, not a proof of the extracted providers. -/
theorem premisesJointlySatisfiable :
    ∃ search index iterCmp wordCmp orderEq carryWords borrowWords divideWords removePadding mulCarryWords
      orderingIsGe first absDiff fromU32 fromU8 countDigits unsignedAbsI128,
      PremisesFor search index iterCmp wordCmp orderEq carryWords borrowWords divideWords removePadding
        mulCarryWords orderingIsGe first absDiff fromU32 fromU8 countDigits unsignedAbsI128 := by
  obtain ⟨search, index, iterCmp, wordCmp, orderEq, _, divideWords, removePadding, _, _,
    orderingIsGe, first, absDiff, fromU32, fromU8, countDigits, unsignedAbsI128, p⟩ :=
    ExpLogKernelPremiseModel.satisfiable
  refine ⟨search, index, iterCmp, wordCmp, orderEq, addModel, subModel, divideWords, removePadding, mulModel,
    orderingIsGe, first, absDiff, fromU32, fromU8, countDigits, unsignedAbsI128,
    ⟨?_, p.comparison, addModelHolds, subModelHolds, p.divideWord, p.padding, p.absDiff,
      p.fromU32, mulModelHolds, p.isGe, p.firstMut, p.scaleOf, p.digits, p.unsignedAbs⟩⟩
  refine ⟨p.align.rPosition, p.align.mapOr, ?_, p.align.first⟩
  intro a b c
  obtain ⟨lo, hi, run, hval⟩ := mulModelHolds a b c 0#u64
  refine ⟨lo, hi, run, ?_⟩
  simpa only [B, radix, show (0#u64).val = 0 from rfl, Nat.add_zero, Nat.mul_comm] using hval

set_option pp.fullNames true
#print axioms premises_iff
#print axioms premisesJointlySatisfiable

end Feelite.ExpLogScalarPremiseModel
