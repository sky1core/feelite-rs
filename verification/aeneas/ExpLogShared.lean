import ExpLogScalarKernels
import SampleRatioLeaves
import MeanGrouping

namespace Feelite.ExpLogShared

open Aeneas Aeneas.Std
open feelite_decnum
open DivisionCorePremises (mapOrModel)
open private extractedMapOr from DivisionCorePremises

private theorem index :
    extractedMapOr none = .ok 0#usize ∧
      ∀ i : Usize, i.val < Usize.max → extractedMapOr (some i) = mapOrModel (some i) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem align (a : SampleRatioLeaves.Arithmetic) :
    SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted := by
  refine ⟨a.shared.search, index, a.shared.multiply, ?_⟩
  intro s x xs hs
  obtain ⟨put, first, written⟩ := a.shared.firstMut s
  change core.slice.Slice.first_mut s = _ at first
  simp only [hs, List.head?_cons] at first written
  refine ⟨put, first, ?_⟩
  intro y
  rw [written y]
  simp [Slice.setAtNat, hs]

def MulCarryNonzero : Prop :=
  ∀ x y c w : U64, w.val ≠ 0 →
    ∃ lo hi, core.num.U64.carrying_mul_add x y c w = .ok (lo, hi) ∧
      lo.val + (2 ^ 64 : ℕ) * hi.val = x.val * y.val + c.val + w.val

theorem mulCarry (a : SampleRatioLeaves.Arithmetic) (nonzero : MulCarryNonzero) :
    MulCarryContract := by
  intro x y c w
  by_cases hz : w.val = 0
  · have heq : w = 0#u64 := UScalar.eq_of_val_eq hz
    subst w
    obtain ⟨lo, hi, run, value⟩ := a.shared.multiply x y c
    refine ⟨lo, hi, run, ?_⟩
    change lo.val + hi.val * (2 ^ 64 : ℕ) = x.val * y.val + c.val at value
    rw [Nat.mul_comm (2 ^ 64 : ℕ) hi.val]
    simpa only [show (0#u64).val = 0 from rfl, Nat.add_zero] using value
  · exact nonzero x y c w hz

theorem comparison (a : SampleRatioLeaves.Arithmetic) : SignedSumAccumulatorSpec.Comparison := by
  refine ⟨?_, a.orderingEq⟩
  intro x y hx hy len
  rw [SignedSumAccumulator.lexical _ _ len]
  exact a.iterCmp x y hx hy len

theorem premises (a : SampleRatioLeaves.Arithmetic)
    (isGe : TranscendentalIntervalKernelSpec.IsGe core.cmp.Ordering.is_ge)
    (nonzero : MulCarryNonzero) :
    ExpLogScalarKernels.Premises := by
  refine ⟨align a, comparison a, a.carry, a.borrow, a.shared.divide,
    NormalizeFromLeaves.padding a.shared.search a.shared.zeros, a.shared.absDiff,
    a.shared.fromU32, mulCarry a nonzero, isGe, ?_⟩
  intro scale
  refine ⟨UScalar.hcast .I32 scale, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have bound := U8.lt_succ_max scale
  change scale.val < 256 at bound
  change Int.bmod (scale.val : Int) (2 ^ 32) = _
  rw [Int.bmod_eq_of_le] <;> omega

theorem firstMut (a : SampleRatioLeaves.Arithmetic) :
    TranscendentalIntervalGuard.FirstMutEmpty core.slice.Slice.first_mut := by
  intro s hs
  obtain ⟨put, first, _⟩ := a.shared.firstMut s
  change core.slice.Slice.first_mut s = _ at first
  rw [hs] at first
  exact ⟨put, first⟩

open DivisionSpec (FixedExactDecimal coefficientValue exactValue)
open fixed_exp_log (decimal_exp decimal_log)

theorem expSame (a : SampleRatioLeaves.Arithmetic) (nonzero : MulCarryNonzero)
    (x y : FixedExactDecimal) (s : DecimalScale) (eq : exactValue x = exactValue y) :
    decimal_exp x s = decimal_exp y s :=
  ExpLogScalarKernels.expSame (align a) (comparison a) a.shared.divide (mulCarry a nonzero) (firstMut a)
    a.shared.absDiff x y s eq

theorem logSame (a : SampleRatioLeaves.Arithmetic) (digits : LogIntervalKernelSpec.Digits decimal_limb.Uint256.digits)
    (x y : FixedExactDecimal) (s : DecimalScale) (nz : coefficientValue x.coefficient ≠ 0)
    (hx : x.negative = false) (hy : y.negative = false) (eq : exactValue x = exactValue y) :
    decimal_log x s = decimal_log y s :=
  ExpLogScalarKernels.logSame (align a) digits x y s nz hx hy eq

end Feelite.ExpLogShared

#print axioms Feelite.ExpLogShared.align
#print axioms Feelite.ExpLogShared.mulCarry
#print axioms Feelite.ExpLogShared.premises
