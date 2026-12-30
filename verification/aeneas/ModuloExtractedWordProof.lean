import FixedDecimalModuloProof
import ModuloPadding
import ModuloNormalize
import ExactCombineModular
import ActiveLimbMultiplyOuter

namespace Feelite.ModuloExtractedWordProof
open Aeneas Aeneas.Std
open Feelite.DecimalModuloPremises
open Feelite.RadixCombineChecked (BorrowWord subtractDerived)

theorem multiplyDerived (mac : feelite_decnum.MulCarryContract) :
    MulActivePremise feelite_decnum.fixed_exact.normalized.mul_active := by
  intro a b out ha hb hzero
  have hlen : out.val.length = 8 := by simp [hzero]
  have hz : ∀ w ∈ out.val, w.val = 0 := by
    intro w hw
    rw [hzero, List.mem_replicate] at hw
    rw [hw.2]
    rfl
  have ha4 := ha.1
  have hb4 := hb.1
  obtain ⟨product, hrun, hsize, hnumber⟩ :=
    feelite_decnum.mulActiveExact mac a b out (by omega) hz
  exact ⟨product, hrun, hsize.trans hlen, hnumber⟩

private theorem actualFromU32 :
    ∀ x, ∃ y, feelite_decnum.I64.Insts.CoreConvertFromU32.from x = .ok y ∧ y.val = (x.val : Int) := by
  intro x
  refine ⟨UScalar.hcast .I64 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U32.lt_succ_max x
  change x.val < 4294967296 at h
  change Int.bmod (x.val : Int) (2^64) = _
  rw [Int.bmod_eq_of_le] <;> omega

private theorem unsignedSubtract (a b : I64) (h : b.val ≤ a.val) :
    (U64.wrapping_sub (IScalar.hcast .U64 a) (IScalar.hcast .U64 b)).val =
      (a.val - b.val).natAbs := by
  have ha0 : -(2^63 : Int) ≤ a.val := by scalar_tac
  have ha1 : a.val < (2^63 : Int) := by scalar_tac
  have hb0 : -(2^63 : Int) ≤ b.val := by scalar_tac
  have hb1 : b.val < (2^63 : Int) := by scalar_tac
  rw [U64.wrapping_sub_val_eq, IScalar.hcast_val_eq, IScalar.hcast_val_eq, UScalar.size_U64_eq]
  change ((a.val % (2^64 : Int)).toNat +
    (2^64 - (b.val % (2^64 : Int)).toNat)) % 2^64 = (a.val - b.val).natAbs
  omega

theorem actualAbsDiff :
    ∀ a b, ∃ d, feelite_decnum.core.num.I64.abs_diff a b = .ok d ∧
      d.val = (a.val - b.val).natAbs := by
  intro a b
  simp only [feelite_decnum.core.num.I64.abs_diff]
  split
  · rename_i h
    refine ⟨U64.wrapping_sub (IScalar.hcast .U64 b) (IScalar.hcast .U64 a), by simp [Aeneas.Std.lift], ?_⟩
    rw [unsignedSubtract b a (by scalar_tac)]
    omega
  · rename_i h
    refine ⟨U64.wrapping_sub (IScalar.hcast .U64 a) (IScalar.hcast .U64 b), by simp [Aeneas.Std.lift], ?_⟩
    exact unsignedSubtract a b (by scalar_tac)

theorem actualRefCmp : RefCmpPremise
    (feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp Aeneas.Std.core.cmp.OrdU64) := by
  intro a b
  rfl

structure RemainingPremises : Prop where
  carry : feelite_decnum.MulCarryContract
  firstMut : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut
  iterCmp : IterCmpPremise extractedIterCmp
  rPosition : RPositionPremise extractedRPosition
  zeros : TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros
  sub : BorrowWord feelite_decnum.core.num.U64.borrowing_sub
  toI64 : I128ToI64Contract feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from

private theorem contracts (p : RemainingPremises) : Contracts := by
  refine {
    fromU32Holds := actualFromU32
    widenU32Holds := ModuloPadding.widen
    absDiffHolds := actualAbsDiff
    toI64Holds := p.toI64
    carryingMulAddHolds := ?_
    firstMutHolds := p.firstMut
    refCmpHolds := actualRefCmp
    iterCmpHolds := p.iterCmp
    mapOrHolds := Feelite.DecimalModuloMapOrDischarged.mapOrHolds
    rPositionHolds := p.rPosition
    padding := ModuloPadding.padding p.zeros ModuloWords.separate ModuloWords.inPlace p.rPosition
    combineHolds := subtractDerived p.sub
    mulActiveHolds := multiplyDerived p.carry
    normalize64Holds := ModuloNormalize.normalize64Holds ModuloPadding.widen p.toI64
    normalize128Holds := ModuloNormalize.normalize128Holds ModuloPadding.widen p.zeros p.toI64
    trailingZerosHolds := p.zeros
  }
  intro x y c
  obtain ⟨lo, hi, run, value⟩ := p.carry x y c 0#u64
  exact ⟨lo, hi, run, by simpa [radix, Nat.mul_comm] using value⟩

theorem modulo (p : RemainingPremises) : Feelite.DecimalModuloSpec.Target Feelite.DecimalModuloSpec.run :=
  decimalModulo_holds (contracts p)

theorem cohort (p : RemainingPremises) : Feelite.DecimalModuloSpec.CohortTarget Feelite.DecimalModuloSpec.run :=
  decimalModuloCohort_holds (contracts p)

set_option pp.fullNames true

#print axioms actualFromU32
#print axioms actualAbsDiff
#print axioms actualRefCmp
#print axioms Feelite.RadixCombineChecked.combineDerived
#print axioms subtractDerived
#print axioms multiplyDerived
#print axioms modulo
#print axioms cohort
end Feelite.ModuloExtractedWordProof
