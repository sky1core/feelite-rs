import DecimalModuloAssembly
import DecimalModuloModularPower
import ModuloNormalize


theorem decimalModulo_holds : Feelite.DecimalModuloFinalStatementTypes.decimalModulo :=
  fun c => Feelite.DecimalModuloProof.targetOfRemainders c
    (Feelite.DecimalModuloProof.remainder_correct c) (Feelite.DecimalModuloProof.shifted_remainder_correct c)

theorem decimalModuloCohort_holds : Feelite.DecimalModuloFinalStatementTypes.decimalModuloCohort :=
  fun c => Feelite.DecimalModuloFinalStatementTypes.cohortTargetOfTarget _ (decimalModulo_holds c)

#check decimalModulo_holds
#check decimalModuloCohort_holds
#print axioms decimalModulo_holds
#print axioms decimalModuloCohort_holds

namespace Feelite.DecimalModuloMapOrDischarged
open Aeneas Aeneas.Std

open Feelite.DecimalModuloPremises

structure RemainingPremises : Prop where
  fromU32Holds : FromU32Premise feelite_decnum.I64.Insts.CoreConvertFromU32.from
  widenU32Holds : ∀ x, ∃ y, feelite_decnum.I128.Insts.CoreConvertFromU32.from x = .ok y ∧
    y.val = (x.val : Int)
  absDiffHolds : AbsDiffPremise feelite_decnum.core.num.I64.abs_diff
  toI64Holds : I128ToI64Contract feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  carryingMulAddHolds : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add
  firstMutHolds : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut
  refCmpHolds : RefCmpPremise (feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
  iterCmpHolds : IterCmpPremise extractedIterCmp
  rPositionHolds : RPositionPremise extractedRPosition
  padding : Feelite.DecimalPadding.RemovesZeros Feelite.DecimalModuloSpec.coefficientValue
    feelite_decnum.decimal_factors.Uint256.remove_decimal_padding
  combineHolds : CombinePremise feelite_decnum.radix_carry.combine_equal_width
  mulActiveHolds : MulActivePremise feelite_decnum.fixed_exact.normalized.mul_active
  trailingZerosHolds : TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros

theorem mapOrHolds : MapOrPremise extractedMapOr :=
  ⟨rfl, fun _ _ => rfl⟩

theorem complete (p : RemainingPremises) : Contracts :=
  { mapOrHolds := mapOrHolds
    fromU32Holds := p.fromU32Holds
    widenU32Holds := p.widenU32Holds
    absDiffHolds := p.absDiffHolds
    toI64Holds := p.toI64Holds
    carryingMulAddHolds := p.carryingMulAddHolds
    firstMutHolds := p.firstMutHolds
    refCmpHolds := p.refCmpHolds
    iterCmpHolds := p.iterCmpHolds
    rPositionHolds := p.rPositionHolds
    padding := p.padding
    combineHolds := p.combineHolds
    mulActiveHolds := p.mulActiveHolds
    normalize64Holds := Feelite.ModuloNormalize.normalize64Holds p.widenU32Holds p.toI64Holds
    normalize128Holds := Feelite.ModuloNormalize.normalize128Holds p.widenU32Holds p.trailingZerosHolds p.toI64Holds
    trailingZerosHolds := p.trailingZerosHolds
  }

theorem remaining_iff_contracts : RemainingPremises ↔ Contracts :=
  ⟨complete, fun c =>
    ⟨c.fromU32Holds,
      c.widenU32Holds,
      c.absDiffHolds,
      c.toI64Holds,
      c.carryingMulAddHolds,
      c.firstMutHolds,
      c.refCmpHolds,
      c.iterCmpHolds,
      c.rPositionHolds,
      c.padding,
      c.combineHolds,
      c.mulActiveHolds,
      c.trailingZerosHolds⟩⟩

theorem decimalModulo (p : RemainingPremises) :
    Feelite.DecimalModuloSpec.Target Feelite.DecimalModuloSpec.run :=
  decimalModulo_holds (complete p)

#print axioms decimalModulo

theorem decimalModuloCohort (p : RemainingPremises) :
    Feelite.DecimalModuloSpec.CohortTarget Feelite.DecimalModuloSpec.run :=
  decimalModuloCohort_holds (complete p)

#print axioms decimalModuloCohort

#print axioms mapOrHolds

end Feelite.DecimalModuloMapOrDischarged
