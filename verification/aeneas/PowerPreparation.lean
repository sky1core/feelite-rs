import BoundaryExponentProof
import BoundaryPowerProof
import RoundedPowerDriverProof
import CoreWorld.IntegerProjectionBoundedIntegerEndpoint
import CoreDivision
import CorePadding
import DecimalClassificationProved

namespace Feelite.PowerPreparation

open Aeneas Aeneas.Std
open BoundaryCallerPremises BoundaryCallerSpec BoundaryPowerSpec
open feelite.Feelite

structure Calls : Prop where
  exponents : ExponentContracts
  position : feelite.Feelite.IntegerProjectionPremises.RPositionPremise
    feelite.Feelite.IntegerProjectionPremises.extractedRPosition
  multiply : ExactComparisonPremiseModels.IntrinsicPremise feelite.core.num.U64.carrying_mul_add
  first : ExactComparisonPremiseModels.FirstMutPremise.{0} feelite.core.slice.Slice.first_mut
  scale : RoundedPowerExtracted.WidenFor feelite.I32.Insts.CoreConvertFromU8.from
  trailingZeros : DecimalQuantizationPremises.TrailingZerosContract feelite.core.num.U64.trailing_zeros
  storage : NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls

theorem Calls.library (c : Calls) : BoundaryFinalStatementTypes.PowerLibraryContracts :=
  ⟨c.scale, c.trailingZeros, DecimalClassificationProved.exactStoreContracts c.storage⟩

theorem integer (c : Calls) : feelite.Feelite.IntegerProjectionPremises.Contracts :=
  feelite.Feelite.IntegerProjectionMapOrDischarged.complete
    ⟨c.position, c.multiply, c.first, CoreDivision.integer⟩

def Inputs : Prop :=
  Calls →
  (∀ n, (RestatementView.IsNarrow n ∨ RestatementView.WideReads) →
    ExponentAt (feelite.eval.numeric.integer_power_exponent n)
      (BoundarySpec.value (RestatementView.stored n))) ∧
  PowerTarget feelite.eval.numeric.prepare_power

theorem prepare : Inputs :=
  fun c => ⟨BoundaryExponentProof.holds (integer c) c.exponents,
    BoundaryPowerProof.holds (integer c) c.exponents c.library⟩

def Final : Prop :=
  DecimalClassificationProved.Calls →
    FinishTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage

theorem classification_contracts : DecimalClassificationProved.Calls → PublicClassificationPremises.Contracts :=
  DecimalClassificationProved.contracts

theorem finish : Final :=
  fun digits => RoundedPowerDriver.finish_contract (classification_contracts digits)

end Feelite.PowerPreparation

#print axioms Feelite.PowerPreparation.prepare
#print axioms Feelite.PowerPreparation.finish
