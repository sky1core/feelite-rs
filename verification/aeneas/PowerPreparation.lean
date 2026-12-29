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
  position : IntegerProjectionPremises.RPositionPremise IntegerProjectionPremises.extractedRPosition
  multiply : ExactComparisonPremiseModels.IntrinsicPremise feelite.core.num.U64.carrying_mul_add
  first : ExactComparisonPremiseModels.FirstMutPremise.{0} feelite.core.slice.Slice.first_mut

theorem integer (c : Calls) : IntegerProjectionPremises.Contracts :=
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
    BoundaryPowerProof.holds (integer c) c.exponents⟩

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
