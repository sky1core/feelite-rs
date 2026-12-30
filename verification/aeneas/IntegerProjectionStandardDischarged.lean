import IntegerProjectionIntegerParity
import IntegerProjectionBoundedIntegerEndpoint
import WordDivisionIntegerPowerContract
import WordDivisionTraversal

namespace Feelite.IntegerProjectionStandardDischarged
open Aeneas Aeneas.Std
open Feelite.IntegerProjectionPremises
open Feelite.IntegerProjectionSpec (operand)
open Feelite.ExactComparisonPremiseModels

structure RemainingPremises : Prop where
  rPositionHolds : RPositionPremise extractedRPosition
  intrinsicHolds : IntrinsicPremise feelite.core.num.U64.carrying_mul_add
  firstMutHolds : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut

theorem complete (p : RemainingPremises) : Feelite.IntegerProjectionMapOrDischarged.RemainingPremises :=
  ⟨p.rPositionHolds, p.intrinsicHolds,
    p.firstMutHolds, WordDivisionModel.integer_projection_of_correspondence WordDivisionTraversal.agrees⟩

theorem remaining_iff_mapOrDischarged :
    RemainingPremises ↔ Feelite.IntegerProjectionMapOrDischarged.RemainingPremises :=
  ⟨complete, fun p => ⟨p.rPositionHolds, p.intrinsicHolds,
    p.firstMutHolds⟩⟩

theorem fixedI64 (p : RemainingPremises) :
    Feelite.IntegerProjectionFinalStatementTypes.FixedI64Target (fun x => do
      let r ← operand x
      feelite_decnum.fixed_index.fixed_i64 r) :=
  Feelite.IntegerProjectionMapOrDischarged.fixedI64 (complete p)

theorem iterationEndpoint (p : RemainingPremises) :
    Feelite.IntegerProjectionFinalStatementTypes.IterationEndpointTarget (fun x => do
      let r ← operand x
      feelite_decnum.fixed_index.bounded_integer_endpoint r) :=
  Feelite.IntegerProjectionMapOrDischarged.iterationEndpoint (complete p)

#print axioms remaining_iff_mapOrDischarged
#print axioms fixedI64
#print axioms iterationEndpoint
end Feelite.IntegerProjectionStandardDischarged

namespace Feelite.IntegerProjectionMapOrDischarged

open Feelite.IntegerProjectionSpec (operand)
open Feelite.IntegerProjectionPremises (FirstPremise)

theorem integerParity (p : RemainingPremises)
    (first : FirstPremise feelite_decnum.core.slice.Slice.first) :
    Feelite.IntegerProjectionFinalStatementTypes.IntegerParityTarget (fun x => do
      let r ← operand x
      feelite_decnum.fixed_index.integer_parity r) :=
  Feelite.IntegerProjectionProofs.integerParity_holds (complete p) first

#print axioms integerParity

end Feelite.IntegerProjectionMapOrDischarged

namespace Feelite.IntegerProjectionStandardDischarged

open Feelite.IntegerProjectionSpec (operand)
open Feelite.IntegerProjectionPremises (FirstPremise)

theorem integerParity (p : RemainingPremises)
    (first : FirstPremise feelite_decnum.core.slice.Slice.first) :
    Feelite.IntegerProjectionFinalStatementTypes.IntegerParityTarget (fun x => do
      let r ← operand x
      feelite_decnum.fixed_index.integer_parity r) :=
  Feelite.IntegerProjectionMapOrDischarged.integerParity (complete p) first

#print axioms integerParity

end Feelite.IntegerProjectionStandardDischarged
