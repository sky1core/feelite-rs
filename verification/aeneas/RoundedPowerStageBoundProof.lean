import RoundedPowerDriverSpec
import RoundedPowerStageBoundArithmetic
import RoundedPowerStageBoundDigits

namespace Feelite.RoundedPowerStageBoundProof

open Aeneas Aeneas.Std Result
open Feelite.RoundedPowerDriver (StageBound width)
open Feelite.RoundedPowerStageBoundDigits
open Feelite.RoundedPowerStageBoundDigitWriter (WriterResult)
open Feelite.PublicClassificationSpec (coefficientValue)
open feelite.feelite_decnum.rounded_power (PowerPrecision)

theorem standard_models_jointly_satisfy :
    ∃ ilog2 len rposition any,
      CoreContractsFor ilog2 len ∧ RPositionFor rposition ∧ AnyFor any := by
  obtain ⟨rposition, any, hr, ha⟩ := sliceModelsSatisfy
  exact ⟨_, _, rposition, any, core_contracts_model, hr, ha⟩

theorem stage_bound_holds (coreContract : CoreContracts)
    (rpos : RPositionFor extractedRightmost)
    (writer : WriterResult feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal) :
    StageBound := by
  intro operands precision c t coefficient noTrailing positive powerPositive
  obtain ⟨r, updated, rangeRun, ordered, endFits, digitWidth⟩ := range_width
    rpos writer operands.base.coefficient (Array.repeat 78#usize 0#u8) c t coefficient noTrailing positive
  obtain ⟨operations, wide, run, wideVal, opsVal⟩ :=
    integer_bound_of_range coreContract operands precision r updated rangeRun ordered endFits powerPositive
  exact ⟨operations, wide, run, wideVal.trans (by rw [digitWidth]), opsVal⟩

set_option pp.fullNames true
#print axioms standard_models_jointly_satisfy
#print axioms stage_bound_holds

end Feelite.RoundedPowerStageBoundProof
