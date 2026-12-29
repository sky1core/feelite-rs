import DecimalStoredNumber
import BlockWriter
import PowerWriterWordSearch
import RoundedPowerWriterContractBridge
import CoefficientWriterAgreement
import WordDivisionPowerWriterContract

namespace Feelite.PowerWriterClassification

open PowerWriter.feelite_decnum.fixed_decimal_coefficient (coefficient_into_decimal)
open RoundedPowerWriterModel (coefficientIntoDecimalModel)

theorem model (trim : RoundedPowerWriterTrim.StdContracts)
    (divide : RoundedPowerWriterModel.DivisionPremise) :
    PublicClassificationWriter.WriterResult coefficientIntoDecimalModel :=
  (PublicClassificationWriter.writer_iff _).mpr ((CoefficientWriterAgreement.writer_iff _).mp
    (RoundedPowerWriterModel.coefficient_writer_result trim divide))

theorem core_iff (trim : RoundedPowerWriterTrim.StdContracts)
    (divide : RoundedPowerWriterModel.DivisionPremise) :
    PublicClassificationPremises.CoefficientDigitsPremise coefficient_into_decimal ↔
      coefficient_into_decimal = coefficientIntoDecimalModel :=
  PublicClassificationWriter.contract_iff (model trim divide)

end Feelite.PowerWriterClassification

namespace Feelite.CoreWriter

open PublicClassificationPremises PublicClassificationSpec RoundedPowerWriterModel
open RoundedPowerWriterContractBridge (SameExtractedWriter)
open PowerWriter.feelite_decnum.fixed_decimal_coefficient (coefficient_into_decimal)

theorem same : SameExtractedWriter := rfl

abbrev Search : Prop := SliceSearch.LastIndex PowerWriterWordSearch.find

theorem standard (search : Search) : RoundedPowerWriterTrim.StdContracts := by
  refine ⟨PowerWriterWordSearch.premise search, ?_⟩
  intro inst o d captures
  cases o <;> rfl

theorem provider (search : Search) :
    coefficient_into_decimal = coefficientIntoDecimalModel := by
  have divide := WordDivisionModel.powerWriter_of_correspondence WordDivisionTraversal.agrees
  have powered := correspondence_writer_result (standard search) divide BlockWriter.provider
  apply (PowerWriterClassification.core_iff (standard search) divide).mp
  rw [show coefficient_into_decimal =
    PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal from same]
  exact (CoefficientWriterAgreement.writer_iff _).mp powered

theorem writer (search : Search) :
    PublicClassificationWriter.WriterResult coefficient_into_decimal := by
  rw [provider search]
  exact PowerWriterClassification.model (standard search)
    (WordDivisionModel.powerWriter_of_correspondence WordDivisionTraversal.agrees)

end Feelite.CoreWriter

#print axioms Feelite.CoreWriter.same
#print axioms Feelite.CoreWriter.standard
#print axioms Feelite.CoreWriter.provider
#print axioms Feelite.CoreWriter.writer
