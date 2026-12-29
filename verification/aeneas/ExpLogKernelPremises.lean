import ExpLogAccuracySpec

namespace Feelite.ExpLogKernelPremises

open Aeneas Aeneas.Std
open feelite_decnum
open TranscendentalIntervalKernelSpec (DivideWord)

theorem discardContracts (align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (divide : DivideWord div_word.div_word_in_place) : AggregateDecimalDownshiftSpec.Contracts := by
  refine ⟨align.rPosition, align.mapOr, ?_⟩
  rintro words d _ ⟨k, _, _, power⟩
  exact divide words d (by rw [power]; positivity)

#print axioms discardContracts

end Feelite.ExpLogKernelPremises
