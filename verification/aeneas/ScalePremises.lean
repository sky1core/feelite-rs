import NumberScale
import PremiseModels

namespace Feelite.NumberScale

open ExactComparisonPremiseModels

theorem scale_premises_jointly_satisfiable :
    ∃ (fi : IntrinsicFn) (ff : FirstMutFn),
      IntrinsicPremise fi ∧ FirstMutPremise ff := by
  obtain ⟨fi, hi⟩ := intrinsic_satisfiable
  obtain ⟨ff, hf⟩ := first_mut_satisfiable
  exact ⟨fi, ff, hi, hf⟩

#print axioms number_intrinsic_defeq
#print axioms first_mut_defeq
#print axioms scale_premises_jointly_satisfiable

end Feelite.NumberScale
