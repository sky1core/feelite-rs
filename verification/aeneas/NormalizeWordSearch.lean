import NormalizeTrimLink
import SliceSearch

namespace Feelite.NormalizeWordSearch

set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]
open Aeneas Aeneas.Std

noncomputable def find : Feelite.SliceSearch.Find U64 := fun p =>
  DecimalNormalizeExtract.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition p
    (DecimalNormalizeExtract.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (DecimalNormalizeExtract.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)

theorem premise (search : Feelite.SliceSearch.LastIndex find) : DecimalNormalization.RPositionContract := by
  rintro ⟨s, i⟩ start index rest₀ model
  change i = 0 at start
  subst start
  exact Feelite.SliceSearch.agrees search
    DecimalNormalizeExtract.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (· != 0#u64) (fun _ => rfl) Feelite.SliceSearch.val_zero_iff_bne_false
    Feelite.SliceSearch.nonzeroFromBack_walks s model

theorem premiseFor (search : Feelite.SliceSearch.LastIndex find) (W : Nat) :
    DecimalNormalization.RPositionContractFor W :=
  fun it start _ => premise search it start

end Feelite.NormalizeWordSearch

#print axioms Feelite.NormalizeWordSearch.premise
#print axioms Feelite.NormalizeWordSearch.premiseFor
