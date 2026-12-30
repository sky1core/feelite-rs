import DecimalQuantizationPremises
import SliceSearch

namespace Feelite.QuantizeWordSearch

open Aeneas Aeneas.Std

noncomputable def find : Feelite.SliceSearch.Find U64 := fun p =>
  feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition p
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)

theorem premise (search : Feelite.SliceSearch.LastIndex find) :
    DecimalQuantizationPremises.RPositionPremise DecimalQuantizationPremises.extractedRPosition := by
  rintro ⟨s, i⟩ start _ _ index rest₀ model
  change i = 0 at start
  subst start
  exact Feelite.SliceSearch.agrees search
    feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (· != 0#u64) (fun _ => rfl) Feelite.SliceSearch.val_zero_iff_bne_false
    Feelite.SliceSearch.nonzeroFromBack_walks s model

end Feelite.QuantizeWordSearch

#print axioms Feelite.QuantizeWordSearch.premise
