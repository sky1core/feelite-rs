import DivisionCorePremises
import SliceSearch
import Batteries.Tactic.OpenPrivate

namespace Feelite.DivisionWordSearch

open Aeneas Aeneas.Std
open private extractedRPosition from DivisionCorePremises

noncomputable def find : Feelite.SliceSearch.Find U64 := fun p =>
  feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition p
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)

theorem premise (search : Feelite.SliceSearch.LastIndex find) :
    ∀ it : DivisionCorePremises.WordIter, it.i = 0 → ∀ i rest₀, DivisionCorePremises.rPositionModel it = .ok (i, rest₀) →
      ∃ rest, extractedRPosition it = .ok (i, rest) := by
  rintro ⟨s, i⟩ start index rest₀ model
  change i = 0 at start
  subst start
  exact Feelite.SliceSearch.agrees search
    feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (· != 0#u64) (fun _ => rfl) Feelite.SliceSearch.val_zero_iff_bne_false
    Feelite.SliceSearch.nonzeroFromBack_walks s model

end Feelite.DivisionWordSearch

#print axioms Feelite.DivisionWordSearch.premise
