import RoundedPowerWriterTrim
import Batteries.Tactic.OpenPrivate

namespace Feelite.PowerWriterWordSearch

open Aeneas Aeneas.Std
open RoundedPowerWriterTrim (extractedRightmost)
open private rightmost from RoundedPowerWriterTrim

noncomputable def find : SliceSearch.Find U64 := fun p =>
  PowerWriter.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    p (PowerWriter.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (PowerWriter.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)

theorem premise (search : SliceSearch.LastIndex find) (s : Slice U64) :
    ∃ next, extractedRightmost ⟨s, 0⟩ = .ok (rightmost s, next) := by
  obtain ⟨i, next, run, matchIndex⟩ := search
    PowerWriter.feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (· != 0#u64) (fun _ => rfl) s
  rw [RoundedPowerWriterTrim.position s matchIndex] at run
  exact ⟨next, run⟩

end Feelite.PowerWriterWordSearch

#print axioms Feelite.PowerWriterWordSearch.premise
