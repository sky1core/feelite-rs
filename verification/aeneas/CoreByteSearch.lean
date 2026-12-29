import RoundedPowerStageBoundDigits

namespace Feelite.CoreByteSearch

open Aeneas Aeneas.Std
open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)

noncomputable def find : SliceSearch.Find U8 := fun p =>
  feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition p
    (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U8)
    (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8)

theorem premise (search : SliceSearch.LastIndex find) : RPositionFor extractedRightmost := fun s => by
  obtain ⟨i, next, run, hit⟩ := search
    feelite.feelite_decnum.fixed_decimal_coefficient.significant_digit_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
    (· != 48#u8) (fun _ => rfl) s
  rw [TrailingZeroDigits.position s hit] at run
  exact ⟨next, run⟩

end Feelite.CoreByteSearch

#print axioms Feelite.CoreByteSearch.premise
