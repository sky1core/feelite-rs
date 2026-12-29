import RoundedPowerFromWordsProof

namespace Feelite.PowerDigitsByteSearch

open Aeneas Aeneas.Std

noncomputable def find : SliceSearch.Find U8 := fun p =>
  PowerDigits.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition p
    (PowerDigits.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U8)
    (PowerDigits.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8)

def MapOr : Prop :=
  ∀ (inst : core.ops.function.FnOnce Usize Usize Usize) o d captures,
    PowerDigits.feelite_decnum.core.option.Option.map_or inst o d captures =
      (match o with
      | none => .ok d
      | some i => inst.call_once captures i)

theorem standard (search : SliceSearch.LastIndex find) (mapOr : MapOr) :
    RoundedPowerFromWords.StdContracts where
  rightmostResult s := by
    obtain ⟨i, next, run, hit⟩ := search
      PowerDigits.feelite_decnum.fixed_decimal_coefficient.significant_digit_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
      (· != 48#u8) (fun _ => rfl) s
    rw [TrailingZeroDigits.position s hit] at run
    exact ⟨next, run⟩
  mapOrResult := mapOr

end Feelite.PowerDigitsByteSearch

#print axioms Feelite.PowerDigitsByteSearch.standard
