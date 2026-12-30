import MeanKernelSpec
import DivisionExtractedWords.DivisionExtractedWordProof

namespace Feelite.MeanFinish

open Aeneas Aeneas.Std
open feelite_decnum.fixed_division.mean_quotient (finish)
open MeanKernelSpec (Extracted Premises finishModel)

abbrev Buffer := alloc.vec.Vec U64
abbrev Scratch := DivisionExtractedWordProof.WordsView

theorem possible : DivisionExtractedWordProof.WordsViewFor (fun v => .ok (alloc.vec.Vec.deref_mut v)) :=
  fun _ => ⟨_, rfl⟩

theorem agrees (words : Buffer) (exponent : I64) (negative : Bool) :
    finish words exponent negative = finishModel words exponent negative := by
  unfold finish finishModel
  rw [show core.convert.IntoFrom.into core.convert.FromI128I64 exponent =
    .ok (core.convert.num.FromI128I64.from exponent) from rfl, Std.bind_ok]

theorem premises (c : Extracted) : Premises :=
  ⟨c, agrees⟩

end Feelite.MeanFinish

#print axioms Feelite.MeanFinish.possible
#print axioms Feelite.MeanFinish.agrees
#print axioms Feelite.MeanFinish.premises
