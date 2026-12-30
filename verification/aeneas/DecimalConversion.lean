import NumberConstructionProof
import NumberConstructionFinalStatementTypes
import DecimalTextRenderingFinalStatementTypes
import DecimalRender
import DecimalClassificationProved

namespace Feelite.DecimalConversion

open DecimalTextRenderingPremises DecimalTextRenderingHost DecimalTextRenderingFinalStatementTypes
open feelite.number (Number)

def Fixed : Prop :=
  DecimalClassificationProved.Calls → NumberConstructionFinalStatementTypes.FixedTarget

theorem fixed : Fixed := fun calls =>
  NumberConstructionProof.fixed_holds calls.contracts

structure Calls : Prop where
  digits : DecimalClassificationProved.Calls
  render : DecimalRender.Library
  utf : Utf8Premise feelite.core.str.converts.from_utf8
  own : OwnedPremise feelite.Str.Insts.AllocBorrowToOwnedString.to_owned

theorem Calls.contracts (c : Calls) : Contracts :=
  ⟨c.digits.contracts, CoreWriter.writer c.render.words, DecimalRender.render c.render, c.utf, c.own⟩

def Text : Prop :=
  Calls →
    StoredTarget ∧ FullTarget ∧ ByteExactTarget ∧ RepresentationTarget

theorem text : Text := fun calls =>
  let contracts := calls.contracts
  ⟨DecimalTextRenderingProof.stored_holds contracts, DecimalTextRenderingProof.full_holds contracts,
    DecimalTextRenderingProof.byteExact_holds contracts, DecimalTextRenderingProof.representation_holds contracts⟩

end Feelite.DecimalConversion

#print axioms Feelite.DecimalConversion.fixed
#print axioms Feelite.DecimalConversion.text
