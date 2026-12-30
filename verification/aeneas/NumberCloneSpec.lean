import RestatementView
import LinearExact

noncomputable section

namespace Feelite.NumberCloneSpec

open Aeneas.Std RestatementView
open feelite.number (Number)

abbrev cloneNumber : Number → Result Number := LinearExactExtract.number.Number.Insts.CoreCloneClone.clone

def CloneNarrow : Prop :=
  ∀ n : Number, IsNarrow n → cloneNumber n = .ok n

def Copy : Prop :=
  ∀ n : Number, (¬ IsNarrow n → WideCopyValue) → Run (NumberCloneReturns n) (cloneNumber n) (· = n)

def ParsedLiteralIsNarrow : Prop :=
  ∀ (c : U128) (e : I32) (neg : Bool), ∃ n,
    Number.from_parsed_literal c e neg = .ok n ∧ IsNarrow n

end Feelite.NumberCloneSpec

namespace Feelite.ExactStack

def copy : Prop := NumberCloneSpec.Copy

end Feelite.ExactStack
