import NumberConstructionSpec

namespace Feelite.NumberLiteral

open Aeneas.Std NumberConstructionSpec feelite.number feelite.number.literal

abbrev Step := core.ops.function.FnMut Unit (U128 × U8) U128
abbrev FoldFn := Step → core.slice.iter.Iter U8 → U128 → Unit → Result U128

noncomputable def actualFold : FoldFn :=
  feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold

private def foldMut (step : Step) (items : List U8) (init : U128) (state : Unit) :
    Result (U128 × Unit) :=
  items.foldlM (fun (value, current) item => step.call_mut current (value, item)) (init, state)

private def foldModel : FoldFn := fun step it init state => do
  let (value, _) ← foldMut step (it.slice.val.drop it.i) init state
  .ok value

def FoldPremise (f : FoldFn) : Prop :=
  ∀ step slice, f step ⟨slice, 0⟩ 0#u128 () = foldModel step ⟨slice, 0⟩ 0#u128 ()

theorem fold_satisfiable : ∃ f : FoldFn, FoldPremise f :=
  ⟨foldModel, fun _ _ => rfl⟩

end Feelite.NumberLiteral
