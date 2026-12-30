import NumberCloneSpec
import NumberStorageProof
import LinearOrdering

noncomputable section

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std RestatementView NumberCloneSpec
open OperandCall.value (Value)

abbrev cloneValue := StackExtract.value.Value.Insts.CoreCloneClone.clone

theorem numeric_copy_call :
  ∀ n, cloneValue (.Number n) =
    (do
      let m ← cloneNumber n
      .ok (.Number m)) :=
  fun _ => rfl

theorem numeric_copy :
  ∀ n : feelite.number.Number,
    match n with
    | .Narrow _ => cloneValue (.Number n) = .ok (.Number n)
    | .Wide p =>
      Run (CloneReturns p) (cloneValue (.Number n)) (fun out => WideCopyValue → out = .Number n) := by
  intro n
  cases n with
  | Narrow n =>
    simp only [numeric_copy_call, cloneNumber, LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
      LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone,
      LinearExactExtract.number.NarrowNumber.Insts.CoreCloneClone.clone, Std.bind_ok]
  | Wide p =>
    simp only [numeric_copy_call, cloneNumber, LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
      LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone, Std.bind_assoc, Std.bind_ok]
    change Run (CloneReturns p) (Std.bind (cloneWide p)
      (fun q => .ok (Value.Number (.Wide q)))) _
    constructor
    · intro out returned content
      obtain ⟨q, cloned, result⟩ := NumberStorageProof.bind_returned returned
      exact (Result.ok_injective result).symm.trans
        (congrArg (fun q => Value.Number (.Wide q)) (content p q cloned))
    · rintro ⟨q, returned⟩
      exact ⟨_, by rw [returned, Std.bind_ok]⟩

end Feelite.OrderingEvaluation
