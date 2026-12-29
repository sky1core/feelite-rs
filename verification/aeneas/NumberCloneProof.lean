import NumberCloneSpec
import NumberInputs
import NumberStorageProof

namespace Feelite.NumberCloneProof

open Aeneas Aeneas.Std RestatementView NumberCloneSpec
open feelite.number (Number Repr)

theorem clone_narrow : CloneNarrow := by
  intro n narrow
  cases n with
  | Narrow n =>
    simp only [cloneNumber, LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
      LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone,
      LinearExactExtract.number.NarrowNumber.Insts.CoreCloneClone.clone, Std.bind_ok]
  | Wide _ => exact narrow.elim

theorem copy : Copy := by
  intro n content
  cases n with
  | Narrow n =>
    rw [clone_narrow (.Narrow n) trivial]
    exact ⟨fun _ eq => (Result.ok_injective eq).symm, fun _ => ⟨_, rfl⟩⟩
  | Wide p =>
    have wide := content (fun h => h)
    have cloned : Run (RestatementView.NumberCloneReturns (.Wide p)) (cloneWide p) (· = p) :=
      ⟨wide p, id⟩
    have call : cloneNumber (.Wide p) = Std.bind (cloneWide p) (fun q => .ok (Repr.Wide q : Number)) := by
      simp only [cloneNumber, LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
        LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone, Std.bind_assoc, Std.bind_ok]
      rfl
    rw [call]
    exact NumberStorageProof.run_map cloned (fun q eq => congrArg Repr.Wide eq)

theorem exact_stack_copy : Feelite.ExactStack.copy := copy

theorem parsed_literal_is_narrow : ParsedLiteralIsNarrow :=
  NumberInputs.parsed_is_narrow

#print axioms clone_narrow
#print axioms copy
#print axioms parsed_literal_is_narrow

end Feelite.NumberCloneProof
