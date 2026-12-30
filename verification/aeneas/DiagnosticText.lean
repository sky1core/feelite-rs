import Aeneas

namespace Feelite.DiagnosticText
open Aeneas Aeneas.Std

theorem copy_pack :
    ∃ (copy : Str → Result String) (pack : String → Result Str),
    ∀ (msg : String) (h : msg.toByteArray.size ≤ U32.max),
      ∃ tmp, copy (toStr msg h) = .ok tmp ∧ pack tmp = .ok (toStr msg h) := by
  classical
  let represents := fun (s : Str) (m : String) => ∃ h, toStr m h = s
  let copy := fun s : Str =>
    if h : ∃ m, represents s m then Result.ok (Classical.choose h) else Result.fail .panic
  let pack := fun m : String =>
    if h : m.toByteArray.size ≤ U32.max then Result.ok (toStr m h) else Result.fail .panic
  refine ⟨copy, pack, ?_⟩
  intro msg h
  have valid : ∃ m, represents (toStr msg h) m := ⟨msg, h, rfl⟩
  obtain ⟨size, eq⟩ := Classical.choose_spec valid
  exact ⟨_, dite_eq_left valid, (dite_eq_left size).trans (congrArg Result.ok eq)⟩

end Feelite.DiagnosticText
