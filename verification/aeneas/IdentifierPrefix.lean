import Identifier

open Aeneas Aeneas.Std
open IdentifierCall (Operations)
open IdentifierCall.syntax.names (identifier name_prefix_len)

namespace Feelite.Identifier

def Stops (u : Unicode) : List Char → Prop
  | [] => True
  | c :: _ => allowed u false c = false

theorem operator_stops (u : Unicode) (tail : List Char) :
    Stops u ('<' :: tail) ∧ Stops u ('>' :: tail) := by
  constructor
  · simp only [Stops, allowed, ite_eq_left (by decide : '<'.toNat < 128), letter, digit]
    decide
  · simp only [Stops, allowed, ite_eq_left (by decide : '>'.toNat < 128), letter, digit]
    decide

theorem eof_stops (u : Unicode) : Stops u [] := trivial

private theorem prefixBytes_append_all (u : Unicode) (cs tail : List Char)
    (ok : cs.all (allowed u false) = true) (stop : Stops u tail) :
    prefixBytes u false (cs ++ tail) = (encoded cs).length := by
  induction cs with
  | nil =>
    cases tail with
    | nil => rfl
    | cons c rest =>
      simp only [Stops] at stop
      simp [prefixBytes, encoded, stop]
  | cons c cs ih =>
    have valid : allowed u false c = true ∧ cs.all (allowed u false) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using ok
    simp [prefixBytes, encoded, valid.1, ih valid.2, String.length_utf8EncodeChar]

theorem prefixBytes_append_key (u : Unicode) (cs tail : List Char)
    (ok : key u cs = true) (stop : Stops u tail) :
    prefixBytes u true (cs ++ tail) = (encoded cs).length := by
  cases cs with
  | nil => simp [key] at ok
  | cons c cs =>
    simp only [key, Bool.and_eq_true] at ok
    obtain ⟨⟨first, rest⟩, _⟩ := ok
    simp [prefixBytes, encoded, first, prefixBytes_append_all u cs tail rest stop,
      String.length_utf8EncodeChar]

theorem emitted_prefix_of_accepted {u : Unicode} {ops : Operations}
    (h : Contracts u ops) (word whole : Str) (cs tail : List Char)
    (nameBytes : bytes word = encoded cs)
    (joinedBytes : bytes whole = bytes word ++ encoded tail)
    (accepted : identifier ops word = .ok true) (boundary : Stops u tail) :
    ∃ m : Usize, name_prefix_len ops whole true = .ok m ∧
      m.val = (encoded cs).length ∧ (bytes whole).take m.val = bytes word := by
  have valid : key u cs = true :=
    Result.ok_injective ((accepts h word cs nameBytes).symm.trans accepted)
  have view : (bytes whole).drop (0#usize : Usize).val = encoded (cs ++ tail) := by
    change (bytes whole).drop 0 = _
    rw [List.drop_zero, joinedBytes, nameBytes]
    simp [encoded, List.flatMap_append]
  have start : (0#usize : Usize).val ≤ (bytes whole).length := by
    change 0 ≤ _
    exact Nat.zero_le _
  obtain ⟨m, run, len⟩ := scan h whole true (cs ++ tail) 0#usize start view
  have width : m.val = (encoded cs).length := by
    change m.val = 0 + prefixBytes u true (cs ++ tail) at len
    rw [Nat.zero_add, prefixBytes_append_key u cs tail valid boundary] at len
    exact len
  refine ⟨m, by simpa only [name_prefix_len] using run, width, ?_⟩
  rw [width, joinedBytes, ← nameBytes]
  exact List.take_left

end Feelite.Identifier
