import Identifier

namespace Feelite.Identifier

private theorem initial_trivia_excluded (u : Unicode) (c : Char)
    (ok : allowed u true c = true) :
    (c.toNat < 128 → 32 < c.toNat ∧ c.toNat ≠ 47 ∧ c.toNat ≠ 61) ∧ c.toNat ≠ 65279 := by
  constructor
  · intro ascii
    simp only [allowed, ite_eq_left ascii, Bool.not_true, Bool.false_and, Bool.or_false,
      Bool.or_eq_true, decide_eq_true_eq, letter] at ok
    omega
  · intro bom
    simp [allowed, nonAscii, bom, excluded, between] at ok

theorem key_prefix_not_trivia (u : Unicode) (cs tail : List Char)
    (ok : key u cs = true) :
    ∃ b bs, encoded (cs ++ tail) = b :: bs ∧ 32 < b ∧ b ≠ 47 ∧ b ≠ 61 ∧
      ¬ List.IsPrefix [239, 187, 191] (b :: bs) := by
  cases cs with
  | nil => simp [key] at ok
  | cons c rest =>
    simp only [key, Bool.and_eq_true] at ok
    obtain ⟨ascii, notBom⟩ := initial_trivia_excluded u c ok.1.1
    simp only [List.cons_append, encoded, List.flatMap_cons, String.utf8EncodeChar, Char.toNat] at *
    split_ifs
    all_goals
      simp only [List.map_cons, List.map_nil, List.cons_append]
      refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
    all_goals
      simp [UInt8.toNat_ofNat', List.IsPrefix]
      simp only [Char.toNat] at *
      omega

private theorem encoded_length_ge (cs : List Char) : cs.length ≤ (encoded cs).length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have pos := Char.utf8Size_pos c
    simp [encoded, String.length_utf8EncodeChar] at ih ⊢
    omega

theorem key_encoded_length (u : Unicode) (cs : List Char) (ok : key u cs = true) :
    0 < cs.length ∧ cs.length ≤ (encoded cs).length := by
  refine ⟨?_, encoded_length_ge cs⟩
  cases cs with
  | nil => simp [key] at ok
  | cons c cs => simp

end Feelite.Identifier
