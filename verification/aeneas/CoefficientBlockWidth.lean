import PublicClassificationWriter

namespace Feelite.CoefficientBlockWidth

private theorem canonical_width (n : ℕ) :
    (if n = 0 then [0] else Nat.digits 10 n).length = Nat.log 10 n + 1 := by
  by_cases h : n = 0
  · subst n
    decide
  · rw [ite_eq_right h]
    exact Nat.length_digits 10 n (by decide) h

private theorem low_width (word width : ℕ) :
    (PublicClassificationWriter.lowDigits word width).length = width := by
  induction width generalizing word with
  | zero => rfl
  | succ k ih => simp only [PublicClassificationWriter.lowDigits, List.length_cons, ih]

theorem split_width {n top : ℕ} {blocks : List ℕ} (h : PublicClassificationWriter.Split n blocks top) :
    (PublicClassificationWriter.writerDigits top blocks).length = 19 * blocks.length + Nat.log 10 top + 1 := by
  induction h with
  | done top =>
    rw [PublicClassificationWriter.split_digits (PublicClassificationWriter.Split.done top)]
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add] using canonical_width top
  | step _ _ _ _ ih =>
    rw [PublicClassificationWriter.writerDigits, List.length_append, low_width, ih, List.length_cons]
    omega

theorem block_width {n top : ℕ} {blocks : List ℕ} (h : PublicClassificationWriter.Split n blocks top) :
    19 * blocks.length + Nat.log 10 top + 1 = Nat.log 10 n + 1 := by
  rw [← split_width h, PublicClassificationWriter.split_digits h]
  exact canonical_width n

end Feelite.CoefficientBlockWidth

#print axioms Feelite.CoefficientBlockWidth.split_width
#print axioms Feelite.CoefficientBlockWidth.block_width
