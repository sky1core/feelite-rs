import RoundedPowerWriterTrim
import RoundedPowerDigitWriter

namespace Feelite.RoundedPowerWriterBounds

open Aeneas.Std
open RoundedPowerExtracted (limbs)
open RoundedPowerWriterTrim (usedWords used_zero)
open RoundedPowerDigitWriter (topDigits writerDigits Split split_digits)

theorem split_guard_cons (word : U64) (tail : List U64) :
    (1 < usedWords (word :: tail) ∨ 10 ^ 19 ≤ word.val) ↔
      10 ^ 19 ≤ limbs (word :: tail) := by
  change (1 < usedWords (word :: tail) ∨ 10 ^ 19 ≤ word.val) ↔
    10 ^ 19 ≤ word.val + 18446744073709551616 * limbs tail
  by_cases h : usedWords tail = 0
  · have zero := (used_zero tail).mp h
    rw [usedWords, zero]
    split <;> omega
  · have nz : 0 < limbs tail := Nat.pos_of_ne_zero fun e => h ((used_zero tail).mpr e)
    simp only [usedWords, h, false_and, ite_false]
    omega

theorem split_guard (words : List U64) (nonempty : 0 < words.length) :
    (1 < usedWords words ∨ 10 ^ 19 ≤ words[0].val) ↔ 10 ^ 19 ≤ limbs words := by
  cases words with
  | nil => cases nonempty
  | cons word tail => exact split_guard_cons word tail

theorem top_digits_width {top k : Nat} (positive : 0 < k) (fits : top < 10 ^ k) :
    (topDigits top).length ≤ k := by
  have eq := split_digits (Split.done top)
  change topDigits top = (if top = 0 then [0] else Nat.digits 10 top) at eq
  rw [eq]
  split
  · exact positive
  · exact (Nat.digits_length_le_iff (by decide : 1 < 10) top).mpr fits

#print axioms split_guard
#print axioms top_digits_width

end Feelite.RoundedPowerWriterBounds
