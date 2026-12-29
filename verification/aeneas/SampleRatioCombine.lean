import SampleRatioProof
import EqualWidthFromWords

namespace Feelite.SampleRatioCombine

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue wordsValue_lt CombineFn)
open TranscendentalIntervalKernelSpec (Combine)
open feelite_decnum

/-- Subtraction of a smaller value of the same width returns the difference
without a borrow. -/
theorem subtract {f : CombineFn} (combine : Combine f) (a b : Slice U64)
    (lengths : a.val.length = b.val.length) (order : wordsValue b.val ≤ wordsValue a.val) :
    ∃ out, f a b .Subtract = ok (false, out) ∧ out.val.length = a.val.length ∧
      wordsValue out.val + wordsValue b.val = wordsValue a.val := by
  obtain ⟨c, out, run, width, value⟩ := (combine a b lengths).2
  have bound := wordsValue_lt out.val
  rw [width] at bound
  cases c with
  | false => exact ⟨out, run, width, by simpa using value⟩
  | true =>
    simp only [ite_true] at value
    omega

end Feelite.SampleRatioCombine
