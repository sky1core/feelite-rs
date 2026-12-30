import TranscendentalIntervalKernelSpec
import DivisionExtractedWords.ActiveLimbMultiplyOuter

namespace Feelite.ExpLogLimbMultiplication

open Aeneas Aeneas.Std feelite_decnum
open TranscendentalIntervalKernelSpec (Multiply MulAdd)

theorem mulActive (h : MulCarryContract) :
    Multiply fixed_exact.normalized.mul_active := by
  intro a b out hlen hzero
  obtain ⟨r, hr, hlen', hval⟩ := mulActiveExact h a b out (by omega) hzero
  exact ⟨r, hr, hlen', hval⟩

theorem mulAdd (h : MulCarryContract) : MulAdd core.num.U64.carrying_mul_add := by
  intro a b c
  obtain ⟨lo, hi, hr, hval⟩ := h a b c 0#u64
  exact ⟨lo, hi, hr, by
    change lo.val + hi.val * (2 ^ 64 : Nat) = a.val * b.val + c.val
    rw [Nat.mul_comm hi.val]
    simpa using hval⟩

#print axioms mulActive
#print axioms mulAdd

end Feelite.ExpLogLimbMultiplication
