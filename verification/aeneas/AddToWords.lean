import SignedSumAccumulatorSpec
import EqualWidthFromWords

namespace Feelite.AddToWords

open Aeneas Aeneas.Std
open DivisionCorePremises (radix wordsValue)

open RadixCombineChecked (bit)

abbrev Carry := RadixCombineChecked.CarryWord feelite_decnum.core.num.U64.carrying_add
abbrev Borrow := RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub

noncomputable def run (sub c : Bool) (xs ys : List U64) : Result (List U64 × Bool) :=
  match xs, ys with
  | x :: xs, y :: ys => do
    let (z, carry) ← feelite_decnum.radix_carry.combine_word x y c (feelite_decnum.radix_carry.LimbOp.ofSub sub)
    let (zs, next) ← run sub carry xs ys
    .ok (z :: zs, next)
  | _, _ => .ok ([], c)

theorem correct (ha : Carry) (hs : Borrow) (sub c : Bool) (xs ys : List U64)
    (same : xs.length = ys.length) :
    ∃ zs next, run sub c xs ys = .ok (zs, next) ∧ zs.length = xs.length ∧
      (if sub then wordsValue zs + wordsValue ys + bit c =
        wordsValue xs + radix ^ xs.length * bit next
       else wordsValue zs + radix ^ xs.length * bit next =
        wordsValue xs + wordsValue ys + bit c) := by
  induction xs generalizing ys c with
  | nil =>
    cases ys with
    | nil => exact ⟨[], c, rfl, rfl, by cases sub <;> simp [wordsValue]⟩
    | cons y ys => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have sameTail : xs.length = ys.length := Nat.succ.inj same
      obtain ⟨z, carry, headRun, headValue⟩ :=
        RadixCombineChecked.extractedWord_arithmetic ha hs x y c sub
      obtain ⟨zs, next, tailRun, width, tailValue⟩ := ih carry ys sameTail
      refine ⟨z :: zs, next, ?_, by simp [width], ?_⟩
      · simp only [run, headRun, tailRun, Std.bind_ok, Std.uncurry_apply_pair]
      · cases sub with
        | false =>
          change z.val + radix * bit carry = x.val + y.val + bit c at headValue
          change wordsValue zs + radix ^ xs.length * bit next =
            wordsValue xs + wordsValue ys + bit carry at tailValue
          have scaled := congrArg (fun n : ℕ => radix * n) tailValue
          change z.val + radix * wordsValue zs + radix ^ (xs.length + 1) * bit next =
            x.val + radix * wordsValue xs + (y.val + radix * wordsValue ys) + bit c
          rw [pow_succ]
          nlinarith only [headValue, scaled]
        | true =>
          change z.val + y.val + bit c = x.val + radix * bit carry at headValue
          change wordsValue zs + wordsValue ys + bit carry =
            wordsValue xs + radix ^ xs.length * bit next at tailValue
          have scaled := congrArg (fun n : ℕ => radix * n) tailValue
          change z.val + radix * wordsValue zs + (y.val + radix * wordsValue ys) + bit c =
            x.val + radix * wordsValue xs + radix ^ (xs.length + 1) * bit next
          rw [pow_succ]
          nlinarith only [headValue, scaled]

end Feelite.AddToWords

#print axioms Feelite.AddToWords.correct
