import SumAcrossBandsSpec
import SumDecimalAlignmentShift

namespace Feelite.SumAcrossBands

open Aeneas Aeneas.Std
open SumAcrossBandsSpec
open SumBandFoldSpec (needed Scratch)
open SumDecimalAlignmentSpec (count)
open feelite_decnum
open wide (Wide WideRead)
open wide.mean (RightAlignment)

private theorem read_view (a : Wide) : wide.Wide.read a = .ok (view a) := by
  have deref : Aeneas.Std.alloc.vec.Vec.deref a.words = a.words.slice :=
    Slice.val_from _ _
  simp only [wide.Wide.read, deref, view]

private theorem scratch_exists (v : WideRead) (p : RightAlignment)
    (bytes : 8 * needed v p ≤ Usize.max / 2) : ∃ work, Scratch v p work := by
  by_cases zero : p.right_shift.val = 0
  · exact ⟨Slice.from [] (Nat.zero_le _), fun nonzero => (nonzero zero).elim⟩
  · let words := List.replicate (needed v p) 0#u64
    have fits : words.length ≤ Usize.max := by
      simp only [words, List.length_replicate]
      omega
    exact ⟨Slice.from words fits, fun _ => by
      simp only [Slice.from_val, words, List.length_replicate]⟩

theorem plan : PlanStatement := by
  intro n d a b room ahead good
  have ordered : (view a).words.val = [] ∨ (view a).exponent.val ≤ (view b).exponent.val :=
    ahead.imp_right And.left
  obtain ⟨p, align, base, shift⟩ := SumDecimalAlignment.shift (view a) (view b) ordered
  change p.exponent = (if a.words.val = [] then b.exponent else a.exponent) at base
  change p.exponent.val + (p.right_shift.val : Int) = b.exponent.val at shift
  have gap : p.right_shift.val ≤ d := by
    by_cases empty : a.words.val = []
    · rw [ite_eq_left empty] at base
      rw [base] at shift
      omega
    · have upper := (ahead.resolve_left empty).2
      rw [ite_eq_right empty] at base
      rw [base] at shift
      omega
  have bound : needed (view b) p ≤ width n d 0 := by
    have words := good.2.2
    change b.words.val.length + count p.right_shift.val ≤ width n d 0
    unfold width count
    omega
  have bytes : 8 * needed (view b) p ≤ Usize.max / 2 := by
    unfold Room at room
    unfold width at room bound
    omega
  have deref : Aeneas.Std.alloc.vec.Vec.deref a.words = a.words.slice :=
    Slice.val_from _ _
  have leftWords : wide.Wide.coefficient_words a = .ok a.words.slice := by
    simp only [wide.Wide.coefficient_words, deref]
  refine ⟨p, ⟨read_view a, read_view b, leftWords, rfl, rfl, align, base, shift, gap,
    ?_, bound, bytes⟩, scratch_exists (view b) p bytes⟩
  intro _
  have shiftFits : p.right_shift.val < 2 ^ UScalarTy.U128.numBits := by
    rw [UScalarTy.U128_numBits_eq]
    have shiftBound := U64.lt_succ_max p.right_shift
    omega
  let u := U128.ofNatCore p.right_shift.val shiftFits
  have widened : u.val = p.right_shift.val := U128.ofNatCore_val_eq shiftFits
  obtain ⟨k, steps, countEq, _⟩ := SumDecimalAlignment.steps u
  rw [widened] at countEq
  have lenFits : k.val < 2 ^ UScalarTy.Usize.numBits := by
    change 8 * (b.words.val.length + count p.right_shift.val) ≤ Usize.max / 2 at bytes
    rw [Usize.max_def, Usize.numBits_def] at bytes
    have positive := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega
  exact ⟨u, k, Usize.ofNatCore k.val lenFits, widened, steps, countEq,
    Usize.ofNatCore_val_eq lenFits⟩

end Feelite.SumAcrossBands
