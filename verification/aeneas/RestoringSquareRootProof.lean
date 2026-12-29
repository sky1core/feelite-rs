import RestoringSquareRootBody
import RestoringSquareRootPremises
import DivisionLimbQuotient

namespace Feelite.RestoringSquareRoot

open Aeneas Aeneas.Std Result ControlFlow
open RestoringSquareRootSpec
open DivisionCorePremises (wordsValue wordsValue_lt radix)
open DivisionProof (checked Trimmed)
open feelite_decnum
open private next_rev_range from DivisionLimbQuotient

private theorem initial_value (input : Words) (used : Usize)
    (hu : Trimmed input.val used.val) :
    wordsValue input.val / 4 ^ (used.val * 32) = 0 := by
  have h := wordsValue_lt (input.val.take used.val)
  rw [List.length_take_of_le hu.1, hu.value] at h
  rw [Nat.mul_comm used.val, pow_mul]
  exact Nat.div_eq_of_lt h

private theorem finish (n q r : Nat) (he : n = q ^ 2 + r) (hr : r ≤ 2 * q) :
    q ^ 2 ≤ n ∧ n < (q + 1) ^ 2 := by
  rw [show (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 by ring]
  omega

private theorem loop_correct (c : ContractsFor extracted) (input root rem trial : Words)
    (h : Inputs input root rem trial) (n : Usize)
    (hn : n.val ≤ input.val.length * 32) (hz : wordsValue input.val / 4 ^ n.val = 0) :
    fixed_sqrt.restoring_root_into_loop0 ⟨⟨0#usize, n⟩⟩ input root rem trial
      ⦃ Correct input root rem trial ⦄ := by
  let inv (s : Countdown × Outputs) : Prop :=
    s.1.iter.start = 0#usize ∧ s.1.iter.end.val ≤ input.val.length * 32 ∧
    s.2.1.val.length = root.val.length ∧ s.2.2.1.val.length = rem.val.length ∧
    s.2.2.2.val.length = trial.val.length ∧
    wordsValue input.val / 4 ^ s.1.iter.end.val =
      wordsValue s.2.1.val ^ 2 + wordsValue s.2.2.1.val ∧
    wordsValue s.2.2.1.val ≤ 2 * wordsValue s.2.1.val
  unfold fixed_sqrt.restoring_root_into_loop0
  refine @loop.spec_decr_nat (Countdown × Outputs) Outputs
    (fun s => s.1.iter.end.val) inv (Correct input root rem trial)
    (fun (it, q, r, t) => fixed_sqrt.restoring_root_into_loop0.body input it q r t)
    _ ?_ ?_
  · rintro ⟨it, q, r, t⟩ ⟨hs, hi, lq, lr, lt, he, hr⟩
    dsimp only at hs hi lq lr lt he hr ⊢
    obtain ⟨o, it', hnext, hshape⟩ := next_rev_range
      core.clone.CloneUsize core.cmp.PartialOrdUsize (fun _ _ => rfl) it
    by_cases pos : it.iter.start.val < it.iter.end.val
    · rw [ite_eq_left pos] at hshape
      obtain ⟨ho, hend, hstart⟩ := hshape
      rw [ho] at hnext
      rw [← hend] at he
      obtain ⟨q', r', t', step, lq', lr', lt', he', hr'⟩ :=
        body_correct c input q r t it it' it'.iter.end hnext (by omega)
          (lq.symm ▸ h.room) (by rw [lq, lr]; exact h.wider)
          (by rw [lr, lt]; exact h.equal) he hr
      rw [step, WP.spec_ok]
      exact ⟨⟨hstart.trans hs, by dsimp only; omega, lq'.trans lq, lr'.trans lr,
        lt'.trans lt, he', hr'⟩, by dsimp only; omega⟩
    · rw [ite_eq_right pos] at hshape
      rw [hshape.1] at hnext
      have hi0 : it.iter.end.val = 0 := by
        rw [hs] at pos
        change ¬ 0 < it.iter.end.val at pos
        omega
      rw [hi0, pow_zero, Nat.div_one] at he
      unfold fixed_sqrt.restoring_root_into_loop0.body
      change (Std.bind _ _) ⦃ _ ⦄
      rw [hnext, Std.bind_ok]
      change (ok (done (q, r, t)) : Result (ControlFlow (Countdown × Outputs) Outputs)) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨lq, lr, lt, he, hr, finish _ _ _ he hr⟩
  · refine ⟨rfl, hn, rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp [hz, h.rootZero, h.remainderZero]

theorem restoring_correct : Statement := by
  intro c input root rem trial h
  obtain ⟨used, hused, trim⟩ := used_correct c input
  have len := Nat.mul_le_mul_right 32 trim.1
  have bounds : used.val * (32#usize).val ≤ Usize.max := len.trans h.index
  obtain ⟨n, hn, hv⟩ := checked (Usize.mul_spec bounds)
  change n.val = used.val * 32 at hv
  obtain ⟨out, run, correct⟩ := checked (loop_correct c input root rem trial h n
    (by rw [hv]; exact len) (by rw [hv]; exact initial_value input used trim))
  refine ⟨out, ?_, correct⟩
  simp only [fixed_sqrt.restoring_root_into, hused, Std.bind_ok, hn,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  exact run

end Feelite.RestoringSquareRoot

#print axioms Feelite.RestoringSquareRoot.satisfiable
#print axioms Feelite.RestoringSquareRoot.restoring_correct
