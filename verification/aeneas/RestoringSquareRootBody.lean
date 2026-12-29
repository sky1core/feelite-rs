import RestoringSquareRootChoice
import RestoringSquareRootDigit
import RestoringSquareRootTrial
import RestoringSquareRootShift
import RestoringSquareRootStep

namespace Feelite.RestoringSquareRoot

open Aeneas Aeneas.Std Result ControlFlow
open RestoringSquareRootSpec
open DivisionCorePremises (wordsValue wordsValue_lt radix)
open feelite_decnum

abbrev Countdown := core.iter.adapters.rev.Rev (core.ops.range.Range Usize)

private theorem unbind {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | ret z => exact ⟨z, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp only [Std.bind_vis, vis_not_ok] at h
  | div => simp only [Std.bind_div, div_not_ok] at h

theorem body_correct (c : ContractsFor extracted) (input root rem trial : Words)
    (it it' : Countdown) (i : Usize)
    (hn : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it =
        .ok (some i, it'))
    (hi : i.val < input.val.length * 32)
    (hw : input.val.length ≤ 2 * root.val.length)
    (hl : root.val.length < rem.val.length)
    (ht : rem.val.length = trial.val.length)
    (he : wordsValue input.val / 4 ^ (i.val + 1) =
      wordsValue root.val ^ 2 + wordsValue rem.val)
    (hr : wordsValue rem.val ≤ 2 * wordsValue root.val) :
    ∃ q' r' t', fixed_sqrt.restoring_root_into_loop0.body input it root rem trial =
        .ok (.cont (it', q', r', t')) ∧
      q'.val.length = root.val.length ∧ r'.val.length = rem.val.length ∧
      t'.val.length = trial.val.length ∧
      wordsValue input.val / 4 ^ i.val = wordsValue q'.val ^ 2 + wordsValue r'.val ∧
      wordsValue r'.val ≤ 2 * wordsValue q'.val := by
  obtain ⟨pair, hdigit, hp⟩ := digit_correct input i hi
  have hp' : pair.val < 4 := hp ▸ Nat.mod_lt _ (by decide)
  obtain ⟨htrial, hrem⟩ := space_for_trial hl (wordsValue_lt root.val) hr hp'
  obtain ⟨a, ha, la, va⟩ := shift_pair_correct c rem pair hp' hrem
  obtain ⟨padded, hpad, lpad, vpad⟩ := trial_correct root trial (ht ▸ hl)
  obtain ⟨b, hb, lb, vb⟩ := shift_pair_correct c padded 1#u64 (by decide)
    (by rw [lpad, vpad, ← ht]; exact htrial)
  rw [lpad] at lb
  rw [vpad] at vb
  change wordsValue b.val = wordsValue root.val * 4 + 1 at vb
  obtain ⟨ord, up, r', ho, hu, hsub, lr, hc, vr⟩ :=
    choose_correct c a b (by rw [la, lb, ht])
  rw [vb, va] at hc
  rw [vb, va] at vr
  let bit := core.convert.num.FromU64Bool.from up
  have hbit : bit.val = if up then 1 else 0 := by cases up <;> rfl
  have hbit' : bit.val ≤ 1 := by rw [hbit]; split <;> decide
  obtain ⟨he', hr'⟩ := restore_step up hr hp' (next_digit he hp)
    (show wordsValue root.val * 2 + bit.val =
      wordsValue root.val * 2 + (if up then 1 else 0) by rw [hbit]) hc vr
  obtain ⟨iter, back, hshift, lq, vq⟩ :=
    shift_bit_correct root bit hbit' (root_fits input hw he')
  rw [← vq] at he' hr'
  refine ⟨(back iter).slice, r', b, ?_, lq, lr.trans la, lb, he', hr'⟩
  obtain ⟨_, h₁, hd⟩ := unbind hdigit
  obtain ⟨_, h₂, hd⟩ := unbind hd
  obtain ⟨_, h₃, hd⟩ := unbind hd
  obtain ⟨_, h₄, hd⟩ := unbind hd
  obtain ⟨_, h₅, hd⟩ := unbind hd
  rw [Std.lift] at hd
  have hpval := Result.ok_injective hd
  obtain ⟨⟨s, put⟩, h₆, ht₁⟩ := unbind hpad
  obtain ⟨_, h₇, ht₂⟩ := unbind ht₁
  obtain ⟨⟨s₂, put₂⟩, h₈, ht₃⟩ := unbind ht₂
  obtain ⟨_, h₉, ht₄⟩ := unbind ht₃
  have hput := Result.ok_injective ht₄
  unfold fixed_sqrt.restoring_root_into_loop0.body
  rw [hn, Std.bind_ok]
  change Std.bind (i / 32#usize) _ = _
  simp only [Std.bind_ok, h₁, h₂, h₃, h₄, h₅, Std.lift, hpval, ha]
  rw [h₆, Std.bind_ok]
  change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64 s root) _ = _
  rw [h₇, Std.bind_ok]
  rw [h₈, Std.bind_ok]
  change Std.bind (core.slice.Slice.fill core.clone.CloneU64 s₂ 0#u64) _ = _
  rw [h₉, Std.bind_ok, hput, hb, Std.bind_ok, ho, Std.bind_ok, hu, Std.bind_ok]
  rw [hsub, Std.bind_ok]
  simp only [Std.bind_ok, core.slice.Slice.iter_mut]
  change Std.bind (fixed_sqrt.restoring_root_into_loop0_loop0 ⟨root, 0⟩ id bit) _ = _
  rw [hshift, Std.bind_ok]
  rfl

end Feelite.RestoringSquareRoot
