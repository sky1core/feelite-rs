import MeanQuotientCalculate
import MeanQuotientProof

namespace Feelite.MeanQuotientRun

open Aeneas Aeneas.Std Result ControlFlow
open feelite_decnum

theorem bind_ok_self {α : Type} (x : Result α) : (do let r ← x; (ok r : Result α)) = x := by
  simp

theorem next_some (a b : I128) (h : a.val < b.val) :
    ∃ a' : I128, core.iter.range.IteratorRange.next core.iter.range.StepI128 ⟨a, b⟩ =
      ok (some a, ⟨a', b⟩) ∧ a'.val = a.val + 1 := by
  have hb := b.hBounds
  have room : a.val + (1#usize : Usize).val ≤ IScalar.max .I128 := by
    have : (1#usize : Usize).val = 1 := rfl
    scalar_tac
  refine ⟨IScalar.ofIntCore (a.val + (1#usize : Usize).val) ⟨by scalar_tac, by scalar_tac⟩, ?_, ?_⟩
  rotate_left
  · simp
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI128,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI128, core.clone.CloneI128, liftFun2,
    liftFun1, core.cmp.impls.PartialOrdI128.lt, core.clone.impls.CloneI128.clone,
    core.iter.range.IScalarStep.forward_checked, Std.bind_ok, decide_eq_true h, ite_true,
    dite_eq_left room]

theorem next_none (a b : I128) (h : ¬ a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI128 ⟨a, b⟩ = ok (none, ⟨a, b⟩) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI128,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI128, liftFun2,
    core.cmp.impls.PartialOrdI128.lt, Std.bind_ok, decide_eq_false h]
  rfl

theorem isize_le_usize : (Isize.max : Int) ≤ Usize.max := by
  rw [Isize.max_def, Usize.max_def, Isize.numBits_eq, Usize.numBits_eq]
  have le : 2 ^ (System.Platform.numBits - 1) ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)
  have one : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
  have cast : ((2 ^ (System.Platform.numBits - 1) : Nat) : Int) ≤
      (2 ^ System.Platform.numBits : Nat) := by exact_mod_cast le
  rw [Nat.cast_sub one]
  push_cast at cast ⊢
  linarith

end Feelite.MeanQuotientRun
