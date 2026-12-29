import PrepareInputProbe

namespace Feelite.PrepareInput
open Aeneas Aeneas.Std Result ControlFlow
open PrepareInputExtract
open PrepareInputExtract.environment

noncomputable section

private theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem binding_size :
    ∃ limit, limits.MAX_HOST_BYTES = .ok limit ∧
    ∀ used len overhead : Usize, used.val ≤ limit.val →
      (∃ next, check_binding_size used len overhead = .ok (.Ok (), next) ∧
        used.val + len.val ≤ next.val ∧ next.val ≤ limit.val) ∨
      check_binding_size used len overhead = .ok (.Err .ResourceLimit, used) := by
  obtain ⟨limit, shift, _⟩ := checked (Usize.ShiftLeft_IScalar_spec 1#usize 20#i32
    (by decide) (by
      change (20 : Int) < (System.Platform.numBits : Int)
      have := System.Platform.numBits_eq
      omega))
  unfold limits.MAX_HOST_BYTES
  refine ⟨limit, shift, ?_⟩
  intro used len overhead hu
  obtain ⟨rem, run, hr, _⟩ := checked (Usize.sub_spec (x := limit) (y := used) hu)
  simp only [check_binding_size, limits.MAX_HOST_BYTES, shift, Std.bind_ok, run]
  by_cases full : len > rem
  · rw [ite_eq_left full]
    exact .inr rfl
  rw [ite_eq_right full]
  change ¬ rem.val < len.val at full
  obtain ⟨left, sub, hl, _⟩ := checked (Usize.sub_spec (x := rem) (y := len) (by omega))
  simp only [sub, Std.bind_ok]
  by_cases extra : overhead > left
  · rw [ite_eq_left extra]
    exact .inr rfl
  rw [ite_eq_right extra]
  change ¬ left.val < overhead.val at extra
  have cap : limit.val ≤ Usize.max := by scalar_tac
  obtain ⟨n, add, hn⟩ := checked (Usize.add_spec (x := len) (y := overhead) (by omega))
  obtain ⟨out, total, ht⟩ := checked (Usize.add_spec (x := used) (y := n) (by omega))
  simp only [add, total, Std.bind_ok]
  exact .inl ⟨out, rfl, by omega, by omega⟩

end

end Feelite.PrepareInput

#print axioms Feelite.PrepareInput.binding_size
