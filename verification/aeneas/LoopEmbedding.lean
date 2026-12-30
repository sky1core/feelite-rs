import Aeneas

namespace Feelite
open Aeneas Aeneas.Std Result ControlFlow Lean.Order

private theorem appliedBelow {I A B : Type} (ix : I → A) (res : I → Result B) :
    admissible (fun g : A → Result B => ∀ i, g (ix i) ⊑ res i) := by
  apply admissible_pi
  intro i
  exact admissible_apply (β := fun _ : A => Result B) (fun _ r => r ⊑ res i) (ix i)
    (fun _ hc h => csup_le hc h)

private theorem bindBelow {A B : Type} {a : Result A} {f g : A → Result B}
    (h : ∀ x, f x ⊑ g x) : Std.bind a f ⊑ Std.bind a g :=
  MonoBind.bind_mono_right (m := Result) (a := a) h

theorem bindBranch {A B : Type} (p : Prop) [Decidable p] (x y : Result A) (f : A → Result B) :
    Std.bind (if p then x else y) f = if p then Std.bind x f else Std.bind y f := by
  split <;> rfl

def mapStep {A B C D : Type} (embed : A → B) (post : C → D) :
    ControlFlow A C → Result (ControlFlow B D)
  | cont a => ok (cont (embed a))
  | done v => ok (done (post v))

theorem loopMap {A B C D : Type} (f : A → Result (ControlFlow A C))
    (g : B → Result (ControlFlow B D)) (embed : A → B)
    (post : C ≃ D)
    (step : ∀ a, g (embed a) = Std.bind (f a) (mapStep embed post)) (x : A) :
    loop g (embed x) = Std.bind (loop f x) (fun c => ok (post c)) := by
  apply Lean.Order.PartialOrder.rel_antisymm
  · refine loop.fixpoint_induct g _ (appliedBelow embed
      (fun a => Std.bind (loop f a) (fun c => ok (post c)))) ?_ x
    intro rec ih a
    dsimp only
    rw [step, Std.bind_assoc, loop.eq_1 f, Std.bind_assoc]
    apply bindBelow
    rintro (v | v)
    · simpa only [mapStep, Std.bind_ok] using ih v
    · simp only [mapStep, Std.bind_ok]
      exact Lean.Order.PartialOrder.rel_refl
  · have rev : loop f x ⊑ Std.bind (loop g (embed x)) (fun d => ok (post.symm d)) := by
      refine loop.fixpoint_induct f _ (appliedBelow id
        (fun a => Std.bind (loop g (embed a)) (fun d => ok (post.symm d)))) ?_ x
      intro rec ih a
      simp only [id_eq]
      rw [loop.eq_1 g, step, Std.bind_assoc, Std.bind_assoc]
      apply bindBelow
      rintro (v | v)
      · simpa only [mapStep, Std.bind_ok, id_eq] using ih v
      · simp only [mapStep, Std.bind_ok, Equiv.symm_apply_apply]
        exact Lean.Order.PartialOrder.rel_refl
    have r : Std.bind (loop f x) (fun c => ok (post c)) ⊑
        Std.bind (Std.bind (loop g (embed x)) (fun d => ok (post.symm d))) (fun c => ok (post c)) :=
      MonoBind.bind_mono_left (m := Result) (f := fun c => ok (post c)) rev
    simpa only [Std.bind_assoc, Std.bind_ok, Equiv.apply_symm_apply, Std.bind_pure] using r

abbrev embedStep {A B C : Type} (embed : A → B) :
    ControlFlow A C → Result (ControlFlow B C) := mapStep embed id

theorem loopEmbedding {A B C : Type} (f : A → Result (ControlFlow A C))
    (g : B → Result (ControlFlow B C)) (embed : A → B)
    (step : ∀ a, g (embed a) = Std.bind (f a) (embedStep embed)) (x : A) :
    loop g (embed x) = loop f x := by
  simpa only [Equiv.refl_apply, Std.bind_pure] using loopMap f g embed (Equiv.refl _) step x

end Feelite
