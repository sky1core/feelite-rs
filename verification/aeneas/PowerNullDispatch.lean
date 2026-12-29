import PowerOperationSpec
import OperatorOperands

namespace Feelite.PowerOperation

open Aeneas Aeneas.Std BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open feelite.number (WideSlots)
open RestatementView (stored)
open Result

noncomputable def nullResult (span : Span) (base exponent : Option Number)
    (remaining : Usize) : Result (Ended × Usize) := by
  classical
  exact if NullInputs base exponent then .ok (.value none, remaining)
    else do
      let diagnostic ← feelite.eval.numeric.PowerDomainError.failure .InvalidExponent span
      .ok (.failure diagnostic, remaining)

private theorem operate_null_run (target : OperationTarget) (slots : WideSlots)
    (stops : ℕ → Bool) (span : Span) (base exponent : Option Number) (scale : DecimalScale)
    (remaining : Usize) (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    (missing : base = none ∨ exponent = none) :
    operate slots stops span base exponent scale remaining =
      (do let out ← nullResult span base exponent remaining; .ok (out, slots)) := by
  classical
  obtain ⟨nullExponent, casesExponent⟩ := target slots stops span base exponent scale remaining hs hr
  by_cases good : NullInputs base exponent
  · have result : operate slots stops span base exponent scale remaining =
        .ok ((.value none, remaining), slots) := by
      rcases good with absent | ⟨e, v, k, bas, exp, rfl, integral, inRange⟩
      · exact nullExponent absent
      · obtain ⟨_, _, domain⟩ := casesExponent e exp trivial
        exact (domain k integral inRange).1 bas
    simpa only [nullResult, ite_eq_left good, Std.bind_ok] using result
  · have present : exponent ≠ none := fun h => good (Or.inl h)
    have bas : base = none := missing.resolve_right present
    cases exponent with
    | none => exact False.elim (present rfl)
    | some e =>
      obtain ⟨fractional, large, _⟩ := casesExponent e rfl trivial
      simp only [nullResult, ite_eq_right good, Std.bind_assoc, Std.bind_ok]
      by_cases isInteger : ∃ k : ℤ, numberValue (stored e) = (k : ℚ)
      · obtain ⟨k, integral⟩ := isInteger
        have outOfRange : 999999999 < |k| :=
          lt_of_not_ge (fun h => good (Or.inr ⟨e, stored e, k, bas, rfl, rfl, integral, h⟩))
        exact large k integral outOfRange
      · exact fractional (fun k h => isInteger ⟨k, h⟩)

private theorem map_none_iff (x : Option Number) :
    x.map (fun n => numberValue (stored n)) = none ↔ x = none := by
  cases x <;> simp

private theorem null_inputs_congr {base₁ base₂ exponent₁ exponent₂ : Option Number}
    (base : SameOptionValue base₁ base₂) (exponent : SameOptionValue exponent₁ exponent₂) :
    NullInputs base₁ exponent₁ ↔ NullInputs base₂ exponent₂ := by
  have sameBase : base₁ = none ↔ base₂ = none :=
    (map_none_iff base₁).symm.trans ((congrArg (· = none) base).to_iff.trans (map_none_iff base₂))
  unfold SameOptionValue at exponent
  cases exponent₁ <;> cases exponent₂
  · simp [NullInputs]
  · simp at exponent
  · simp at exponent
  · have sameValue := Option.some.inj exponent
    simp [NullInputs, sameBase, sameValue]

private theorem null_result_congr (span : Span) (remaining : Usize)
    {base₁ base₂ exponent₁ exponent₂ : Option Number}
    (base : SameOptionValue base₁ base₂) (exponent : SameOptionValue exponent₁ exponent₂) :
    nullResult span base₁ exponent₁ remaining = nullResult span base₂ exponent₂ remaining := by
  classical
  have eq := null_inputs_congr base exponent
  unfold nullResult
  by_cases h : NullInputs base₁ exponent₁
  · rw [ite_eq_left h, ite_eq_left (eq.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h₂ => h (eq.mpr h₂))]

private theorem preserve_slots {α : Type} (run : Result α) (slots : WideSlots)
    (out : α × WideSlots) (ret : (do let value ← run; .ok (value, slots)) = .ok out) :
    out.2 = slots := by
  cases run with
  | ret value =>
    rw [bind_tc_ok] at ret
    exact (congrArg Prod.snd (Result.ok_injective ret)).symm
  | vis _ _ => simp only [bind_tc_vis, vis_not_ok] at ret
  | div => simp only [bind_tc_div, div_not_ok] at ret

theorem operate_null_dispatch :
  OperationTarget → ∀ slots stops span base exponent scale remaining,
    scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    (base = none ∨ exponent = none) →
    let run := operate slots stops span base exponent scale remaining
    (do let out ← run; .ok out.1) = nullResult span base exponent remaining ∧
    ∀ out, run = .ok out → out.2 = slots := by
  intro target slots stops span base exponent scale remaining hs hr missing
  dsimp only
  rw [operate_null_run target slots stops span base exponent scale remaining hs hr missing]
  exact ⟨by simp only [Std.bind_assoc, Std.bind_ok, Std.bind_pure], preserve_slots _ _⟩

theorem operate_null_representation_independent :
  OperationTarget →
  ∀ slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂ remaining,
    scale₁.val ≤ 38 → scale₂.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    (base₁ = none ∨ exponent₁ = none) → (base₂ = none ∨ exponent₂ = none) →
    SameOptionValue base₁ base₂ → SameOptionValue exponent₁ exponent₂ →
    let a := operate slots₁ stops₁ span base₁ exponent₁ scale₁ remaining
    let b := operate slots₂ stops₂ span base₂ exponent₂ scale₂ remaining
    (do let out ← a; .ok out.1) = (do let out ← b; .ok out.1) ∧
    (∀ out, a = .ok out → out.2 = slots₁) ∧ (∀ out, b = .ok out → out.2 = slots₂) := by
  intro target slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂ remaining
    hs₁ hs₂ hr missing₁ missing₂ base exponent
  dsimp only
  rw [operate_null_run target slots₁ stops₁ span base₁ exponent₁ scale₁ remaining hs₁ hr missing₁,
    operate_null_run target slots₂ stops₂ span base₂ exponent₂ scale₂ remaining hs₂ hr missing₂,
    null_result_congr span remaining base exponent]
  refine ⟨?_, preserve_slots _ _, preserve_slots _ _⟩
  change Std.bind (Std.bind _ (fun out => .ok (out, slots₁))) (fun out => .ok out.1) = _
  simp only [Std.bind_assoc, Std.bind_ok, Std.bind_pure]

end Feelite.PowerOperation

namespace Feelite.OperatorOperands

open Aeneas Aeneas.Std BoundarySpec PowerOperation
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open OperandCall.value (Value)
open feelite.number (WideSlots)

abbrev PowerResult := Result ((Ended × Usize) × WideSlots)

noncomputable def applyPower (slots : WideSlots) (calculate : Option Number → Option Number → PowerResult)
    (span : Span) (a b : Value) (remaining : Usize) : PowerResult := do
  let text ← OperandCall.syntax.ast.Op.text .Power
  if compatible .Power a b then
    let base ← Value.as_number a
    let exponent ← Value.as_number b
    calculate base exponent
  else
    let diagnostic ← mismatch span text
    .ok ((.failure diagnostic, remaining), slots)

noncomputable def power (slots : WideSlots) (stops : ℕ → Bool) (span : Span) (a b : Value)
    (scale : DecimalScale) (remaining : Usize) :=
  applyPower slots (fun x y => operate slots stops span x y scale remaining) span a b remaining

noncomputable def powerMismatch (slots : WideSlots) (span : Span) (remaining : Usize) : PowerResult := do
  let diagnostic ← mismatch span (toStr "**")
  .ok ((.failure diagnostic, remaining), slots)

theorem power_rejected :
  ∀ slots stops span a b scale remaining, compatible .Power a b = false →
    let run := power slots stops span a b scale remaining
    let expected := powerMismatch slots span remaining
    run = expected ∧
      (∀ out, run = .ok out → out.2 = slots) ∧
      (∀ out, expected = .ok out → out.2 = slots) := by
  intro slots stops span a b scale remaining bad
  dsimp only
  have eq : power slots stops span a b scale remaining = powerMismatch slots span remaining := by
    simp only [power, applyPower, powerMismatch, OperandCall.syntax.ast.Op.text,
      Std.bind_ok, bad, Bool.false_eq_true, ite_false]
  rw [eq]
  have preserves : ∀ out, powerMismatch slots span remaining = .ok out → out.2 = slots := by
    intro out ret
    exact preserve_slots (do let diagnostic ← mismatch span (toStr "**"); .ok (Ended.failure diagnostic, remaining))
      slots out (by simpa only [powerMismatch, bind_tc_eq, Std.bind_assoc, Std.bind_ok] using ret)
  exact ⟨rfl, preserves, preserves⟩

theorem power_lists :
  ∀ slots₁ slots₂ stops span (xs : OperandCall.value.Collection Value) v scale remaining,
    let a := power slots₁ stops span (.List xs) v scale remaining
    let b := power slots₂ stops span v (.List xs) scale remaining
    a = powerMismatch slots₁ span remaining ∧ b = powerMismatch slots₂ span remaining ∧
    (∀ out, a = .ok out → out.2 = slots₁) ∧ (∀ out, b = .ok out → out.2 = slots₂) := by
  intro slots₁ slots₂ stops span xs v scale remaining
  obtain ⟨a, av, _⟩ := power_rejected slots₁ stops span (.List xs) v scale remaining (lists _ _ _).1
  obtain ⟨b, bv, _⟩ := power_rejected slots₂ stops span v (.List xs) scale remaining (lists _ _ _).2
  exact ⟨a, b, av, bv⟩

theorem power_call :
  ∀ slots stops span x y scale remaining,
    power slots stops span (inject x) (inject y) scale remaining =
      operate slots stops span x y scale remaining := by
  intro slots stops span x y scale remaining
  simp only [power, applyPower, OperandCall.syntax.ast.Op.text, Std.bind_ok, allowed, ite_true, projection]

theorem power_null :
  OperationTarget → ∀ slots stops span x y scale remaining,
    scale.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    (x = none ∨ y = none) →
    power slots stops span (inject x) (inject y) scale remaining =
      (do let out ← nullResult span x y remaining; .ok (out, slots)) := by
  intro target slots stops span x y scale remaining hs hr missing
  rw [power_call]
  exact operate_null_run target slots stops span x y scale remaining hs hr missing

theorem power_null_independent :
  OperationTarget → ∀ slots₁ slots₂ stops stops' span x x' y y' s t remaining,
    s.val ≤ 38 → t.val ≤ 38 → remaining.val ≤ 2 ^ 20 →
    (x = none ∨ y = none) → SameOptionValue x x' → SameOptionValue y y' →
    let a := power slots₁ stops span (inject x) (inject y) s remaining
    let b := power slots₂ stops' span (inject x') (inject y') t remaining
    a = (do let (out, _) ← b; .ok (out, slots₁)) ∧
    (∀ out, a = .ok out → out.2 = slots₁) ∧ (∀ out, b = .ok out → out.2 = slots₂) := by
  intro target slots₁ slots₂ stops stops' span x x' y y' s t remaining hs ht hr missing base exponent
  have missing' : x' = none ∨ y' = none := by
    rcases missing with hx | hy
    · exact Or.inl ((map_none_iff x').mp (base.symm.trans ((map_none_iff x).mpr hx)))
    · exact Or.inr ((map_none_iff y').mp (exponent.symm.trans ((map_none_iff y).mpr hy)))
  dsimp only
  rw [power_null target slots₁ stops span x y s remaining hs hr missing,
    power_null target slots₂ stops' span x' y' t remaining ht hr missing',
    null_result_congr span remaining base exponent]
  exact ⟨by simp only [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair],
    preserve_slots _ _, preserve_slots _ _⟩

end Feelite.OperatorOperands

#print axioms Feelite.PowerOperation.operate_null_dispatch
#print axioms Feelite.PowerOperation.operate_null_representation_independent
#print axioms Feelite.OperatorOperands.power_rejected
#print axioms Feelite.OperatorOperands.power_lists
#print axioms Feelite.OperatorOperands.power_call
#print axioms Feelite.OperatorOperands.power_null
#print axioms Feelite.OperatorOperands.power_null_independent
