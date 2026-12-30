import BoundaryPowerSpec
import NumberStorageProof

namespace Feelite.PowerOperation

open Aeneas Aeneas.Std
open BoundaryPowerSpec (Number Span DecimalScale PowerRequest PowerOperands)
open feelite.number (WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

def directRequest : BoundaryPowerSpec.Outcome Number → BoundaryPowerSpec.Outcome PowerRequest
  | .Ok n => .Ok (.Ready (some n))
  | .Err f => .Err f

noncomputable def certifyOrZero (span : Span) (scale : DecimalScale) (s : WideSlots) (operand : FixedExactDecimal) (magnitude : U32) (inverse : Bool) :
    Result (BoundaryPowerSpec.Outcome PowerRequest × WideSlots) := do
  let o ← feelite.feelite_decnum.positive_decimal.PositiveDecimal.magnitude operand
  match o with
  | none =>
    if inverse then
      let f ← feelite.eval.numeric.PowerDomainError.failure .ZeroNegative span
      .ok (.Err f, s)
    else
      let n ← feelite.number.Number.from_u64 0#u64
      .ok (.Ok (.Ready (some n)), s)
  | some positive =>
    if operand.negative then
      let i ← feelite.feelite_decnum.rounded_power.PowerExponent.get magnitude
      let i1 ← Std.lift (i &&& 1#u32)
      .ok (.Ok (.Certify ⟨positive, magnitude, scale, inverse, i1 != 0#u32⟩), s)
    else
      .ok (.Ok (.Certify ⟨positive, magnitude, scale, inverse, false⟩), s)

theorem prepare_power_frame {slots next : WideSlots} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {result : BoundaryPowerSpec.Outcome PowerRequest}
    (run : feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (result, next)) :
    (next = slots ∧ ∀ fresh,
      feelite.eval.numeric.prepare_power fresh span base exponent scale = .ok (result, fresh)) ∨
    (∃ d r, result = directRequest r ∧
      feelite.eval.numeric.store_exact slots span (toStr "**") (.Narrow d) = .ok (r, next) ∧
      ∀ fresh out, feelite.eval.numeric.store_exact fresh span (toStr "**") (.Narrow d) = .ok (r, out) →
        feelite.eval.numeric.prepare_power fresh span base exponent scale = .ok (result, out)) := by
  unfold feelite.eval.numeric.prepare_power at run ⊢
  cases exponent with
  | none =>
    cases Result.ok_injective run
    exact Or.inl ⟨rfl, fun _ => rfl⟩
  | some e =>
    obtain ⟨_, decoded, run⟩ := NumberStorageProof.bind_returned run
    obtain ⟨r, mapped, run⟩ := NumberStorageProof.bind_returned run
    simp only [decoded, mapped, Std.bind_ok]
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run ⊢
      obtain ⟨_, residual, run⟩ := NumberStorageProof.bind_returned run
      cases Result.ok_injective run
      exact Or.inl ⟨rfl, fun _ => by simp only [residual, Std.bind_ok]⟩
    | Ok exp =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run ⊢
      cases base with
      | none =>
        cases Result.ok_injective run
        exact Or.inl ⟨rfl, fun _ => rfl⟩
      | some b =>
        have ordinary_frame {operand magnitude inverse}
            (after : certifyOrZero span scale slots operand magnitude inverse = .ok (result, next)) :
            next = slots ∧ ∀ fresh, certifyOrZero span scale fresh operand magnitude inverse = .ok (result, fresh) := by
          dsimp only [certifyOrZero] at after ⊢
          obtain ⟨positive, call, tail⟩ := NumberStorageProof.bind_returned after
          simp only [call, Std.bind_ok]
          cases positive with
          | none =>
            cases inverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at tail ⊢ <;>
              obtain ⟨_, returned, tail⟩ := NumberStorageProof.bind_returned tail <;>
              cases Result.ok_injective tail <;>
              exact ⟨rfl, fun _ => by simp only [returned, Std.bind_ok]⟩
          | some pos =>
            cases h : operand.negative <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at tail ⊢
            · cases Result.ok_injective tail; exact ⟨rfl, fun _ => rfl⟩
            · obtain ⟨_, returned, tail⟩ := NumberStorageProof.bind_returned tail
              simp only [Std.lift, Std.bind_ok] at tail
              cases Result.ok_injective tail
              exact ⟨rfl, fun _ => by simp only [returned, Std.lift, Std.bind_ok]⟩
        cases exp with
        | Zero =>
          obtain ⟨_, operand, run⟩ := NumberStorageProof.bind_returned run
          obtain ⟨zero, isZero, run⟩ := NumberStorageProof.bind_returned run
          simp only [operand, isZero, Std.bind_ok]
          cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢ <;>
            obtain ⟨_, returned, run⟩ := NumberStorageProof.bind_returned run <;>
            cases Result.ok_injective run <;>
            exact Or.inl ⟨rfl, fun _ => by simp only [returned, Std.bind_ok]⟩
        | Nonzero m inv =>
          cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
          · obtain ⟨_, operand, run⟩ := NumberStorageProof.bind_returned run
            obtain ⟨narrow, call, run⟩ := NumberStorageProof.bind_returned run
            simp only [operand, call, Std.bind_ok]
            cases narrow with
            | none =>
              obtain ⟨operand, fixed, run⟩ := NumberStorageProof.bind_returned run
              simp only [fixed, Std.bind_ok]
              exact Or.inl (ordinary_frame (operand := operand) (magnitude := m) (inverse := false) run)
            | some exactResult =>
              cases exactResult with
              | Err _ =>
                obtain ⟨_, returned, run⟩ := NumberStorageProof.bind_returned run
                cases Result.ok_injective run
                exact Or.inl ⟨rfl, fun _ => by simp only [returned, Std.bind_ok]⟩
              | Ok d =>
                obtain ⟨⟨r, out⟩, stored, run⟩ := NumberStorageProof.bind_returned run
                cases r with
                | Ok _ =>
                  simp only [Std.uncurry_apply_pair, Std.bind_ok] at run
                  cases Result.ok_injective run
                  exact Or.inr ⟨d, _, rfl, stored, fun _ _ fresh => by
                    simp only [fresh, Std.bind_ok, Std.uncurry_apply_pair]⟩
                | Err f =>
                  simp only [Std.uncurry_apply_pair, Std.bind_ok] at run
                  obtain ⟨_, residual, run⟩ := NumberStorageProof.bind_returned run
                  cases Result.ok_injective run
                  have err : Result.ok (.Err f : BoundaryPowerSpec.Outcome PowerRequest) = .ok result := by
                    simpa only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from, Std.bind_ok, Std.bind_tc_ok] using residual
                  exact Or.inr ⟨d, .Err f, (Result.ok_injective err).symm, stored,
                    fun _ _ fresh => by
                      simp only [fresh, Std.bind_ok, Std.uncurry_apply_pair, residual]⟩
          · obtain ⟨operand, fixed, run⟩ := NumberStorageProof.bind_returned run
            simp only [fixed, Std.bind_ok]
            exact Or.inl (ordinary_frame (operand := operand) (magnitude := m) (inverse := true) run)

theorem certify_slots_eq {slots next : WideSlots} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {operands : PowerOperands}
    (run : feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (.Ok (.Certify operands), next)) :
    next = slots := by
  rcases prepare_power_frame run with ⟨same, _⟩ | ⟨_, r, impossible, _, _⟩
  · exact same
  · cases r <;> cases impossible

end Feelite.PowerOperation
