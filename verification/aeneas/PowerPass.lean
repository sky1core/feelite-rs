import PowerCharge
import PowerBudgetInputs

namespace Feelite.PowerBinary

open Aeneas Aeneas.Std ControlFlow
open PowerBudgetExtract.eval.state (Evaluation)
open PowerDiagnostics (Text)
open PowerAccountSpend (Checked OptionResult)
open PowerOperation (ended)
open RoundedPowerDriver (Ended spend)
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open feelite.number (WideSlots)
open RoundedPowerDriver (LoopState)
open BinaryExtract.eval (operate_binary_loop)
open private bind_result from PowerBudgetInputs

private theorem twice {p q : PowerPrecision}
    (h : feelite.feelite_decnum.rounded_power.PowerPrecision.doubled p = .ok q) :
    q.val = 2 * p.val := by
  simp only [feelite.feelite_decnum.rounded_power.PowerPrecision.doubled, Std.bind_pure] at h
  change UScalar.tryMk .Usize (p.val * 2) = .ok q at h
  unfold UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · simp only [Result.ofOption, Result.ok.injEq] at h
    subst q
    simp [Nat.mul_comm]
  · simp [Result.ofOption] at h

abbrev Step := ControlFlow LoopState ((Ended × Usize) × WideSlots)

theorem pass (text : Text) (opt : OptionResult)
    {s : Evaluation} {stops : ℕ → Bool} {span : Span} {ops : PowerOperands}
    {i : ℕ} {p : PowerPrecision} {event : Step} (test : Checked s (stops i))
    (run : LinkedPower.pass stops span ops (i, s.operations, p, s.wide_slots) = .ok event) :
    let body := operate_binary_loop.body span (toStr "**") ops s.input s.wide_slots s.context
      s.callbacks s.automatic_scale s.division_mode s.operations s.memory_remaining s.warnings p
    match event with
    | .cont (j, left, next, out) => j = i + 1 ∧ next.val = 2 * p.val ∧
        body = .ok (cont (s.input, out, s.context, s.callbacks, s.automatic_scale,
          s.division_mode, left, s.memory_remaining, s.warnings, next))
    | .done ((e, left), out) => ∃ reply,
        body = .ok (done (reply, {s with operations := left, wide_slots := out})) ∧
        reports span (toStr "**") reply (ended e) := by
  unfold LinkedPower.pass RoundedPowerDriver.passWith at run
  obtain ⟨⟨count, width⟩, bound, rest⟩ := bind_result run
  obtain ⟨blocks, wide, rest⟩ := bind_result rest
  obtain ⟨units, product, rest⟩ := bind_result rest
  have debit := charge text opt s span (toStr "**") units (stops i) (fun _ => test)
  dsimp only at bound rest ⊢
  cases spent : spend (stops i) s.operations units with
  | inr e =>
    simp only [spent] at rest debit
    obtain ⟨f, failure, stopped, cast, observed⟩ := debit
    have eq := Result.ok_injective rest
    subst event
    refine ⟨.Err failure, ?_, observed⟩
    unfold convert at cast
    simp only [operate_binary_loop.body, bound, Std.uncurry_apply_pair, wide, product,
      stopped, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      cast, Std.bind_ok]
  | inl left =>
    simp only [spent] at rest debit
    unfold RoundedPowerDriver.settleWith at rest
    obtain ⟨⟨stage, out⟩, result, rest⟩ := bind_result rest
    rcases stage with ((n | _) | f)
    · have eq := Result.ok_injective rest
      subst event
      refine ⟨.Ok (.Number n), ?_, rfl⟩
      simp only [operate_binary_loop.body, bound, Std.uncurry_apply_pair, wide, product,
        debit, core.result.Result.Insts.CoreOpsTry.branch, result, Std.bind_ok]
    · obtain ⟨next, doubled, finish⟩ := bind_result rest
      have eq := Result.ok_injective finish
      subst event
      refine ⟨rfl, twice doubled, ?_⟩
      simp only [operate_binary_loop.body, bound, Std.uncurry_apply_pair, wide, product,
        debit, core.result.Result.Insts.CoreOpsTry.branch, result, doubled, Std.bind_ok]
    · have eq := Result.ok_injective rest
      subst event
      refine ⟨.Err f, ?_, rfl⟩
      simp only [operate_binary_loop.body, bound, Std.uncurry_apply_pair, wide, product,
        debit, result, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok]

end Feelite.PowerBinary

#print axioms Feelite.PowerBinary.pass
