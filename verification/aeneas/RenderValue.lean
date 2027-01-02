import RenderText
import DecimalConversion
import RestatementView

namespace Feelite.RenderValue

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop render_string)
open RenderExtract.value (Value)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.number (Number)
open RestatementView
open feelite.number.render_segments (DigitDomain)
open feelite.diagnostic (Span)
open feelite.eval.failure (EvaluationFailure)
open RenderText (Buffer Bytes limit AppendsReturn Continues writeCalls appendCalls)
open PowerBudgetExtract.eval.state (Evaluation)
open PublicClassificationSpecIndependent (signedValue Publishable Allowed)
open DecimalTextRenderingSpec (Plain)
open private make from PowerDiagnostics
open private read_domain from DecimalTextRenderingHost

noncomputable section

def one (step : RenderStep) : alloc.vec.Vec RenderStep := alloc.vec.Vec.from [step] (by simp; scalar_tac)

structure Library : Prop extends Buffer where
  pop : ∀ (v : alloc.vec.Vec RenderStep) step (rest : alloc.vec.Vec RenderStep),
    v.val = rest.val ++ [step] →
    alloc.vec.Vec.pop alloc.alloc.Global v = .ok (some step, rest)
  done : alloc.vec.Vec.pop alloc.alloc.Global (alloc.vec.Vec.new RenderStep) =
    .ok (none, alloc.vec.Vec.new RenderStep)
  empty : alloc.string.String.new = .ok ""
  borrow : ∀ x : String, x.utf8ByteSize ≤ Usize.max →
    ∃ s, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x = .ok s ∧ Bytes s x
  share : ∀ (s : Str) (a : Arc Str),
    alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str.from s = .ok a → a.val = s
  debit : ∀ (v : Usize) args, PowerBudgetExtract.core.option.Option.ok_or_else
    BinaryExtract.eval.state.Evaluation.spend_memory.closure.Insts.CoreOpsFunctionFnOnceTupleDiagnostic
    (some v) args = .ok (.Ok v)
  success : core.result.Result.err (core.result.Result.Ok () :
    core.result.Result Unit DigitDomain) = .ok none
  error : ∀ d : DigitDomain, core.result.Result.err
    (core.result.Result.Err d : core.result.Result Unit DigitDomain) = .ok (some d)

theorem push (step : RenderStep) : alloc.vec.Vec.push (alloc.vec.Vec.new RenderStep) step = .ok (one step) := by
  unfold alloc.vec.Vec.push
  dsimp only
  rw [dite_eq_left (by simp [alloc.vec.Vec.new]; scalar_tac)]
  rfl

abbrev Packet := core.result.Result Value EvaluationFailure × Evaluation

def ShareReturns (x : String) : Prop :=
  ∃ (s : Str) (a : Arc Str),
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x = .ok s ∧
    alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str.from s = .ok a

def ResultFor (state : Evaluation) (span : Span) (x : String) (calls : List (String × Str))
    (run : Result Packet) : Prop :=
  if x.utf8ByteSize ≤ min state.memory_remaining.val RenderText.byteCeiling then
    Run (AppendsReturn calls ∧ ShareReturns x) run (fun packet =>
      ∃ (a : Arc Str) (left : Usize), Bytes a.val x ∧
        left.val = state.memory_remaining.val - x.utf8ByteSize ∧
        packet = (.Ok (.String a), {state with memory_remaining := left}))
  else Continues (AppendsReturn calls) run (.ok (.Err (.Failure (limit span)), state))

theorem finish (lib : Library) (state : Evaluation) (span : Span) (x : String)
    (small : x.utf8ByteSize ≤ min state.memory_remaining.val RenderText.byteCeiling) :
    ResultFor state span x []
      (render_string_loop span state ⟨alloc.vec.Vec.new RenderStep, x, span, state.memory_remaining⟩) := by
  have cap : state.memory_remaining.val ≤ Usize.max := by scalar_tac
  have withinMemory := small.trans (min_le_left _ _)
  obtain ⟨s, read, same⟩ := lib.borrow x (withinMemory.trans cap)
  obtain ⟨n, len, counted⟩ := lib.size s
  rw [RenderText.length same] at counted
  have fits : n.val ≤ state.memory_remaining.val := counted ▸ withinMemory
  obtain ⟨left, sub, value⟩ := DivisionProof.checked
    (Usize.sub_spec (x := state.memory_remaining) (y := n) fits)
  have checked : Usize.checked_sub state.memory_remaining n = some left := by
    unfold Usize.checked_sub core.num.checked_sub_UScalar
    rw [sub]
    rfl
  simp only [ResultFor, ite_eq_left small, AppendsReturn, true_and]
  have debit := lib.debit left (span, toStr "string")
  have spend : BinaryExtract.eval.state.Evaluation.spend_memory state span (toStr "string") n =
      .ok (.Ok (), {state with memory_remaining := left}) := by
    simp only [BinaryExtract.eval.state.Evaluation.spend_memory, lift, checked,
      Std.bind_ok, debit, core.result.Result.Insts.CoreOpsTry.branch]
  rw [render_string_loop, loop.eq_1]
  simp only [render_string_loop.body, lib.done, Std.uncurry_apply_pair, Std.bind_ok, read,
    eval.state.Evaluation.string, len, eval.state.Evaluation.spend_memory, spend,
    core.result.Result.Insts.CoreOpsTry.branch, core.convert.IntoFrom.into]
  simp only [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
  constructor
  · intro packet returned
    obtain ⟨a, share, output⟩ := NumberStorageProof.bind_returned returned
    have eq := lib.share s a share
    exact ⟨a, left, eq ▸ same, value.1.trans (by rw [counted]), Result.ok_injective output.symm⟩
  · rintro ⟨slice, a, borrowed, share⟩
    have eq := Result.ok_injective (borrowed.symm.trans read)
    cases eq
    exact ⟨(.Ok (.String a), {state with memory_remaining := left}), by simp only [share, Std.bind_ok]⟩

theorem single (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts)
    (state : Evaluation) (span : Span) (n : Number)
    (hp : Publishable (RestatementView.value (stored n).1)) (reads : IsNarrow n ∨ WideReads) :
    ∃ (codes : List Nat) (s : Str), Plain (RestatementView.value (stored n).1) codes ∧
      Bytes s (String.ofList (codes.map Char.ofNat)) ∧
      let ready : StringRendering := ⟨alloc.vec.Vec.new RenderStep, "", span, state.memory_remaining⟩
      let x := String.ofList (codes.map Char.ofNat)
      ResultFor state span x (writeCalls ready s x)
        (render_string_loop span state {ready with pending := one (.Value (.Number n))}) := by
  let ready : StringRendering := ⟨alloc.vec.Vec.new RenderStep, "", span, state.memory_remaining⟩
  obtain ⟨codes, s, plain, _, bytes, step⟩ := RenderText.number lib.toBuffer text c ready n (by simp [ready]) hp reads
  refine ⟨codes, s, plain, bytes, ?_⟩
  have pop := lib.pop (one (.Value (.Number n))) (.Value (.Number n)) (alloc.vec.Vec.new RenderStep) rfl
  simp only [RenderText.outcome, writeCalls, appendCalls, RenderText.capacity, ready,
    String.utf8ByteSize_empty, Nat.zero_add, String.empty_append] at step
  dsimp only
  rw [render_string_loop, loop.eq_1]
  simp only [render_string_loop.body, pop, Std.uncurry_apply_pair, Std.bind_ok]
  split at step
  · rename_i h
    unfold ResultFor
    simp only [writeCalls, appendCalls, RenderText.capacity, String.utf8ByteSize_empty, Nat.zero_add, ite_eq_left h]
    apply Continues.run (next := render_string_loop span state {ready with text := String.ofList (codes.map Char.ofNat)})
    · intro packet
      simp only [Std.bind_assoc, step.bind, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
      rfl
    · simpa only [ResultFor, ite_eq_left h, AppendsReturn, true_and] using finish lib state span _ h
  · rename_i h
    simp only [writeCalls, appendCalls, RenderText.capacity, String.utf8ByteSize_empty, Nat.zero_add, ite_eq_right h, ResultFor]
    intro packet
    simp only [Std.bind_assoc, step.bind, Std.bind_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      Std.bind_tc_eq, Std.bind_ok]

theorem argument {s : Slice Value} {v : Value} (h : s.val = [v]) :
    Slice.len s = 1#usize ∧ Slice.index_usize s 0#usize = .ok v := by
  obtain ⟨x, run, eq⟩ := DivisionProof.checked (Slice.index_usize_spec s 0#usize (by simp [h]))
  rw [eq] at run
  exact ⟨UScalar.eq_of_val_eq (by rw [Slice.len_val]; change s.val.length = 1; rw [h]; rfl), by simpa [h] using run⟩

theorem enter (lib : Library) (state : Evaluation) (span : Span) (s : Slice Value) (n : Number)
    (arg : s.val = [.Number n]) (ok : n.public_domain = .ok (.Ok ())) :
    render_string s span state =
      render_string_loop span state ⟨one (.Value (.Number n)), "", span, state.memory_remaining⟩ := by
  obtain ⟨len, get⟩ := argument arg
  simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
    Value.numeric_domain, ok, lib.success,
    core.result.Result.Insts.CoreOpsTry.branch, Value.layout, value.LayoutUse.scalar,
    value.ValueLayout.scalar, Value.is_null, Bool.false_eq_true]
  obtain ⟨_, two, _⟩ := DivisionProof.checked
    (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  simp only [two, Std.bind_ok, alloc.vec.Vec.with_capacity, push, lib.empty,
    eval.state.Evaluation.memory_remaining, BinaryExtract.eval.state.Evaluation.impl.memory_remaining]

theorem call (state : Evaluation) (span : Span) (s : Slice Value) (n : Number)
    (arg : s.val = [.Number n]) :
    eval.finish_conversion state .String s span = render_string s span state := by
  obtain ⟨len, get⟩ := argument arg
  simp only [eval.finish_conversion, «syntax».ast.Conversion.text, len, ↓reduceIte, get, Std.bind_ok]

theorem rejected (lib : Library) (text : PowerDiagnostics.Text) (state : Evaluation) (span : Span) (s : Slice Value)
    (n : Number) (d : DigitDomain) (arg : s.val = [.Number n]) (bad : n.public_domain = .ok (.Err d)) :
    ∃ message, render_string s span state =
      .ok (.Err (PowerDiagnostics.numeric span (toStr "string") (toStr "NUMBER_OVERFLOW") message), state) := by
  obtain ⟨len, get⟩ := argument arg
  simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
    Value.numeric_domain, bad, lib.error]
  cases d
  all_goals
    simp only [number.DigitDomain.diagnostic_fields, feelite.number.NUMERIC_RANGE_MESSAGE,
      Std.bind_ok, Std.uncurry_apply_pair]
    simp only [make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
      text.2.1, feelite.diagnostic.Diagnostic.with_cause, feelite.eval.failure.semantic_stop,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, PowerDiagnostics.numeric, feelite.eval.numeric.NUMERIC_CAUSE,
      Std.bind_tc_eq, Std.bind_ok]
    exact ⟨_, rfl⟩

def Checks.number : Prop :=
  Library → PowerDiagnostics.Text → DecimalConversion.Calls →
  ∀ (state : Evaluation) (span : Span) (s : Slice Value) (n : Number),
    s.val = [.Number n] → Allowed (RestatementView.value (stored n).1) (stored n).2 →
    (IsNarrow n ∨ WideReads) →
    let run := eval.finish_conversion state .String s span
    (Publishable (RestatementView.value (stored n).1) →
      ∃ (codes : List Nat) (s : Str), Plain (RestatementView.value (stored n).1) codes ∧
        Bytes s (String.ofList (codes.map Char.ofNat)) ∧
        let ready : StringRendering := ⟨alloc.vec.Vec.new RenderStep, "", span, state.memory_remaining⟩
        let x := String.ofList (codes.map Char.ofNat)
        ResultFor state span x (writeCalls ready s x) run) ∧
    (¬ Publishable (RestatementView.value (stored n).1) →
      ∃ msg, run = .ok (.Err (PowerDiagnostics.numeric span (toStr "string")
        (toStr "NUMBER_OVERFLOW") msg), state))

theorem number : Checks.number := by
  intro lib text c state span s n arg valid reads
  have domain := read_domain n (fun wide => reads.resolve_left wide)
  dsimp only
  rw [call state span s n arg]
  constructor
  · intro fits
    have ok := PublicClassificationSpecIndependent.allowed_publishable _ _ fits valid
    rw [enter lib state span s n arg (domain.trans (congrArg Result.ok ok))]
    exact single lib text c.contracts state span n fits reads
  intro bad
  cases h : (stored n).2 with
  | Ok u =>
    cases u
    rw [h] at valid
    exact (bad valid).elim
  | Err d =>
    exact rejected lib text state span s n d arg (domain.trans (congrArg Result.ok h))

end
end Feelite.RenderValue

#print axioms Feelite.RenderValue.number
