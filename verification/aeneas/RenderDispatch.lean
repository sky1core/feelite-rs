import RenderCharge
import Batteries.Tactic.OpenPrivate

namespace Feelite.RenderDispatch

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.value (Value ValueLayout)
open RenderExtract.eval.conversion (StringRendering RenderStep render_string render_string_loop)
open RenderExtract.alloc.rcs.arc (Arc)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerAccountSpend (Checked OptionResult)
open feelite.diagnostic (Span)
open feelite.eval.failure (EvaluationFailure)
open RenderCharge (Access)
open RenderFrames (Library)
open RenderText (Bytes appendCalls)
open RenderSpelling (ResultFor booleanText booleanCalls)
open private make from PowerDiagnostics

noncomputable section

theorem null (state : Evaluation) (span : Span) (s : Slice Value) (arg : s.val = [.Null]) :
    eval.finish_conversion state .String s span = .ok (.Ok .Null, state) := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  simp only [eval.finish_conversion, «syntax».ast.Conversion.text, render_string, len, ↓reduceIte, get,
    Std.bind_ok, eval.publication.validate, Value.numeric_domain, core.result.Result.Insts.CoreOpsTry.branch,
    Value.layout, value.LayoutUse.scalar, ValueLayout.scalar, Value.is_null, Bool.false_eq_true]

theorem boolean (lib : Library) (text : PowerDiagnostics.Text) (c : DecimalTextRenderingPremises.Contracts)
    (state : Evaluation) (span : Span) (s : Slice Value) (b : Bool) (arg : s.val = [.Boolean b]) :
    ResultFor state span (booleanText b) (booleanCalls b) (eval.finish_conversion state .String s span) := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  obtain ⟨_, two, _⟩ := DivisionProof.checked
    (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  simp only [eval.finish_conversion, «syntax».ast.Conversion.text, len, ↓reduceIte, get, Std.bind_ok,
    render_string, eval.publication.validate, Value.numeric_domain, core.result.Result.Insts.CoreOpsTry.branch,
    Value.layout, value.LayoutUse.scalar, ValueLayout.scalar, Value.is_null, Bool.false_eq_true,
    two, alloc.vec.Vec.with_capacity, RenderValue.push, lib.empty,
    eval.state.Evaluation.memory_remaining, BinaryExtract.eval.state.Evaluation.impl.memory_remaining]
  exact RenderSpelling.finish lib text c state span _ _ (.bool b) (by scalar_tac)
    (fun wide => by cases wide)

def arityError (span : Span) : EvaluationFailure :=
  .SemanticStop ⟨span, .Borrowed (toStr "INVALID_ARITY"), toStr "string",
    toStr "the call has an unsupported number of arguments", none, toStr ""⟩

theorem arity (text : PowerDiagnostics.Text) (state : Evaluation) (span : Span) (s : Slice Value)
    (bad : s.val.length ≠ 1) : eval.finish_conversion state .String s span = .ok (.Err (arityError span), state) := by
  have len : s.len ≠ 1#usize := by
    intro he
    have eq := congrArg UScalar.val he
    rw [Slice.len_val] at eq
    exact bad eq
  simp only [eval.finish_conversion, «syntax».ast.Conversion.text, render_string, len, ite_false,
    eval.failure.arity_error, make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
    text.2.1, feelite.eval.failure.semantic_stop, arityError]

def stringLayout (n : Usize) : ValueLayout :=
  ⟨⟨1#usize, n⟩, 1#usize, value.Kinds.EMPTY, value.Kinds.EMPTY, false, none⟩

def Paid (state : Evaluation) (span : Span) (s : Slice Value) (stop : Bool)
    (cost : Nat) (outcome : Evaluation → Result RenderValue.Packet → Prop) : Prop :=
  let run := eval.finish_conversion state .String s span
  ∃ u : Usize, u.val = cost ∧
    match RoundedPowerDriver.spend stop state.operations u with
    | .inl left =>
      outcome {state with operations := left} run
    | .inr e =>
      ∃ f, run = .ok (.Err f, state) ∧
        PowerBinary.reports span (toStr "string") (.Err f) (PowerOperation.ended e)

def stringCost (x : String) : Nat :=
  if x.utf8ByteSize = Usize.max then Usize.max else x.utf8ByteSize / 256

theorem string (lib : Library) (access : Access) (text : PowerDiagnostics.Text)
    (c : DecimalTextRenderingPremises.Contracts) (opt : OptionResult) (state : Evaluation)
    (span : Span) (s : Slice Value) (a : Arc Str) (x : String) (stop : Bool)
    (arg : s.val = [.String a]) (same : Bytes a.val x)
    (test : stringCost x ≠ 0 → Checked state stop) :
    Paid state span s stop (stringCost x) (fun t => ResultFor t span x (appendCalls a.val x)) := by
  obtain ⟨n, read, size⟩ := lib.size a.val
  have bytes : n.val = x.utf8ByteSize := size.trans (RenderText.length same)
  have cost : RenderCharge.amount (stringLayout n) = stringCost x := by
    have one : Usize.max ≠ 1 := by scalar_tac
    simp [RenderCharge.amount, BinaryText.unitCount, stringLayout, bytes, stringCost, one]
  have view : Value.layout (.String a) = .ok (stringLayout n) := by
    simp only [Value.layout, lib.view, read, Std.bind_ok, value.LayoutUse.scalar, ValueLayout.scalar,
      stringLayout]
  rw [← cost] at test ⊢
  have paid := RenderCharge.paid access text opt state span s (.String a) (stringLayout n) stop
    (.string a) view arg test (fun t => ResultFor t span x (appendCalls a.val x))
  have render (t : Evaluation) : ResultFor t span x (appendCalls a.val x) (render_string s span t) := by
    obtain ⟨len, get⟩ := RenderValue.argument arg
    obtain ⟨_, two, _⟩ := DivisionProof.checked
      (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    have ready : render_string s span t =
        render_string_loop span t ⟨RenderValue.one (.Value (.String a)), "", span, t.memory_remaining⟩ := by
      simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate, Value.numeric_domain,
        core.result.Result.Insts.CoreOpsTry.branch, view, stringLayout, Value.is_null, Bool.false_eq_true,
        two, alloc.vec.Vec.with_capacity, RenderValue.push, lib.empty,
        eval.state.Evaluation.memory_remaining, BinaryExtract.eval.state.Evaluation.impl.memory_remaining]
    rw [ready]
    exact RenderSpelling.finish lib text c t span _ _ (.string same) (by scalar_tac)
      (fun wide => by cases wide)
  obtain ⟨units, cost, result⟩ := paid (fun t _ => render t)
  refine ⟨units, cost, ?_⟩
  cases charge : RoundedPowerDriver.spend stop state.operations units with
  | inl _ =>
    rw [charge] at result
    exact result (fun _ _ wide => by cases wide)
  | inr _ =>
    rw [charge] at result
    exact result

def Checks.arguments : Prop :=
  Library → Access → PowerDiagnostics.Text → DecimalConversion.Calls → OptionResult →
  ∀ (state : Evaluation) (span : Span) (s : Slice Value),
    let run := eval.finish_conversion state .String s span
    (s.val.length ≠ 1 → run = .ok (.Err (arityError span), state)) ∧
    (s.val = [.Null] → run = .ok (.Ok .Null, state)) ∧
    (∀ b, s.val = [.Boolean b] →
      ResultFor state span (booleanText b) (booleanCalls b) run) ∧
    (∀ (a : Arc Str) (x : String) (stop : Bool), s.val = [.String a] → Bytes a.val x →
      (stringCost x ≠ 0 → Checked state stop) →
      Paid state span s stop (stringCost x) (fun t => ResultFor t span x (appendCalls a.val x)))

theorem arguments : Checks.arguments := by
  intro lib access text c opt state span s
  exact ⟨arity text state span s, null state span s, boolean lib text c.contracts state span s,
    string lib access text c.contracts opt state span s⟩

end
end Feelite.RenderDispatch

#print axioms Feelite.RenderDispatch.arguments
