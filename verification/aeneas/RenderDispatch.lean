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
open RenderText (Bytes)
open RenderSpelling (ResultFor)
open private make from PowerDiagnostics

noncomputable section

theorem null (state : Evaluation) (span : Span) (s : Slice Value) (arg : s.val = [.Null]) :
    eval.finish_conversion state .String s span = .ok (.Ok .Null, state) := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  simp only [eval.finish_conversion, «syntax».ast.Conversion.text, render_string, len, ↓reduceIte, get,
    Std.bind_ok, eval.publication.validate, Value.numeric_domain, core.result.Result.Insts.CoreOpsTry.branch,
    Value.layout, value.LayoutUse.scalar, ValueLayout.scalar, Value.is_null, Bool.false_eq_true]

private theorem finishLeaf (lib : Library) (span : Span) (v : Value) (x : String)
    (step : let ready : StringRendering := ⟨alloc.vec.Vec.new RenderStep, "", span⟩
      ready.advance (.Value v) = .ok (RenderText.outcome ready x)) :
    ResultFor span x (render_string_loop ⟨RenderValue.one (.Value v), "", span⟩) := by
  let ready : StringRendering := ⟨alloc.vec.Vec.new RenderStep, "", span⟩
  have emitted := RenderFrames.single ready (.Value v) x step
  have popped := RenderFrames.popped lib ready (.Value v) ready.pending
    (RenderValue.one (.Value v)) rfl x emitted
  rw [show render_string_loop ⟨RenderValue.one (.Value v), "", span⟩ =
    render_string_loop ⟨RenderValue.one (.Value v), ready.text, ready.span⟩ by rfl, popped]
  simp only [ResultFor, RenderFrames.after, ready, String.utf8ByteSize_empty,
    Nat.zero_add, String.empty_append]
  split
  · exact RenderValue.finish lib.toLibrary span x (by assumption)
  · rfl

def booleanText (b : Bool) := if b then "true" else "false"

theorem boolean (lib : Library) (text : PowerDiagnostics.Text) (_c : DecimalTextRenderingPremises.Contracts)
    (state : Evaluation) (span : Span) (s : Slice Value) (b : Bool) (arg : s.val = [.Boolean b]) :
    ∃ a : Arc Str, Bytes a.val (booleanText b) ∧
      eval.finish_conversion state .String s span = .ok (.Ok (.String a), state) := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  obtain ⟨k, cap, size⟩ := RenderText.capacity
  have small : (booleanText b).utf8ByteSize ≤ 65536 := by cases b <;> decide
  have done := finishLeaf lib span (.Boolean b) (booleanText b) (by
    cases b
    · exact RenderText.write lib.toBuffer text _ _ _ (RenderFrames.literal "false" _) (by simp)
    · exact RenderText.write lib.toBuffer text _ _ _ (RenderFrames.literal "true" _) (by simp))
  rw [ResultFor, ite_eq_left small] at done
  obtain ⟨a, eq, finish⟩ := done
  refine ⟨a, eq, ?_⟩
  have ready : render_string s span =
      render_string_loop ⟨RenderValue.one (.Value (.Boolean b)), "", span⟩ := by
    simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
      Value.numeric_domain, core.result.Result.Insts.CoreOpsTry.branch, Value.layout, value.LayoutUse.scalar,
      ValueLayout.scalar, Value.is_null, Bool.false_eq_true, cap, lift, Std.uncurry_apply_pair, lib.reserved size]
    exact congrArg (fun a => Std.bind a (fun pending =>
      render_string_loop ⟨pending, "", span⟩)) (RenderValue.push (.Value (.Boolean b))) |>.trans (Std.bind_ok _ _)
  simp only [eval.finish_conversion, «syntax».ast.Conversion.text, len, ↓reduceIte, get, ready, finish, Std.bind_ok]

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
  ⟨⟨1#usize, n, n⟩, 1#usize, value.Kinds.EMPTY, value.Kinds.EMPTY, false, none⟩

def Paid (state : Evaluation) (span : Span) (s : Slice Value) (stop : Bool)
    (cost : Nat) (outcome : Result RenderCharge.Reply → Prop) : Prop :=
  let run := eval.finish_conversion state .String s span
  ∃ u : Usize, u.val = cost ∧
    match RoundedPowerDriver.spend stop state.operations u with
    | .inl left =>
      ∃ reply, run = .ok (reply, {state with operations := left}) ∧
        outcome (.ok reply)
    | .inr e =>
      ∃ f, run = .ok (.Err f, state) ∧
        PowerBinary.reports span (toStr "string") (.Err f) (PowerOperation.ended e)

theorem string (lib : Library) (access : Access) (text : PowerDiagnostics.Text)
    (_c : DecimalTextRenderingPremises.Contracts) (opt : OptionResult) (state : Evaluation)
    (span : Span) (s : Slice Value) (a : Arc Str) (x : String) (stop : Bool)
    (arg : s.val = [.String a]) (same : Bytes a.val x)
    (test : x.utf8ByteSize / 256 ≠ 0 → Checked state stop) :
    Paid state span s stop (x.utf8ByteSize / 256) (ResultFor span x) := by
  obtain ⟨n, read, size⟩ := lib.size a.val
  have bytes : n.val = x.utf8ByteSize := by
    have eq := congrArg List.length same
    simp [String.toUTF8_eq_toByteArray, String.size_toByteArray] at eq
    exact size.trans eq
  have cost : RenderCharge.amount (stringLayout n) = x.utf8ByteSize / 256 := by
    simp [RenderCharge.amount, stringLayout, bytes]
  have view : Value.layout (.String a) = .ok (stringLayout n) := by
    simp only [Value.layout, lib.view, read, Std.bind_ok, value.LayoutUse.scalar, ValueLayout.scalar,
      stringLayout]
  rw [← cost] at test ⊢
  have paid := RenderCharge.paid access text opt state span s (.String a) (stringLayout n) stop
    (.string a) view arg test (ResultFor span x)
  have render : ∃ reply, render_string s span = .ok reply ∧ ResultFor span x (.ok reply) := by
    obtain ⟨len, get⟩ := RenderValue.argument arg
    obtain ⟨k, cap, size⟩ := RenderText.capacity
    have ready : render_string s span =
        render_string_loop ⟨RenderValue.one (.Value (.String a)), "", span⟩ := by
      simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
        Value.numeric_domain, core.result.Result.Insts.CoreOpsTry.branch, view, stringLayout,
        Value.is_null, Bool.false_eq_true, cap, lift, Std.uncurry_apply_pair, lib.reserved size]
      exact congrArg (fun a => Std.bind a (fun pending =>
        render_string_loop ⟨pending, "", span⟩)) (RenderValue.push (.Value (.String a))) |>.trans (Std.bind_ok _ _)
    have done := finishLeaf lib span (.String a) x (by
      simp only [StringRendering.advance, lib.view, Std.bind_ok]
      exact RenderText.write lib.toBuffer text _ _ _ same (by simp))
    rw [← ready] at done
    unfold ResultFor at done ⊢
    split at done
    · obtain ⟨v, hv, eq⟩ := done
      exact ⟨_, eq, by rw [ite_eq_left (by assumption)]; exact ⟨v, hv, rfl⟩⟩
    · exact ⟨_, done, by rw [ite_eq_right (by assumption)]⟩
  obtain ⟨units, cost, result⟩ := paid (fun _ => render)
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
      ∃ a : Arc Str, Bytes a.val (booleanText b) ∧ run = .ok (.Ok (.String a), state)) ∧
    (∀ (a : Arc Str) (x : String) (stop : Bool), s.val = [.String a] → Bytes a.val x →
      (x.utf8ByteSize / 256 ≠ 0 → Checked state stop) →
      Paid state span s stop (x.utf8ByteSize / 256) (ResultFor span x))

theorem arguments : Checks.arguments := by
  intro lib access text c opt state span s
  exact ⟨arity text state span s, null state span s, boolean lib text c.contracts state span s,
    string lib access text c.contracts opt state span s⟩

end
end Feelite.RenderDispatch

#print axioms Feelite.RenderDispatch.arguments
