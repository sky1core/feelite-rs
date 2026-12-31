import RenderSpelling
import Batteries.Tactic.OpenPrivate

namespace Feelite.RenderNested

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop)
open RenderExtract.value (Value Entry Collection CollectionBacking)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.eval.failure (EvaluationFailure)
open feelite.diagnostic (Span)
open PowerBudgetExtract.eval.state (Evaluation)
open RenderText (Bytes limit)
open RenderCharge (ContainsWide)
open RestatementView (WideReads)

noncomputable section

open RenderFrames (Library forward)
open RenderSpelling (ResultFor Spells Printable)
open RenderExtract.eval.conversion (render_string)
open RenderExtract.value (ValueLayout)
open feelite.number.render_segments (DigitDomain)
open private make from PowerDiagnostics

inductive Root : Value → ValueLayout → Prop where
  | list (c : Collection Value) : c.rows.val.layout.height.val ≤ 512 → Root (.List c) c.rows.val.layout
  | context (c : Collection Entry) : c.rows.val.layout.height.val ≤ 512 → Root (.Context c) c.rows.val.layout

theorem Root.height {v layout} (root : Root v layout) : layout.height.val ≤ 512 := by
  cases root <;> assumption

def typeError (span : Span) : EvaluationFailure :=
  .SemanticStop ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), toStr "string",
    toStr "cannot convert function value to string", none, toStr ""⟩

theorem function (text : PowerDiagnostics.Text) (span : Span) :
    eval.conversion.function_string_error span = .ok (typeError span) := by
  simp only [eval.conversion.function_string_error, eval.failure.type_error,
    make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
    core.convert.IntoFrom.into, text.2.1, feelite.eval.failure.semantic_stop, typeError]

theorem enter (lib : Library) (text : PowerDiagnostics.Text) (state : Evaluation) (span : Span)
    (s : Slice Value) (v : Value) (layout : ValueLayout) (root : Root v layout) (arg : s.val = [v])
    (ok : layout.numeric_domain = none) :
    render_string s span state =
      if layout.contains_function then .ok (.Err (typeError span), state)
      else render_string_loop span state ⟨RenderValue.one (.Value v), "", span, state.memory_remaining⟩ := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  have top := root.height
  obtain ⟨_, room, _⟩ := DivisionProof.checked
    (Usize.add_spec (x := layout.height) (y := 1#usize) (by scalar_tac))
  cases root <;>
    simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
      Value.numeric_domain, Collection.layout, lib.view, ok, core.result.Result.Insts.CoreOpsTry.branch,
      Value.layout, function text, Value.is_null, Bool.false_eq_true] <;>
    split <;>
    simp only [room, Std.bind_ok, alloc.vec.Vec.with_capacity, RenderValue.push, lib.empty,
      eval.state.Evaluation.memory_remaining, BinaryExtract.eval.state.Evaluation.impl.memory_remaining]

theorem invalid (lib : Library) (text : PowerDiagnostics.Text) (state : Evaluation) (span : Span)
    (s : Slice Value) (v : Value) (layout : ValueLayout) (root : Root v layout)
    (arg : s.val = [v]) (d : DigitDomain) (bad : layout.numeric_domain = some d) :
    ∃ msg, number.DigitDomain.diagnostic_fields d = .ok (toStr "NUMBER_OVERFLOW", msg) ∧
      render_string s span state = .ok (.Err (PowerDiagnostics.numeric span (toStr "string")
        (toStr "NUMBER_OVERFLOW") msg), state) := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  have domain : v.numeric_domain = .ok (some d) := by
    cases root <;>
      simp only [Value.numeric_domain, Collection.layout, lib.view, Std.bind_ok, bad]
  simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate, domain]
  cases d <;>
    simp only [number.DigitDomain.diagnostic_fields, feelite.number.NUMERIC_RANGE_MESSAGE,
      Std.bind_ok, Std.uncurry_apply_pair, make text, feelite.diagnostic.Diagnostic.at_operation,
      core.convert.IntoFrom.into, text.2.1, feelite.diagnostic.Diagnostic.with_cause,
      feelite.eval.failure.semantic_stop, core.result.Result.Insts.CoreOpsTry.branch,
      forward, PowerDiagnostics.numeric, feelite.eval.numeric.NUMERIC_CAUSE] <;>
    exact ⟨_, rfl, rfl⟩

def Outcome (state : Evaluation) (span : Span) (v : Value) (layout : ValueLayout)
    (run : Result RenderValue.Packet) : Prop :=
  match layout.numeric_domain with
  | some d => ∃ msg, number.DigitDomain.diagnostic_fields d = .ok (toStr "NUMBER_OVERFLOW", msg) ∧
      run = .ok (.Err (PowerDiagnostics.numeric span (toStr "string") (toStr "NUMBER_OVERFLOW") msg), state)
  | none =>
    if layout.contains_function then run = .ok (.Err (typeError span), state)
    else ∃ (frames : Nat) (x : String) (calls : RenderFrames.Calls),
      Spells (.value v) frames x calls ∧ ResultFor state span x calls run

def Consistent (v : Value) (layout : ValueLayout) : Prop :=
  layout.numeric_domain = none → layout.contains_function = false → Printable v layout.height.val

def Checks.container : Prop :=
  Library → PowerDiagnostics.Text → DecimalTextRenderingPremises.Contracts →
  ∀ (state : Evaluation) (span : Span) (s : Slice Value) (v : Value) (layout : ValueLayout),
    Root v layout → s.val = [v] → Consistent v layout →
    (layout.numeric_domain = none → layout.contains_function = false → ContainsWide v → WideReads) →
    Outcome state span v layout (render_string s span state)

theorem container : Checks.container := by
  intro lib text c state span s v layout root arg valid reads
  unfold Outcome
  cases h : layout.numeric_domain with
  | some d => exact invalid lib text state span s v layout root arg d h
  | none =>
    rw [enter lib text state span s v layout root arg h]
    dsimp only
    cases func : layout.contains_function
    · obtain ⟨frames, x, calls, meaning, room⟩ := RenderSpelling.exists_spelling c (valid h func) (reads h func)
      have height := root.height
      exact ⟨frames, x, calls, meaning, RenderSpelling.finish lib text c state span v x meaning (by scalar_tac) (reads h func)⟩
    · rfl

end
end Feelite.RenderNested
