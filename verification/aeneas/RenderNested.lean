import RenderSpelling
import Batteries.Tactic.OpenPrivate

namespace Feelite.RenderNested

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.eval.conversion (StringRendering RenderStep render_string_loop)
open RenderExtract.value (Value Entry Collection CollectionBacking)
open RenderExtract.alloc.rcs.arc (Arc)
open feelite.eval.failure (EvaluationFailure)
open feelite.diagnostic (Span)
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
  | list (c : Collection Value) : Root (.List c) c.rows.val.layout
  | context (c : Collection Entry) : Root (.Context c) c.rows.val.layout

def Capacity : Prop := ∀ n : Usize, ∃ k, core.num.Usize.saturating_mul n 9#usize = .ok k

def typeError (span : Span) : EvaluationFailure :=
  .SemanticStop ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), toStr "string",
    toStr "cannot convert function value to string", none, toStr ""⟩

theorem function (text : PowerDiagnostics.Text) (span : Span) :
    eval.conversion.function_string_error span = .ok (typeError span) := by
  simp only [eval.conversion.function_string_error, eval.failure.type_error,
    make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
    core.convert.IntoFrom.into, text.2.1, feelite.eval.failure.semantic_stop, typeError]

theorem enter (lib : Library) (cap : Capacity) (text : PowerDiagnostics.Text) (span : Span)
    (s : Slice Value) (v : Value) (layout : ValueLayout) (root : Root v layout) (arg : s.val = [v])
    (ok : layout.numeric_domain = none) :
    render_string s span =
      if layout.contains_function then .ok (.Err (typeError span))
      else render_string_loop ⟨RenderValue.one (.Value v), "", span⟩ := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  obtain ⟨k, bound, size⟩ := RenderText.capacity
  obtain ⟨p, frame⟩ := cap layout.usage.items
  have pushed := RenderValue.push (.Value v)
  cases root <;>
    simp only [render_string, len, ↓reduceIte, get, Std.bind_ok, eval.publication.validate,
      Value.numeric_domain, Collection.layout, lib.view, ok, core.result.Result.Insts.CoreOpsTry.branch,
      Value.layout, function text, Value.is_null, Bool.false_eq_true, frame, bound, lift,
      Std.uncurry_apply_pair, lib.reserved size] <;>
    split <;> first | rfl |
      exact congrArg (fun a => Std.bind a (fun pending =>
        render_string_loop ⟨pending, "", span⟩)) pushed |>.trans (Std.bind_ok _ _)

theorem invalid (lib : Library) (text : PowerDiagnostics.Text) (span : Span)
    (s : Slice Value) (v : Value) (layout : ValueLayout) (root : Root v layout)
    (arg : s.val = [v]) (d : DigitDomain) (bad : layout.numeric_domain = some d) :
    ∃ msg, number.DigitDomain.diagnostic_fields d = .ok (toStr "NUMBER_OVERFLOW", msg) ∧
      render_string s span = .ok (.Err (PowerDiagnostics.numeric span (toStr "string")
        (toStr "NUMBER_OVERFLOW") msg)) := by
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

def Outcome (span : Span) (v : Value) (layout : ValueLayout)
    (run : Result (core.result.Result Value EvaluationFailure)) : Prop :=
  match layout.numeric_domain with
  | some d => ∃ msg, number.DigitDomain.diagnostic_fields d = .ok (toStr "NUMBER_OVERFLOW", msg) ∧
      run = .ok (.Err (PowerDiagnostics.numeric span (toStr "string") (toStr "NUMBER_OVERFLOW") msg))
  | none =>
    if layout.contains_function then run = .ok (.Err (typeError span))
    else ∃ x, Spells (.value v) x ∧ ResultFor span x run

def Consistent (v : Value) (layout : ValueLayout) : Prop :=
  layout.numeric_domain = none → layout.contains_function = false → Printable v

def Checks.container : Prop :=
  Library → Capacity → PowerDiagnostics.Text → DecimalTextRenderingPremises.Contracts →
  ∀ (span : Span) (s : Slice Value) (v : Value) (layout : ValueLayout),
    Root v layout → s.val = [v] → Consistent v layout →
    (layout.numeric_domain = none → layout.contains_function = false → ContainsWide v → WideReads) →
    Outcome span v layout (render_string s span)

theorem container : Checks.container := by
  intro lib cap text c span s v layout root arg valid reads
  unfold Outcome
  cases h : layout.numeric_domain with
  | some d => exact invalid lib text span s v layout root arg d h
  | none =>
    rw [enter lib cap text span s v layout root arg h]
    dsimp only
    cases func : layout.contains_function
    · obtain ⟨x, meaning⟩ := RenderSpelling.exists_spelling c (valid h func) (reads h func)
      exact ⟨x, meaning, RenderSpelling.finish lib text c span v x meaning (reads h func)⟩
    · rfl

end
end Feelite.RenderNested
