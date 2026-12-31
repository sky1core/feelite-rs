import RestatementView
import RenderNested
import PowerCharge
import BinaryText

namespace Feelite.RenderCharge

open Aeneas Aeneas.Std RenderExtract
open RenderExtract.value (Value ValueLayout Entry Collection)
open RenderExtract.eval.conversion (render_string)
open RenderNested (Root Outcome Consistent)
open RenderFrames (Library)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBinary (charge reports)
open PowerAccountSpend (Checked OptionResult)
open PowerOperation (ended)
open RoundedPowerDriver (spend)
open feelite.diagnostic (Span)

noncomputable section

abbrev Counts := Usize × Usize

structure Access : Prop where
  single : ∀ v (s : Slice Value), s.val = [v] → core.slice.raw.from_ref v = .ok s
  reduce : ∀ (step : core.ops.function.FnMut Unit (Counts × Value) Counts)
      (s : Slice Value) (v : Value) (start finish : Counts), s.val = [v] →
    step.call_mut () (start, v) = .ok (finish, ()) →
    feelite.core.iter.traits.iterator.Iterator.fold.default
      (core.iter.traits.iterator.IteratorSliceIter Value)
      step (⟨s, 0⟩ : core.slice.iter.Iter Value) start () = .ok finish

private abbrev iter := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Value

private abbrev step :=
  eval.contents.closure.Insts.CoreOpsFunctionFnMutPairPairUsizeUsizeShared0ValuePairUsizeUsize iter

theorem zero (n : Usize) : core.num.Usize.saturating_add 0#usize n = n := by
  unfold core.num.Usize.saturating_add UScalar.saturating_add
  have add : (0#usize).val + n.val = n.val := Nat.zero_add _
  rw [add, min_eq_right (by scalar_tac)]
  apply (Usize.eq_equiv_bv_eq _ _).mpr
  change BitVec.ofNat _ n.bv.toNat = n.bv
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem count (v : Value) (layout : ValueLayout) (view : Value.layout v = .ok layout) :
    step.call_mut () ((0#usize, 0#usize), v) =
      .ok ((layout.usage.items, layout.usage.bytes), ()) := by
  simp only [eval.contents.closure.Insts.CoreOpsFunctionFnMutPairPairUsizeUsizeShared0ValuePairUsizeUsize.call_mut,
    Std.uncurry_apply_pair, view, Std.bind_ok, zero, lift]

theorem measure (access : Access)
    (s : Slice Value) (v : Value) (layout : ValueLayout) (view : Value.layout v = .ok layout) (arg : s.val = [v]) :
    eval.content_units iter s = eval.data_units layout.usage.items layout.usage.bytes := by
  have read := access.reduce step s v _ _ arg (count v layout view)
  have start : iter.into_iter s = .ok ⟨s, 0⟩ := by rfl
  unfold eval.content_units eval.contents
  rw [start, Std.bind_ok]
  erw [read]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

def amount (layout : ValueLayout) :=
  BinaryText.unitCount layout.usage.items layout.usage.bytes

theorem units (layout : ValueLayout) :
    ∃ u : Usize, eval.data_units layout.usage.items layout.usage.bytes = .ok u ∧
      u.val = amount layout :=
  BinaryText.data_units layout.usage.items layout.usage.bytes

inductive Metered : Value → Prop where
  | list (a) : Metered (.List a)
  | context (a) : Metered (.Context a)
  | string (a) : Metered (.String a)

theorem dispatch (access : Access) (state : Evaluation) (span : Span)
    (s : Slice Value) (v : Value) (layout : ValueLayout)
    (meter : Metered v) (view : Value.layout v = .ok layout) (arg : s.val = [v]) (u : Usize)
    (cost : eval.data_units layout.usage.items layout.usage.bytes = .ok u)
    (debit : core.result.Result Unit feelite.outcome.RuntimeFailure) (t : Evaluation)
    (acc : PowerBudgetExtract.eval.account_data state span (toStr "string") u = .ok (debit, t)) :
    eval.finish_conversion state .String s span =
      (match debit with
       | .Ok _ => render_string s span t
       | .Err f => Std.bind (PowerBinary.convert f) (fun e => .ok (.Err e, t))) := by
  obtain ⟨len, get⟩ := RenderValue.argument arg
  have single := access.single v s arg
  have measured := (measure access s v layout view arg).trans cost
  cases meter <;>
    simp only [eval.finish_conversion, «syntax».ast.Conversion.text, len, ↓reduceIte, get,
      Std.bind_ok, single, measured, eval.account_data, acc, Std.uncurry_apply_pair] <;>
    cases debit
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  all_goals
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure.from,
      PowerBinary.convert, Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok]

abbrev Reply := core.result.Result Value feelite.eval.failure.EvaluationFailure

def Paid (state : Evaluation) (span : Span) (s : Slice Value) (v : Value)
    (layout : ValueLayout) (stop : Bool)
    (cost : Nat) (outcome : Evaluation → Result RenderValue.Packet → Prop) : Prop :=
    let run := eval.finish_conversion state .String s span
    ∃ u : Usize, u.val = cost ∧
      match spend stop state.operations u with
      | .inl left =>
        (layout.numeric_domain = none → layout.contains_function = false →
          ContainsWide v → RestatementView.WideReads) →
        outcome {state with operations := left} run
      | .inr e =>
        ∃ f, run = .ok (.Err f, state) ∧ reports span (toStr "string") (.Err f) (ended e)

theorem paid (access : Access) (text : PowerDiagnostics.Text) (opt : OptionResult)
    (state : Evaluation) (span : Span) (s : Slice Value) (v : Value) (layout : ValueLayout) (stop : Bool)
    (meter : Metered v) (view : Value.layout v = .ok layout) (arg : s.val = [v])
    (test : amount layout ≠ 0 → Checked state stop) (outcome : Evaluation → Result RenderValue.Packet → Prop)
    (render : ∀ (t : Evaluation), (layout.numeric_domain = none → layout.contains_function = false →
      ContainsWide v → RestatementView.WideReads) →
        outcome t (render_string s span t)) :
    Paid state span s v layout stop (amount layout) outcome := by
  obtain ⟨u, cost, eq⟩ := units layout
  have check : u ≠ 0#usize → Checked state stop := by
    intro nz
    exact test (fun h => nz (UScalar.eq_of_val_eq (eq.trans h)))
  have debit := charge text opt state span (toStr "string") u stop check
  have run := dispatch access state span s v layout meter view arg u cost
  refine ⟨u, eq, ?_⟩
  cases spent : spend stop state.operations u with
  | inr e =>
    simp only [spent] at debit
    obtain ⟨f, error, stopped, converted, message⟩ := debit
    refine ⟨error, ?_, message⟩
    rw [run _ _ stopped]
    simp only [converted, Std.bind_ok]
  | inl left =>
    simp only [spent] at debit
    intro reads
    rw [run _ _ debit]
    exact render {state with operations := left} reads

def Checks.nested : Prop :=
  Library → Access → PowerDiagnostics.Text → DecimalConversion.Calls → OptionResult →
  ∀ (state : Evaluation) (span : Span) (s : Slice Value) (v : Value) (layout : ValueLayout) (stop : Bool),
    Root v layout → s.val = [v] → Consistent v layout → (amount layout ≠ 0 → Checked state stop) →
    Paid state span s v layout stop (amount layout) (fun t => Outcome t span v layout)

theorem nested : Checks.nested := by
  intro lib access text c opt state span s v layout stop root arg valid test
  have view : Value.layout v = .ok layout := by
    cases root <;> simp only [Value.layout, Collection.layout, lib.view, Std.bind_ok]
  have meter : Metered v := by cases root <;> constructor
  apply paid access text opt state span s v layout stop meter view arg test
  intro t reads
  exact RenderNested.container lib text c.contracts t span s v layout root arg valid reads

end
end Feelite.RenderCharge

#print axioms Feelite.RenderCharge.nested
