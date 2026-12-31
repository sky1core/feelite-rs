import SumReader

import SumDispatch
import SumLink

namespace Feelite.StddevDispatch

open Aeneas Aeneas.Std

open BoundarySpec (Number Span)

open OperandCall.value (Value)

open StackExtract.eval.builtin_aggregate (evaluate stddev)

open SumDispatch (adapter)

open SumReader (Filtered reader start)

open StackExtract.eval.builtin_aggregate.variance (Plan)

open SumDispatch (Transpose cost convert)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open PowerBudgetExtract.eval.state (Evaluation)

open feelite.number (WideSlots)
open RestatementView (IsNarrow WideReads)
open BoundarySpec (SlotOutcome)

open feelite.feelite_decnum (DecimalScale)

noncomputable section

def sample (slots : WideSlots) (n : Usize) (src : Filtered) (scale : DecimalScale) (span : Span) (op : Str) := do
  let p ← Plan.prepare (reader adapter) n src
  let (numerator, denominator) ← Plan.calculate p
  stddev slots numerator denominator scale op span

def sampleReport (n : Usize) (src : Filtered) (scale : DecimalScale) : Result RootOutcome.Outcome := do
  let p ← Plan.prepare (reader adapter) n src
  let (numerator, denominator) ← Plan.calculate p
  feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio numerator.words.slice denominator numerator.exponent scale

def inputReport (xs : Slice Value) (scale : DecimalScale) : Result RootOutcome.Outcome := do
  let it ← core.slice.Slice.iter xs
  let src ← start adapter it
  sampleReport (Slice.len xs) src scale

def compute (slots : WideSlots) (xs : Slice Value) (scale : DecimalScale) (span : Span) (op : Str) :
    SlotOutcome Value :=
  if xs.val.length < 2 then .ok (.Ok .Null, slots) else do
    let it ← core.slice.Slice.iter xs
    let src ← start adapter it
    sample slots (Slice.len xs) src scale span op

def Checks.selection : Prop :=
  ∀ state (xs : Slice Value) span op,
    evaluate state (.Numeric .Stddev xs) span op =
      SumDispatch.with_slots state (compute state.wide_slots xs state.automatic_scale span op)

theorem selection : Checks.selection := by
  intro state xs span op
  have length : Slice.len xs = 1#usize ↔ xs.val.length = 1 := by
    constructor
    · intro same
      simpa only [Slice.len_val, Slice.length, show (1#usize).val = 1 by rfl] using congrArg UScalar.val same
    · intro h
      apply UScalar.eq_of_val_eq
      simpa only [Slice.len_val, Slice.length, show (1#usize).val = 1 by rfl] using h
  by_cases empty : xs.val.length = 0
  · have short : xs.val.length < 2 := by omega
    rw [compute, ite_eq_left short]
    simp only [evaluate, core.slice.Slice.is_empty, empty, decide_true, ↓reduceIte,
      SumDispatch.numericEq, reduceCtorEq, Std.bind_ok, SumDispatch.with_slots, Std.uncurry_apply_pair]
  · by_cases one : Slice.len xs = 1#usize
    · have short : xs.val.length < 2 := by have := length.mp one; omega
      simp only [evaluate, core.slice.Slice.is_empty, empty, decide_false, ↓reduceIte,
        SumDispatch.numericEq, reduceCtorEq, Std.bind_ok, one, compute, short, SumDispatch.with_slots, Std.uncurry_apply_pair]
    · have short : ¬ xs.val.length < 2 := by have := mt length.mpr one; omega
      simp only [evaluate, core.slice.Slice.is_empty, empty, decide_false, ↓reduceIte,
        SumDispatch.numericEq, reduceCtorEq, Std.bind_ok, one, compute, short,
        sample, start, reader, adapter, SumDispatch.with_slots, Std.bind_assoc, Std.bind_tc_eq]
      rfl

def Checks.dispatch : Prop :=
  PowerDiagnostics.Text → SumArguments.Backing → Transpose →
  ∀ (s : Evaluation) (span : Span) (op : Str) (args : BuiltinArguments),
    eval_builtin_values s span (.Regular (.Aggregate (.Numeric .Stddev))) op args =
      match SumArguments.request span op args with
      | .Err e => .ok (.Err e, s)
      | .Ok none => SumDispatch.account s span op args.values (fun state => .ok (.Ok .Null, state))
      | .Ok (some xs) => do
        let units ← cost args.values
        let (paid, t) ← PowerBudgetExtract.eval.account_data s span op units
        match paid with
        | .Err error =>
          let failure ← convert error
          .ok (.Err failure, t)
        | .Ok () =>
          let (out, slots) ← compute t.wide_slots xs t.automatic_scale span op
          .ok (out, { t with wide_slots := slots })

theorem selected_dispatch : SumDispatch.Dispatch .Stddev compute :=
  SumDispatch.dispatch_of_selection .Stddev compute (fun state xs span op => by
    rw [selection state xs span op]
    by_cases empty : xs.val.length = 0
    · have short : xs.val.length < 2 := by omega
      rw [compute, ite_eq_left short, ite_eq_left empty]
      simp only [SumDispatch.with_slots, Std.bind_ok, Std.uncurry_apply_pair]
    · rw [ite_eq_right empty])

theorem dispatch : Checks.dispatch := by
  intro text access transpose state span op args
  rw [selected_dispatch text access transpose state span op args]
  cases SumArguments.request span op args with
  | Err _ => rfl
  | Ok xs =>
    cases xs with
    | none => rfl
    | some xs =>
      refine congrArg (Std.bind _) (funext fun units => ?_)
      refine congrArg (Std.bind _) (funext fun ⟨paid, next⟩ => ?_)
      cases paid with
      | Err _ => rfl
      | Ok paid =>
        cases paid
        let finish : Result (BoundarySpec.Outcome Value × Evaluation) := do
          let (out, slots) ← compute next.wide_slots xs next.automatic_scale span op
          .ok (out, { next with wide_slots := slots })
        change (if xs.val.length = 0 then .ok (.Ok .Null, next) else finish) = finish
        by_cases empty : xs.val.length = 0
        · have short : xs.val.length < 2 := by omega
          rw [ite_eq_left empty]
          simp only [finish, compute, short, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
        · exact ite_eq_right empty

def Checks.short : Prop :=
  ∀ state (s : Slice Value) span op,
    s.val.length < 2 → evaluate state (.Numeric .Stddev s) span op = .ok (.Ok .Null, state)

theorem short : Checks.short := by
  intro state xs span op few
  rw [selection, compute, ite_eq_left few]
  simp only [SumDispatch.with_slots, Std.bind_ok, Std.uncurry_apply_pair]

def Checks.call : Prop :=
  SumReader.Filter → ∀ state (s : Slice Value) (xs : List Number) (span : Span) (op : Str), 2 ≤ xs.length → SumReader.Numbers s xs →
    ∃ src, AggregateTerms.Reads (SumLink.source (reader adapter)) src (xs.map SumLink.number) ∧
      s.len.val = xs.length ∧
      evaluate state (.Numeric .Stddev s) span op =
        SumDispatch.with_slots state (sample state.wide_slots s.len src state.automatic_scale span op)

private theorem linked_items (it : Filtered) (xs : List Number)
    (items : IteratorItems.Yields (reader adapter) it xs) :
    IteratorItems.Yields (SumLink.source (reader adapter)) it (xs.map SumLink.number) := by
  rw [show xs.map SumLink.number = xs from List.map_id xs]
  exact items

theorem call : Checks.call := by
  intro filter state s xs span op two numbers
  obtain ⟨src, it, made, started, items⟩ := SumReader.read filter s xs numbers
  have length : s.val.length = xs.length := by rw [numbers, List.length_map]
  have many : ¬ s.val.length < 2 := by omega
  refine ⟨src, ?_, by rw [Slice.len_val, Slice.length, length], ?_⟩
  · exact ⟨it, started, linked_items it xs items⟩
  · rw [selection, compute, ite_eq_right many]
    simp only [core.slice.Slice.iter, Std.bind_ok, made]

end

end Feelite.StddevDispatch

#print axioms Feelite.StddevDispatch.selection
#print axioms Feelite.StddevDispatch.dispatch
#print axioms Feelite.StddevDispatch.short
#print axioms Feelite.StddevDispatch.call
