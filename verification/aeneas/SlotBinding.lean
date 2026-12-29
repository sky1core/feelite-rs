import RoundInput
import ScalarCallDispatch
import RestatementView

namespace Feelite.SlotBinding

open Aeneas Aeneas.Std
open BoundarySpec (Span Failure Outcome)
open OperandCall.value (Value)
open OutcomeCall.«syntax».names (RegularBuiltin)
open StackExtract.eval.builtin_binding (IntegerSlots)
open StackExtract.eval.numeric (integer_argument)
open PowerDiagnostics (Text)

noncomputable section

open NumberInputs (checked)
open StackExtract.eval.builtin_binding.IntegerSlots.bind (closure closure_1)
open Result (ok)

def transpose : Option (Outcome (Option I64)) → Outcome (Option (Option I64))
  | none => .Ok none
  | some (.Ok i) => .Ok (some i)
  | some (.Err e) => .Err e

structure Library : Prop where
  first : ∀ xs : Slice Value, StackExtract.core.slice.Slice.first xs = .ok xs.val[0]?
  transpose : ∀ r, StackExtract.core.option.OptionResult.transpose r = .ok (SlotBinding.transpose r)

def requested (f : RegularBuiltin) (xs : List Value) : Option Value × Option Value :=
  match f with
  | .Collection (.List .Remove) => if xs.length = 2 then (xs[1]?, none) else (none, none)
  | .Collection (.List .InsertBefore) | .Collection (.List .Replace) =>
    if xs.length = 3 then (xs[1]?, none) else (none, none)
  | .Collection (.List .Sublist) | .Collection (.String .Substring) =>
    if xs.length = 2 ∨ xs.length = 3 then (xs[1]?, xs[2]?) else (none, none)
  | _ => (none, none)

private def bindSlots (span : Span) (op : Str) (slots : Option Value × Option Value) :
    Result (Outcome IntegerSlots) := do
  let r ← closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call
    (span, op) slots.1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue val =>
    let l ← core.option.Option.map
      closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ValueResultOptionI64EvaluationFailure slots.2 (span, op)
    let rl ← StackExtract.core.option.OptionResult.transpose l
    let cl ← core.result.Result.Insts.CoreOpsTry.branch rl
    match cl with
    | .Continue len => ok (.Ok ⟨val, len⟩)
    | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual IntegerSlots (core.convert.FromSame Failure) residual
  | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual IntegerSlots (core.convert.FromSame Failure) residual

private theorem locate (lib : Library) (span : Span) (op : Str) (f : RegularBuiltin) (s : Slice Value) :
    IntegerSlots.bind span f op s = bindSlots span op (requested f s.val) := by
  have size : s.len.val = s.val.length := Slice.len_val s
  by_cases room : 2 ≤ s.len.val
  · obtain ⟨x, hx, ex⟩ := checked (Slice.index_usize_spec s 1#usize (by change 1 < s.val.length; omega))
    obtain ⟨_, sub, _, _⟩ := checked (UScalar.sub_spec (x := s.len) (y := 2#usize) room)
    obtain ⟨more, read, mv, ml⟩ := checked
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨2#usize, s.len⟩ s room size.le)
    change more.val.length = s.len.val - 2 at ml
    change more.val = List.slice 2 s.len.val s.val at mv
    rw [List.slice, size, ← List.length_drop, List.take_length] at mv
    have hx' : s.val[1]? = some x := by rw [List.getElem?_eq_getElem (by omega), ex]; rfl
    have hy : StackExtract.core.slice.Slice.first more = .ok s.val[2]? := by
      rw [lib.first, mv, List.getElem?_drop]
    have bound : s.len ≥ 2#usize := room
    have lim : more.len ≤ 1#usize ↔ s.val.length = 2 ∨ s.val.length = 3 := by
      change more.len.val ≤ 1 ↔ _
      have m : more.len.val = more.val.length := Slice.len_val more
      omega
    have two : s.len = 2#usize ↔ s.val.length = 2 := by scalar_tac
    have three : s.len = 3#usize ↔ s.val.length = 3 := by scalar_tac
    simp only [IntegerSlots.bind, two, three, bound, ↓reduceIte, hx, Std.bind_ok, sub, read, lim, hy]
    cases f
    case' Collection c =>
      cases c
      case' List l => cases l
      case' String t => cases t
    all_goals
      by_cases t : s.val.length = 2
      · have e : s.val[2]? = none := List.getElem?_eq_none t.le
        simp only [t, requested, ↓reduceIte, hx', e, true_or]
        rfl
      · by_cases u : s.val.length = 3 <;>
          simp only [t, u, requested, ↓reduceIte, hx', false_or] <;> rfl
  · have short : ¬ s.len ≥ 2#usize := room
    have two : s.len ≠ 2#usize := by scalar_tac
    have three : s.len ≠ 3#usize := by scalar_tac
    have t : s.val.length ≠ 2 := by omega
    have u : s.val.length ≠ 3 := by omega
    simp only [IntegerSlots.bind, two, three, short, ↓reduceIte]
    cases f
    case' Collection c =>
      cases c
      case' List l => cases l
      case' String t => cases t
    all_goals
      simp only [requested, t, u, false_or, ↓reduceIte]
      rfl

def Reading (span : Span) (op : Str) : Option Value → Outcome (Option I64) → Prop
  | none, r => r = .Ok none
  | some v, r => RoundInput.Argument span op v r

def result (length : Option Value) : Outcome (Option I64) → Outcome (Option I64) → Outcome IntegerSlots
  | .Err e, _ => .Err e
  | .Ok _, .Err e => .Err e
  | .Ok i, .Ok j => .Ok ⟨i, length.map fun _ => j⟩

private def read (span : Span) (op : Str) : Option Value → Result (Outcome (Option I64))
  | none => .ok (.Ok none)
  | some v => integer_argument span op v

def Readable (arg : Option Value) : Prop :=
  ∀ n, arg = some (.Number n) → RestatementView.IsNarrow n ∨ RestatementView.WideReads

private theorem reads (text : Text) (ints : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (span : Span) (op : Str) (v : Option Value) (readable : Readable v) :
    ∃ r, read span op v = .ok r ∧ Reading span op v r := by
  cases v with
  | none => exact ⟨.Ok none, rfl, rfl⟩
  | some x =>
    by_cases wide : RestatementView.WideReads
    · exact RoundInput.argument text ints span op x (.inl wide)
    · exact RoundInput.argument text ints span op x
        (.inr (fun n eq => (readable n (congrArg some eq)).resolve_right wide))

private theorem assigned (lib : Library) (span : Span) (op : Str) (a b : Option Value)
    {i j : Outcome (Option I64)} (h : read span op a = .ok i) (k : read span op b = .ok j) :
    bindSlots span op (a, b) = .ok (result b i j) := by
  have ha :
      closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call
        (span, op) a = .ok i := by cases a <;> exact h
  cases b with
  | none =>
    change Result.ok (.Ok none : Outcome (Option I64)) = _ at k
    cases Result.ok_injective k
    cases i <;> simp only [bindSlots, ha, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.option.Option.map, lib.transpose, transpose, result, Option.map, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | some v =>
    change integer_argument span op v = .ok j at k
    cases i <;> cases j <;>
      simp only [bindSlots, ha, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
        closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ValueResultOptionI64EvaluationFailure,
        closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2ValueResultOptionI64EvaluationFailure.call_once,
        Std.uncurry_apply_pair, k, lib.transpose, transpose, result, Option.map, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

def Binding : Prop :=
  ∀ (span : Span) (op : Str) (f : RegularBuiltin) (s : Slice Value),
    let slots := requested f s.val
    Readable slots.1 →
    ∃ first, Reading span op slots.1 first ∧
      match first with
      | .Err e => IntegerSlots.bind span f op s = .ok (.Err e)
      | .Ok i => Readable slots.2 →
        ∃ j, Reading span op slots.2 j ∧
          IntegerSlots.bind span f op s = .ok (result slots.2 (.Ok i) j)

def Checks.bind : Prop :=
  Text → feelite.Feelite.IntegerProjectionPremises.Contracts → Library → Binding

def Checks.bindFromWords : Prop :=
  Text → IntegerBoundary.Calls → Library → Binding

theorem bind : Checks.bind := by
  intro text ints lib span op f s slots readable
  obtain ⟨i, hi, ai⟩ := reads text ints span op slots.1 readable
  refine ⟨i, ai, ?_⟩
  have located := locate lib span op f s
  cases i with
  | Err error =>
    have first :
        closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call
          (span, op) slots.1 = .ok (.Err error) := by
      generalize slots.1 = v at hi ⊢
      cases v <;> exact hi
    change IntegerSlots.bind span f op s = bindSlots span op slots at located
    rw [located]
    simp only [bindSlots, first, Std.bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok i =>
    intro readableLength
    obtain ⟨j, hj, aj⟩ := reads text ints span op slots.2 readableLength
    exact ⟨j, aj, located.trans (assigned lib span op _ _ hi hj)⟩

theorem bindFromWords : Checks.bindFromWords := by
  intro text kernel
  exact bind text (IntegerBoundary.contracts kernel)

end
end Feelite.SlotBinding

#print axioms Feelite.SlotBinding.bind
#print axioms Feelite.SlotBinding.bindFromWords
