import BoundarySpec
import ExactStack
import PowerDiagnostics
import OrderingKey
import LinearOrdering
import Batteries.Tactic.OpenPrivate

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Span Number Failure Outcome)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open RestatementView (CloneReturns WideCopyValue Run)

noncomputable section

abbrev Slots := PowerBudgetExtract.std.collections.hash.map.HashMap Usize Value
  (PowerBudgetExtract.core.hash.BuildHasherDefault PowerBudgetExtract.slot_map.SlotHasher)
  alloc.alloc.Global

abbrev readName (key : Key) :=
  OutcomeCall.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global key

abbrev fetch (slots : Slots) (index : Usize) : Result (Option Value) :=
  StackExtract.std.collections.hash.map.HashMap.get core.cmp.EqUsize
    StackExtract.Usize.Insts.CoreHashHash
    (StackExtract.core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher
      StackExtract.slot_map.SlotHasher.Insts.CoreDefaultDefault
      StackExtract.slot_map.SlotHasher.Insts.CoreHashHasher)
    (core.borrow.Borrow.Blanket Usize) StackExtract.Usize.Insts.CoreHashHash
    core.cmp.EqUsize slots index

def Reads (input : Option Slots) (slot : Usize) (found : Option Value) : Prop :=
  match input with
  | none => found = none
  | some slots => fetch slots slot = .ok found

def SharedCopy : Prop :=
  ∀ {T : Type} (a : OperandCall.alloc.rcs.arc.Arc T),
    StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      StackExtract.Global.Insts.CoreAllocAllocatorClone a = .ok a

def ValueCopyReturns : Value → Prop
  | .Number (.Wide p) => CloneReturns p
  | _ => True

def ValueCopyContent : Value → Prop
  | .Number (.Wide _) => WideCopyValue
  | _ => True

abbrev cloneValue := StackExtract.value.Value.Insts.CoreCloneClone.clone

theorem numeric_copy_call (n : Number) :
    cloneValue (.Number n) =
      Std.bind (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone n)
        (fun m => .ok (.Number m)) :=
  rfl

theorem numeric_copy :
    ∀ n : Number,
      match n with
      | .Narrow _ => cloneValue (.Number n) = .ok (.Number n)
      | .Wide p =>
        Run (CloneReturns p) (cloneValue (.Number n)) (fun out => WideCopyValue → out = .Number n) := by
  intro n
  rw [numeric_copy_call]
  cases n with
  | Narrow n =>
    change Std.bind (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone (.Narrow n)) _ = _
    rw [ExactStack.copy (.Narrow n), Std.bind_ok]
  | Wide p =>
    constructor
    · intro out returned content
      obtain ⟨q, cloned, result⟩ := NumberStorageProof.bind_returned returned
      rw [(ExactStack.copy (.Wide p) content).1 q cloned] at result
      exact (Result.ok_injective result).symm
    · rintro ⟨q, cloned⟩
      have wide : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p) =
          .ok (.Wide q) := by
        simp only [LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
          LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone, Std.bind_assoc, Std.bind_ok]
        change Std.bind (RestatementView.cloneWide p) _ = _
        rw [cloned, Std.bind_ok]
      exact ⟨_, by rw [wide, Std.bind_ok]⟩

theorem numeric_copy_returned (n : Number) (returns : ValueCopyReturns (.Number n))
    (content : ValueCopyContent (.Number n)) :
    cloneValue (.Number n) = .ok (.Number n) := by
  cases n with
  | Narrow n => exact numeric_copy (.Narrow n)
  | Wide p =>
    obtain ⟨post, result⟩ := numeric_copy (.Wide p)
    obtain ⟨out, returned⟩ := result returns
    rw [returned, post out returned content]

theorem clone (shared : SharedCopy) (v : Value) (returns : ValueCopyReturns v)
    (content : ValueCopyContent v) :
    StackExtract.value.Value.Insts.CoreCloneClone.clone v = .ok v := by
  unfold SharedCopy at shared
  cases v
  case Number n => exact numeric_copy_returned n returns content
  all_goals
    simp only [StackExtract.value.Value.Insts.CoreCloneClone.clone, shared,
      StackExtract.value.Collection.Insts.CoreCloneClone.clone, Std.bind_ok, lift,
      core.clone.impls.CloneBool.clone, StackExtract.value.FunctionValue.Insts.CoreCloneClone.clone,
      core.clone.CloneUnit.clone]

theorem number_copy_run (n : Number) (content : ValueCopyContent (.Number n)) :
    Run (ValueCopyReturns (.Number n)) (cloneValue (.Number n)) (· = .Number n) := by
  constructor
  · intro out returned
    cases n with
    | Narrow n => exact Result.ok_injective (returned.symm.trans (numeric_copy (.Narrow n)))
    | Wide p => exact (numeric_copy (.Wide p)).1 out returned content
  · intro returns
    exact ⟨_, numeric_copy_returned n returns content⟩

theorem value_copy (share : SharedCopy) (v : Value) (content : ValueCopyContent v) :
    Run (ValueCopyReturns v) (cloneValue v) (· = v) := by
  cases v with
  | Number n => exact number_copy_run n content
  | _ =>
    constructor
    · intro out returned
      exact Result.ok_injective (returned.symm.trans (clone share _ trivial content))
    · intro returns
      exact ⟨_, clone share _ returns content⟩

theorem run_bind {α β : Type} {a : α} {m : Result α} {f : α → Result β}
    {returns nextReturns : Prop} {post : β → Prop}
    (first : Run returns m (· = a)) (next : Run nextReturns (f a) post) :
    Run (returns ∧ nextReturns) (Std.bind m f) post := by
  constructor
  · intro r returned
    obtain ⟨x, done, rest⟩ := NumberStorageProof.bind_returned returned
    rw [first.1 x done] at rest
    exact next.1 r rest
  · rintro ⟨h, k⟩
    obtain ⟨x, done⟩ := first.2 h
    rw [first.1 x done] at done
    obtain ⟨r, rest⟩ := next.2 k
    exact ⟨r, by rw [done, Std.bind_ok, rest]⟩

theorem run_of_eq {α : Type} {m : Result α} {a : α} {returns : Prop}
    (h : m = .ok a) : Run returns m (· = a) :=
  ⟨fun _ r => Result.ok_injective (r.symm.trans h), fun _ => ⟨a, h⟩⟩

theorem run_returns {α : Type} {m : Result α} {post : α → Prop}
    {returns required : Prop} (h : Run required m post) (imp : returns → required) :
    Run returns m post :=
  ⟨h.1, fun r => h.2 (imp r)⟩

open feelite.diagnostic (Diagnostic)
open feelite.eval.failure (EvaluationFailure)
open private make from PowerDiagnostics

def missing (span : Span) (spelling : Str) : Diagnostic :=
  ⟨span, .Borrowed (toStr "UNKNOWN_NAME"), spelling, toStr "the variable has no binding",
    none, toStr ""⟩

def lookupResult (span : Span) (spelling : Str) : Option Value → Outcome Value
  | none => .Err (.SemanticStop (missing span spelling))
  | some v => .Ok v

private theorem unknown (text : PowerDiagnostics.Text) (span : Span) (spelling : Str) :
    StackExtract.eval.eval_host.closure_1.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure.call_once
      (span, spelling) () = .ok (.SemanticStop (missing span spelling)) := by
  simp only [StackExtract.eval.eval_host.closure_1.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure.call_once,
    make text, Std.bind_ok, Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
    feelite.eval.failure.semantic_stop, missing]
  rfl

private theorem slot_access {s : Evaluation} {slot : Usize} {found : Option Value}
    (bound : Reads s.input slot found) :
    StackExtract.core.option.Option.and_then
      StackExtract.eval.eval_host.closure.Insts.CoreOpsFunctionFnOnceTupleShared3HashMapUsizeValueBuildHasherDefaultSlotHasherGlobalOptionShared4Value
      s.input slot = .ok found := by
  cases opt : s.input with
  | none =>
    rw [opt] at bound
    exact congrArg Result.ok (Eq.symm bound)
  | some map =>
    rw [opt] at bound
    exact bound

theorem host_absent (text : PowerDiagnostics.Text)
    (s : Evaluation) (span : Span) (slot : Usize) (spelling : Str) (absent : Reads s.input slot none) :
    StackExtract.eval.eval_host s span slot spelling = .ok (lookupResult span spelling none) := by
  simp only [StackExtract.eval.eval_host, slot_access absent, Std.bind_ok,
    StackExtract.core.option.OptionShared0T.cloned, StackExtract.core.option.Option.ok_or_else, lookupResult,
    StackExtract.eval.eval_host.closure_1.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure, unknown text]

theorem host (share : SharedCopy) (text : PowerDiagnostics.Text)
    (s : Evaluation) (span : Span) (slot : Usize) (spelling : Str) {found : Option Value}
    (bound : Reads s.input slot found)
    (returns : found.elim True ValueCopyReturns) (content : found.elim True ValueCopyContent) :
    StackExtract.eval.eval_host s span slot spelling = .ok (lookupResult span spelling found) := by
  cases found with
  | none => exact host_absent text s span slot spelling bound
  | some v =>
    simp only [StackExtract.eval.eval_host, slot_access bound, Std.bind_ok,
      StackExtract.core.option.OptionShared0T.cloned, StackExtract.value.Value.Insts.CoreCloneClone,
      clone share v returns content, StackExtract.core.option.Option.ok_or_else, lookupResult]

theorem host_copy (s : Evaluation) (span : Span) (slot : Usize) (spelling : Str)
    {v : Value} (bound : Reads s.input slot (some v)) :
    StackExtract.eval.eval_host s span slot spelling =
      Std.bind (cloneValue v) (fun copy => .ok (.Ok copy)) := by
  simp only [StackExtract.eval.eval_host, slot_access bound, Std.bind_ok,
    StackExtract.core.option.OptionShared0T.cloned, StackExtract.value.Value.Insts.CoreCloneClone,
    StackExtract.core.option.Option.ok_or_else, Std.bind_assoc]

inductive Leaf (input : Option Slots) (e : Expr) : Outcome Value → Prop where
  | number (n : Number) (kind : e.kind = .Number n) : Leaf input e (.Ok (.Number n))
  | null (kind : e.kind = .Null) : Leaf input e (.Ok .Null)
  | boolean (v : Bool) (kind : e.kind = .Boolean v) : Leaf input e (.Ok (.Boolean v))
  | host (index : Usize) (key : Key) (spelling : Str) (found : Option Value)
      (kind : e.kind = .Host index key) (named : readName key = .ok spelling)
      (bound : Reads input index found) : Leaf input e (lookupResult e.span spelling found)

end
end Feelite.OrderingEvaluation
