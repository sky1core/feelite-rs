import ValueMask
import BinaryText
import ExactPublication
import RestatementView
import Batteries.Tactic.OpenPrivate

namespace Feelite.ModeLayout

open Aeneas Aeneas.Std Result
open BoundarySpec (Number Span)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval.state.Evaluation (spend_memory list_from)
open private make from PowerDiagnostics
open RestatementView (stored IsNarrow WideReads)
open OperandCall.value (Value ValueLayout LayoutUse)
open feelite.number.render_segments (DigitDomain)

noncomputable section

def error (x : Number) : Option DigitDomain :=
  match (stored x).2 with
  | .Ok _ => none
  | .Err d => some d

def height (n : ℕ) : Usize := if n = 0 then 1#usize else 2#usize

def kinds (n : ℕ) : U8 := if n = 0 then 0#u8 else 4#u8

def Matches (xs : List Number) (v : ValueLayout) : Prop :=
  v.usage.items.val = min (xs.length + 1) Usize.max ∧
  v.usage.bytes.val = min (41 * xs.length) Usize.max ∧
  v.height = height xs.length ∧
  v.projection = kinds xs.length ∧ v.child_kinds = kinds xs.length ∧
  v.contains_function = false ∧ v.numeric_domain = xs.findSome? error

structure Library : Prop where
  project : ExactOperators.Projection
  key : ∀ f : core.ops.function.FnOnce Unit Str Usize,
    StackExtract.core.option.Option.map_or f none 0#usize () = .ok 0#usize
  first : ∀ a b : Option DigitDomain, StackExtract.core.option.Option.or a b = .ok (a.or b)

def child (x : Number) : ValueLayout :=
  ⟨⟨1#usize, 41#usize⟩, 1#usize, 0#u8, 0#u8, false, error x⟩

private theorem number (lib : Library) (x : Number) (reads : IsNarrow x ∨ WideReads) :
    BinaryExtract.value.Value.layout (.Number x) = .ok (child x) := by
  have read : feelite.number.Number.public_domain x = .ok (stored x).2 := by
    cases x with
    | Narrow n =>
      rcases n with ⟨flags, _, _⟩
      cases flags <;> rfl
    | Wide p =>
      have access := reads.resolve_left (by unfold IsNarrow; simp)
      change Std.bind (RestatementView.deref p) (fun w => .ok w.public_domain) = _
      rw [access p, Std.bind_ok]
      rfl
  cases h : (stored x).2 <;>
    simp only [BinaryExtract.value.Value.layout, read, h,
      lib.project.1, lib.project.2, BinaryExtract.value.LayoutUse.scalar,
      BinaryExtract.value.ValueLayout.scalar, BinaryExtract.number.LOGICAL_NUMBER_BYTES, BinaryExtract.value.Kinds.EMPTY, child, error, Std.bind_ok]

private theorem heightNext (n : ℕ) :
    core.cmp.impls.OrdUsize.max (height n) (core.num.Usize.saturating_add 1#usize 1#usize) =
      2#usize := by
  have two : core.num.Usize.saturating_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [BinaryText.total]
    scalar_tac
  rw [two]
  unfold height
  split <;> rfl

def next (v : ValueLayout) : LayoutUse :=
  ⟨core.num.Usize.saturating_add v.usage.items 1#usize,
    core.num.Usize.saturating_add (core.num.Usize.saturating_add v.usage.bytes 0#usize) 41#usize⟩

private theorem measured (xs : List Number) (v : ValueLayout) (h : Matches xs v) (x : Number) :
    StackExtract.value.ValueLayout.child_size v (child x) 0#usize = .ok (next v, 2#usize) := by
  simp only [StackExtract.value.ValueLayout.child_size, StackExtract.value.LayoutUse.append,
    child, next, lift, Std.bind_ok, h.2.2.1, heightNext]

private theorem capped_add (n add cap : Nat) :
    min (min n cap + add) cap = min (n + add) cap := by
  simp only [Nat.min_def]
  split_ifs <;> omega

private theorem growth (xs : List Number) (v : ValueLayout) (h : Matches xs v) :
    (next v).items.val = min (xs.length + 2) Usize.max ∧
      (next v).bytes.val = min (41 * (xs.length + 1)) Usize.max := by
  simp only [next, BinaryText.total, h.1, h.2.1,
    show (0#usize).val = 0 by rfl, show (1#usize).val = 1 by rfl, show (41#usize).val = 41 by rfl,
    Nat.add_zero, Nat.mul_succ, min_eq_right (min_le_right (41 * xs.length) Usize.max)]
  constructor <;> rw [min_comm Usize.max, capped_add]

def add (xs : List Number) (v : ValueLayout) (x : Number) : ValueLayout :=
  ⟨next v, 2#usize, 4#u8, 4#u8, false, (xs ++ [x]).findSome? error⟩

private theorem pushed (lib : Library) (xs : List Number) (v : ValueLayout)
    (h : Matches xs v) (x : Number) :
    StackExtract.value.ValueLayout.push_sized v (child x) .Number none (next v) 2#usize =
      .ok (add xs v x) := by
  have other : StackExtract.value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq .Number .List =
      .ok false := by
    simp [StackExtract.value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq, StackExtract.value.ValueKind.read_discriminant]
  have mask : StackExtract.value.Kinds.union (kinds xs.length) 4#u8 = .ok 4#u8 := by
    unfold kinds
    split <;> simp only [StackExtract.value.Kinds.union, lift, Std.bind_ok] <;> rfl
  obtain ⟨_, _, _, proj, direct, funs, bad⟩ := h
  simp only [StackExtract.value.ValueLayout.push_sized, child, core.option.Option.is_none, Option.isNone_none, other,
    Bool.false_eq_true, ↓reduceIte,
    SumArguments.number_mask, Std.bind_ok, Std.uncurry_apply_pair, proj, direct, mask,
    lib.first, funs, bad, add, List.findSome?_append, List.findSome?_cons, List.findSome?_nil]
  cases error x <;> rfl

def Checks.append : Prop :=
  Library → ∀ (xs : List Number) (v : ValueLayout) (x : Number), Matches xs v →
    (IsNarrow x ∨ WideReads) →
    (do
      let item ← BinaryExtract.value.Value.layout (.Number x)
      StackExtract.value.ValueLayout.push v item .Number none) = .ok (add xs v x) ∧
    StackExtract.value.ValueLayout.check_depth (add xs v x) = .ok (.Ok ()) ∧
    Matches (xs ++ [x]) (add xs v x)

theorem append : Checks.append := by
  intro lib xs v x h reads
  obtain ⟨ni, nb⟩ := growth xs v h
  refine ⟨?_, rfl, ?_⟩
  · simp only [number lib x reads, bind_tc_ok, Std.bind_ok, StackExtract.value.ValueLayout.push, lib.key,
      measured xs v h, Std.uncurry_apply_pair, pushed lib xs v h]
  · simp [Matches, height, kinds, add, ni, nb]
    rfl

def memoryDiagnostic (span : Span) (operation : Str) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), operation,
    toStr "evaluation memory limit exceeded", none, toStr ""⟩

abbrev MemoryOption := BoundaryCallerPremises.OkOrElsePremise @StackExtract.core.option.Option.ok_or_else

theorem memory_refused (text : PowerDiagnostics.Text) (option : MemoryOption) (state : Evaluation) (span : Span)
    (op : Str) (bytes : Usize) (closed : Usize.checked_sub state.memory_remaining bytes = none) :
    spend_memory state span op bytes = .ok (.Err (.Failure (memoryDiagnostic span op)), state) := by
  have diagnostic : StackExtract.eval.state.memory_diagnostic span op = .ok (memoryDiagnostic span op) := by
    simp only [StackExtract.eval.state.memory_diagnostic, make text, Std.bind_ok,
      feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1, memoryDiagnostic]
  have missing : StackExtract.core.option.Option.ok_or_else
      StackExtract.eval.state.Evaluation.spend_memory.closure.Insts.CoreOpsFunctionFnOnceTupleDiagnostic
      (none : Option Usize) (span, op) = .ok (.Err (memoryDiagnostic span op)) := by
    erw [option _ _ _]
    change Std.bind (StackExtract.eval.state.memory_diagnostic span op)
      (fun d => .ok (core.result.Result.Err d)) = _
    rw [diagnostic, Std.bind_ok]
  simp only [spend_memory, closed, lift, Std.bind_ok]
  erw [missing]
  simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from, Std.bind_tc_eq]
  have converted : BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from
      (memoryDiagnostic span op) = .ok (.Failure (memoryDiagnostic span op)) := by rfl
  change Std.bind (Std.bind
    (BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from (memoryDiagnostic span op))
    (fun v => .ok (core.result.Result.Err (T := Unit) v)))
    (fun r => .ok (r, state)) = _
  rw [converted, Std.bind_ok, Std.bind_ok]

theorem memory_admitted (option : MemoryOption) (state : Evaluation) (span : Span) (op : Str) (bytes left : Usize)
    (paid : Usize.checked_sub state.memory_remaining bytes = some left) :
    spend_memory state span op bytes = .ok (.Ok (), { state with memory_remaining := left }) := by
  simp only [spend_memory, paid, lift, Std.bind_ok]
  erw [option _ _ _]
  simp only [BoundaryCallerPremises.okOrElseModel, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem list_backing_refused (text : PowerDiagnostics.Text) (option : MemoryOption) {T : Type}
    (build : core.ops.function.FnOnce T Unit (alloc.vec.Vec Value × ValueLayout))
    (state : Evaluation) (span : Span) (op : Str) (rows : Usize) (args : T)
    (header : Usize)
    (size : StackExtract.core.mem.size_of (OperandCall.value.CollectionBacking Value) = .ok header)
    (closed : Usize.checked_sub state.memory_remaining header = none) :
    list_from build state span op rows args = .ok (.Err (.Failure (memoryDiagnostic span op)), state) := by
  simp [list_from, size, memory_refused text option state span op header closed,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, Std.bind_ok]

theorem list_rows_refused (text : PowerDiagnostics.Text) (option : MemoryOption) {T : Type}
    (build : core.ops.function.FnOnce T Unit (alloc.vec.Vec Value × ValueLayout))
    (state : Evaluation) (span : Span) (op : Str) (rows : Usize) (args : T)
    (header rowSize used left : Usize)
    (size : StackExtract.core.mem.size_of (OperandCall.value.CollectionBacking Value) = .ok header)
    (row : StackExtract.core.mem.size_of Value = .ok rowSize)
    (payload : feelite.core.num.Usize.saturating_mul rows rowSize = .ok used)
    (paid : Usize.checked_sub state.memory_remaining header = some left)
    (closed : Usize.checked_sub left used = none) :
    list_from build state span op rows args =
      .ok (.Err (.Failure (memoryDiagnostic span op)), { state with memory_remaining := left }) := by
  simp [list_from, size, row, payload, memory_admitted option state span op header left paid,
    memory_refused text option { state with memory_remaining := left } span op _ closed,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, Std.bind_ok]

end
end Feelite.ModeLayout
