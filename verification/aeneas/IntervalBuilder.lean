import IntervalLiteralRun
import ModeLayout
import Batteries.Tactic.OpenPrivate

open Aeneas Aeneas.Std

namespace Feelite.IntervalBuilder

open feelite.number (Number)
open feelite.diagnostic (Span)
open OperandCall.value (Value ValueLayout Collection CollectionBacking)
open LinearIntervalExtract.eval.builtin_collection (ListBuilder)
open LinearIntervalExtract.iteration.iteration_output (Size)
open StackExtract.value (DepthLimit)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearIntervalExtract.eval.state.Evaluation (spend_memory list_from)
open IntervalInstructions (Failure)
open IntervalLiteralRun (Rows)
open RestatementView (IsNarrow WideReads)
open private make from PowerDiagnostics

noncomputable section

def emptyLayout : ValueLayout :=
  ⟨⟨1#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩

def empty : ListBuilder := ⟨alloc.vec.Vec.new _, ⟨emptyLayout⟩⟩

theorem initial : ListBuilder.new = .ok empty := by
  simp only [ListBuilder.new, Size.new,
    LinearIntervalExtract.value.ValueLayout.empty, StackExtract.value.ValueLayout.empty,
    StackExtract.value.LayoutUse.scalar, StackExtract.value.ValueLayout.scalar, Std.bind_ok]
  rfl

def Fill (n : Number) (i : Nat) (out : ListBuilder) : Prop :=
  out.values.val = List.replicate i (.Number n) ∧
    ModeLayout.Matches (List.replicate i n) out.logical_size.layout

theorem initial_fill (n : Number) : Fill n 0 empty := by
  simp (disch := scalar_tac) [Fill, empty, emptyLayout, ModeLayout.Matches, ModeLayout.height, ModeLayout.kinds]
  rfl

def depthFailure (span : Span) : Failure :=
  .Failure ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), toStr "for",
    toStr "resulting value depth", none, toStr ""⟩

theorem diagnose (text : PowerDiagnostics.Text) (span : Span) :
    LinearIntervalExtract.eval.collection_depth_limit span (toStr "for") = .ok (depthFailure span) := by
  simp only [LinearIntervalExtract.eval.collection_depth_limit, StackExtract.eval.collection_depth_limit,
    Std.bind_ok, make text, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
    BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from,
    feelite.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from, depthFailure]

def memoryFailure (span : Span) : Failure :=
  .Failure (ModeLayout.memoryDiagnostic span (toStr "for"))

structure MemorySizes (header width : Usize) : Prop where
  backing : LinearIntervalExtract.core.mem.size_of (CollectionBacking Value) = .ok header
  element : LinearIntervalExtract.core.mem.size_of Value = .ok width
  headerPositive : 0 < header.val
  elementPositive : 0 < width.val
  zeroPayload : feelite.core.num.Usize.saturating_mul 0#usize width = .ok 0#usize

def MemoryFits (header width : Usize) (remaining : Usize) : Nat → Prop
  | 0 => (remaining.checked_sub header).isSome = true
  | n + 1 =>
    match remaining.checked_sub width with
    | none => False
    | some left => MemoryFits header width left n


def Owned (rows : alloc.vec.Vec Value) (sz : Size) (c : Collection Value) : Prop :=
  BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global c.rows =
    .ok (⟨rows, sz.layout⟩ : CollectionBacking Value)

def Shared : Prop :=
  ∀ (b : CollectionBacking Value), ∃ a, StackExtract.alloc.rcs.arc.Arc.new b = .ok a ∧
    BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok b

theorem complete (lib : Shared) (n : Number) (i : Nat) (out : ListBuilder)
    (filled : Fill n i out) (nonempty : 0 < i) (allocated : i < Usize.max) :
    ∃ c, Owned out.values out.logical_size c ∧
      LinearIntervalExtract.value.Collection.with_layout out.values out.logical_size.layout = .ok c := by
  obtain ⟨a, build, owns⟩ := lib ⟨out.values, out.logical_size.layout⟩
  refine ⟨⟨a⟩, owns, ?_⟩
  have len : out.values.len.val = i := by simp [filled.1]
  have items : out.logical_size.layout.usage.items > out.values.len := by
    change out.values.len.val < out.logical_size.layout.usage.items.val
    rw [len, filled.2.1, List.length_replicate]
    omega
  have ne : out.values.length ≠ 0 := by simpa [filled.1] using Nat.ne_of_gt nonempty
  have ht : out.logical_size.layout.height ≠ 1#usize := by
    rw [filled.2.2.2.1, List.length_replicate, ModeLayout.height, ite_eq_right (Nat.ne_of_gt nonempty)]
    decide
  simp only [LinearIntervalExtract.value.Collection.with_layout, StackExtract.value.Collection.with_layout,
    items, ht, alloc.vec.Vec.is_empty, ne, decide_false, Bool.false_eq_true, eq_self, massert, ite_true,
    build, Std.bind_ok]

private theorem extend_layout (lib : ModeLayout.Library) (n : Number) (i : Nat) (out : ListBuilder)
    (filled : Fill n i out) (reads : IsNarrow n ∨ WideReads) :
    let layout := ModeLayout.add (List.replicate i n) out.logical_size.layout n
    out.logical_size.check_value (.Number n) = .ok (.Ok (), ⟨layout⟩) ∧
      ModeLayout.Matches (List.replicate (i + 1) n) layout := by
  obtain ⟨checked, _, matched⟩ := ModeLayout.append lib (List.replicate i n) out.logical_size.layout n filled.2 reads
  obtain ⟨item, read, pushed⟩ := NumberStorageProof.bind_returned checked
  refine ⟨?_, by simpa only [List.replicate_succ'] using matched⟩
  simp only [Size.check_value, StackExtract.iteration.iteration_output.Size.check_value,
    StackExtract.iteration.iteration_output.Size.check_child_layout, StackExtract.value.Value.kind,
    read, pushed, Std.bind_ok, Std.uncurry_apply_pair]

theorem append (lib : ModeLayout.Library) (n : Number) (i : Nat) (out : ListBuilder)
    (filled : Fill n i out) (allocated : i < Usize.max)
    (reads : IsNarrow n ∨ WideReads) :
    ∃ next : ListBuilder,
      out.logical_size.check_value (.Number n) = .ok (.Ok (), next.logical_size) ∧
      alloc.vec.Vec.push out.values (.Number n) = .ok next.values ∧ Fill n (i + 1) next := by
  obtain ⟨result, matched⟩ := extend_layout lib n i out filled reads
  have room : out.values.length < Usize.max := by simpa [filled.1] using allocated
  have bound : (out.values.val ++ [Value.Number n]).length ≤ Usize.max := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact room
  refine ⟨⟨IntervalMachine.vector (out.values.val ++ [Value.Number n]) bound, _⟩, result, ?_, ?_, ?_⟩
  · unfold alloc.vec.Vec.push
    have admitted : (decide (out.values.val.length + 1 ≤ U32.max) ||
        decide (out.values.val.length + 1 ≤ Usize.max)) = true := by
      simp [show out.values.val.length + 1 ≤ Usize.max from room]
    rw [dite_eq_left admitted]
    apply congrArg Result.ok
    apply alloc.vec.Vec.ext
    simp [List.concat_eq_append]
  · simp only [alloc.vec.Vec.from_val, filled.1, List.replicate_succ']
  · exact matched

def ResultValue (n : Number) (count : Nat) (v : Value) : Prop :=
  ∃ (xs : alloc.vec.Vec Value) (sz : Size) (c : Collection Value),
    xs.val = List.replicate count (.Number n) ∧ sz.layout.numeric_domain = ModeLayout.error n ∧
      Owned xs sz c ∧ v = .List c

private theorem debit_value {before amount left : Usize} (paid : before.checked_sub amount = some left) :
    left.val + amount.val = before.val := by
  have checked := Usize.checked_sub_bv_spec before amount
  rw [paid] at checked
  scalar_tac

private theorem no_debit (left : Usize) : left.checked_sub 0#usize = some left := by
  have checked := Usize.checked_sub_bv_spec left 0#usize
  cases paid : left.checked_sub 0#usize with
  | none => rw [paid] at checked; scalar_tac
  | some r => rw [paid] at checked; congr; apply UScalar.eq_of_val_eq; scalar_tac

theorem finish_list (option : ModeLayout.MemoryOption) (s : Evaluation) (span : Span)
    (header width left : Usize) (sizes : MemorySizes header width) (out : ListBuilder) (c : Collection Value)
    (paid : s.memory_remaining.checked_sub header = some left)
    (depth : StackExtract.value.ValueLayout.check_depth out.logical_size.layout = .ok (.Ok ()))
    (built : LinearIntervalExtract.value.Collection.with_layout out.values out.logical_size.layout = .ok c) :
    out.finish s span (toStr "for") = .ok (.Ok (.List c), {s with memory_remaining := left}) := by
  have charged := ModeLayout.memory_admitted option s span (toStr "for") header left paid
  have zero : spend_memory {s with memory_remaining := left} span (toStr "for") 0#usize =
      .ok (.Ok (), {s with memory_remaining := left}) :=
    ModeLayout.memory_admitted option _ _ _ _ _ (no_debit left)
  simp [ListBuilder.finish, list_from, sizes.backing, charged, sizes.element, sizes.zeroPayload, zero,
    ListBuilder.finish.closure.Insts.CoreOpsFunctionFnOnceTuplePairVecValueValueLayout.call_once,
    LinearIntervalExtract.iteration.iteration_output.Size.collection_layout,
    LinearIntervalExtract.value.ValueLayout.check_depth, depth, built, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.map_err]

private theorem mapFailure {body span value count out state} {p q : Failure → Prop}
    (rows : Rows body span value p count out state) (included : ∀ e, p e → q e) :
    Rows body span value q count out state := by
  induction rows with
  | record_refused recorded kept limited => exact .record_refused recorded kept (included _ limited)
  | more recorded context _ ih => exact .more recorded context ih
  | last recorded finished kept returned => exact .last recorded finished kept returned
  | finish_refused recorded finished kept limited => exact .finish_refused recorded finished kept (included _ limited)

theorem plan (lib : ModeLayout.Library) (share : Shared) (text : PowerDiagnostics.Text)
    (option : ModeLayout.MemoryOption) (header width : Usize) (sizes : MemorySizes header width)
    (span : Span) (n : Number) (count i : Nat) (out : ListBuilder) (s : Evaluation)
    (filled : Fill n i out) (bounded : i + s.memory_remaining.val ≤ Usize.max) (positive : 0 < count)
    (reads : IsNarrow n ∨ WideReads) :
    let fits := MemoryFits header width s.memory_remaining count
    ∃ v, Rows n span v (fun e => ¬ fits ∧ e = memoryFailure span) count out s ∧
      (fits → ResultValue n (i + count) v) ∧ (¬ fits → v = .Null) := by
  induction count generalizing i out s with
  | zero => omega
  | succ j ih =>
    dsimp only
    cases rowDebit : s.memory_remaining.checked_sub width with
    | none =>
      have refused := ModeLayout.memory_refused text option s span (toStr "for") width rowDebit
      have check := (extend_layout lib n i out filled reads).1
      have recorded : out.push s span (toStr "for") (.Number n) = .ok
          (.Err (memoryFailure span), ⟨out.values, ⟨ModeLayout.add (List.replicate i n) out.logical_size.layout n⟩⟩, s) := by
        simp [ListBuilder.push, check, sizes.element, refused, memoryFailure, core.result.Result.map_err,
          core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      have noRoom : ¬ MemoryFits header width s.memory_remaining (j + 1) := by simp [MemoryFits, rowDebit]
      exact ⟨.Null, .record_refused recorded (by cases s; rfl) ⟨noRoom, rfl⟩, fun h => (noRoom h).elim, fun _ => rfl⟩
    | some left =>
      have spent := debit_value rowDebit
      have useful := sizes.elementPositive
      obtain ⟨next, check, push, updated⟩ := append lib n i out filled (by omega) reads
      let charged := {s with memory_remaining := left}
      have paid := ModeLayout.memory_admitted option s span (toStr "for") width left rowDebit
      have recorded : out.push s span (toStr "for") (.Number n) = .ok (.Ok (), next, charged) := by
        simp [ListBuilder.push, check, sizes.element, paid, push, charged, core.result.Result.map_err,
          core.result.Result.Insts.CoreOpsTry.branch]
      have rest : MemoryFits header width s.memory_remaining (j + 1) = MemoryFits header width left j := by
        simp only [MemoryFits, rowDebit]
      rw [rest]
      cases j with
      | zero =>
        cases backingDebit : left.checked_sub header with
        | none =>
          have failed := ModeLayout.list_backing_refused text option
            ListBuilder.finish.closure.Insts.CoreOpsFunctionFnOnceTuplePairVecValueValueLayout
            charged span (toStr "for") 0#usize (next.values, next.logical_size) header sizes.backing backingDebit
          have noRoom : ¬ MemoryFits header width left 0 := by simp [MemoryFits, backingDebit]
          exact ⟨.Null, .finish_refused recorded failed rfl ⟨noRoom, rfl⟩, fun h => (noRoom h).elim, fun _ => rfl⟩
        | some final =>
          have backed := debit_value backingDebit
          have overhead := sizes.headerPositive
          obtain ⟨c, owned, built⟩ := complete share n (i + 1) next updated (by omega) (by omega)
          have depth : StackExtract.value.ValueLayout.check_depth next.logical_size.layout = .ok (.Ok ()) := by
            simp only [StackExtract.value.ValueLayout.check_depth, updated.2.2.2.1, List.length_replicate,
              ModeLayout.height, Nat.succ_ne_zero, ↓reduceIte, StackExtract.limits.MAX_VALUE_DEPTH]
            rfl
          have finished := finish_list option charged span header width final sizes next c backingDebit depth built
          refine ⟨.List c, .last recorded finished rfl rfl, fun _ => ⟨_, _, c, updated.1, ?_, owned, rfl⟩, ?_⟩
          · simpa only [List.findSome?_replicate, Nat.succ_ne_zero, ↓reduceIte] using updated.2.2.2.2.2.2.2
          · intro noRoom
            exact (noRoom (by simp [MemoryFits, backingDebit])).elim
      | succ j =>
        obtain ⟨v, remaining, result, fail⟩ :=
          ih (i + 1) next charged updated (by change i + 1 + left.val ≤ Usize.max; omega) (by omega)
        have countEq : i + 1 + (j + 1) = i + (j + 1 + 1) := by omega
        rw [countEq] at result
        exact ⟨v, .more recorded rfl remaining, result, fail⟩

end
end Feelite.IntervalBuilder
