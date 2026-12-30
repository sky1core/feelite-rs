import ModeLayout
import ModeReader
import MedianReader
import RankDispatch
import ExactStack
import NumberStorageProof
import RestatementView
import SumReader

namespace Feelite.ModeBoundary

open Aeneas Aeneas.Std Result
open RestatementView (Run WideReads WideCopyValue IsNarrow CloneReturns stored)
open feelite.number (WideSlots)
open BoundarySpec (Number Outcome Failure Span)
open OperandCall.value (Value ValueLayout Collection)
open StackExtract.eval.builtin_aggregate (mode mode_next)
open StackExtract.iteration.iteration_output (Size)
open ModeLayout (Matches capacity)
open ModeReader (Item Iter unpack iterator)
open ModeRuns (maximum select runs Modes)
open PowerDiagnostics (Text)
open IteratorItems (Yields)
open core.iter.traits.collect.IntoIterator (Blanket)
open private make from PowerDiagnostics

noncomputable section

def overflow (span : Span) (op : Str) : Failure :=
  .Failure ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), op, toStr "resulting value size", none, toStr ""⟩

def ResultOf (xs : List Number) (span : Span) (op : Str) (r : Outcome Value) : Prop :=
  if xs.length ≤ capacity then
    ∃ c : Collection Value, r = .Ok (.List c) ∧ c.rows.val.rows.val = xs.map Value.Number ∧
      Matches xs c.rows.val.layout
  else r = .Err (overflow span op)

private theorem rejected (text : Text) (span : Span) (op : Str) :
    StackExtract.eval.collection_size_limit .Bytes span op = .ok (overflow span op) := by
  simp only [StackExtract.eval.collection_size_limit, make text, Std.bind_ok,
    feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1, overflow]
  rfl

private theorem close (create : RankDispatch.New) (out : alloc.vec.Vec Value)
    (layout : ValueLayout) (xs : List Number) (row : out.val = xs.map Value.Number)
    (valid : Matches xs layout) :
    StackExtract.value.Collection.with_layout out layout = .ok ⟨⟨⟨out, layout⟩⟩⟩ := by
  have len : out.length = xs.length := by change out.val.length = _; rw [row, List.length_map]
  have extra : layout.usage.items > out.len := by
    change out.len.val < layout.usage.items.val
    rw [alloc.vec.Vec.len_val, len, valid.1]
    omega
  have empty : (layout.height = 1#usize) = (out.length = 0) := by
    rw [valid.2.2.2.1, len, ModeLayout.height]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
  unfold RankDispatch.New at create
  simp only [StackExtract.value.Collection.with_layout, extra, massert, ↓reduceIte, Std.bind_ok,
    alloc.vec.Vec.is_empty, decide_eq_true_eq, empty, eq_self, create]

abbrev fromReader :=
  StackExtract.core.iter.sources.from_fn.FromFn.Insts.CoreIterTraitsIteratorIterator.next ModeReader.read

private theorem runOk {α : Type} {x : α} {condition : Prop} {post : α → Prop}
    (h : post x) : Run condition (.ok x) post :=
  ⟨fun _ eq => Result.ok_injective eq ▸ h, fun _ => ⟨x, rfl⟩⟩

private theorem runBind {α β : Type} {condition firstCondition : Prop} {m : Result α}
    {next : α → Result β} {p : α → Prop} {q : β → Prop}
    (first : Run firstCondition m p) (requires : condition → firstCondition)
    (tail : ∀ a, p a → Run condition (next a) q) : Run condition (Std.bind m next) q := by
  constructor
  · intro r hr
    obtain ⟨a, ha, hb⟩ := NumberStorageProof.bind_returned hr
    exact (tail a (first.1 a ha)).1 r hb
  · intro h
    obtain ⟨a, ha⟩ := first.2 (requires h)
    obtain ⟨r, hr⟩ := (tail a (first.1 a ha)).2 h
    exact ⟨r, by rw [ha, Std.bind_ok, hr]⟩

def SelectedCloneReturns (xs : List Number) : Prop :=
  ∀ n ∈ xs.take (capacity + 1), match n with
    | .Narrow _ => True
    | .Wide p => CloneReturns p

private theorem copyRun (x : Number) (content : IsNarrow x ∨ WideCopyValue) :
    Run (match x with | .Narrow _ => True | .Wide p => CloneReturns p)
      (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone x) (· = x) := by
  cases x with
  | Narrow n => rw [ExactStack.copy (.Narrow n)]; exact runOk rfl
  | Wide p => exact ExactStack.copy (.Wide p) (content.resolve_left (by simp [IsNarrow]))

private theorem drain (create : RankDispatch.New) (lib : ModeLayout.Library)
    (text : Text) (span : Span) (op : Str) (high : Usize)
    (items : List Item) (it : Iter) (xs : List Number) (out : alloc.vec.Vec Value) (v : ValueLayout)
    (trace : Yields (Blanket iterator) it items) (row : out.val = xs.map Value.Number)
    (valid : Matches xs v) (le : xs.length ≤ capacity)
    (reads : ∀ x ∈ select high.val (items.map unpack), IsNarrow x ∨ WideReads)
    (copy : ∀ x ∈ (select high.val (items.map unpack)).take (capacity + 1 - xs.length),
      IsNarrow x ∨ WideCopyValue) :
    Run (∀ x ∈ (select high.val (items.map unpack)).take (capacity + 1 - xs.length),
      match x with | .Narrow _ => True | .Wide p => CloneReturns p)
      (mode_next it op span ⟨v⟩ high out)
      (ResultOf (xs ++ select high.val (items.map unpack)) span op) := by
  induction items generalizing it xs out v with
  | nil =>
    obtain ⟨last, stop⟩ := trace
    change fromReader it = .ok (none, last) at stop
    unfold fromReader ModeReader.read at stop
    rw [StackExtract.eval.builtin_aggregate.mode_next.eq_def]
    simp only [stop, Std.bind_ok, Std.uncurry_apply_pair, Size.collection_layout, close create out v xs row valid]
    apply runOk
    simp only [List.map_nil, select, List.filter_nil, List.append_nil, ResultOf, le, ↓reduceIte]
    exact ⟨_, rfl, row, valid⟩
  | cons p ps ih =>
    obtain ⟨x, n⟩ := p
    obtain ⟨after, read, tail⟩ := trace
    change fromReader it = .ok (some (x, n), after) at read
    unfold fromReader ModeReader.read at read
    rw [StackExtract.eval.builtin_aggregate.mode_next.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, List.map_cons] at reads copy ⊢
    by_cases counted : n = high
    · subst n
      have selected : select high.val (unpack (x, high) :: ps.map unpack) =
          x :: select high.val (ps.map unpack) := by simp [select, unpack]
      rw [selected] at reads copy ⊢
      have remaining : capacity + 1 - xs.length = capacity - xs.length + 1 := by omega
      rw [remaining, List.take_succ_cons] at copy ⊢
      simp only [eq_self, ↓reduceIte]
      refine runBind (copyRun x (copy x (List.mem_cons_self ..))) ?_ ?_
      · intro returns
        have first := returns x (List.mem_cons_self ..)
        cases x <;> exact first
      intro n same
      subst n
      obtain ⟨grow, changeSize⟩ := ModeLayout.append lib xs v x valid le (reads x (List.mem_cons_self ..))
      simp only [grow, Std.bind_ok]
      by_cases room : xs.length < capacity
      · have small : out.val.length < Usize.max := by
          rw [row, List.length_map]
          exact room.trans_le (by unfold capacity; scalar_tac)
        obtain ⟨larger, push, rows⟩ := DivisionProof.checked (alloc.vec.Vec.push_spec out (.Number x) small)
        have updated : larger.val = (xs ++ [x]).map Value.Number := by simp [rows, row]
        have left : capacity + 1 - (xs ++ [x]).length = capacity - xs.length := by
          simp
        have h := ih after (xs ++ [x]) larger (ModeLayout.add xs v x) tail updated changeSize
          (by simp; omega) (fun y hy => reads y (List.mem_cons_of_mem _ hy))
          (fun y hy => copy y (List.mem_cons_of_mem _ (left ▸ hy)))
        rw [left] at h
        simp only [room, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.map_err,
          core.result.Result.Insts.CoreOpsTry.branch, push]
        simp only [List.append_assoc, List.singleton_append] at h
        exact ⟨h.1, fun returns => h.2 (fun y hy => returns y (List.mem_cons_of_mem _ hy))⟩
      · have large : ¬ (xs ++ x :: select high.val (ps.map unpack)).length ≤ capacity := by
          simp only [List.length_append, List.length_cons]; omega
        simp only [room, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.map_err,
          mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleSizeLimitEvaluationFailure,
          mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleSizeLimitEvaluationFailure.call_once,
          rejected text, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          bind_tc_ok]
        apply runOk
        rw [ResultOf, ite_eq_right large]
    · have different := mt (UScalar.eq_equiv n high).mpr counted
      have skipped : select high.val (unpack (x, n) :: ps.map unpack) =
          select high.val (ps.map unpack) := by simp [select, unpack, different]
      rw [skipped] at reads copy ⊢
      rw [ite_eq_right counted]
      exact ih after xs out v tail row valid le reads copy

structure Library : Prop where
  magnitude : NumberMagnitude.Contracts
  read : ModeReader.Library
  generate : ModeReader.FromClosure
  map : ModeReader.MapCounts
  max : ModeReader.Max
  layout : ModeLayout.Library
  create : RankDispatch.New
  text : Text

private def initial : ValueLayout :=
  ⟨⟨1#usize, 0#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩

private theorem validEmpty : Matches [] initial := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Checks.result : Prop :=
  Library → ∀ (s : Slice Number) (span : Span) (op : Str),
    let selected := select (maximum (runs s.val)) (runs s.val)
    ((∀ n ∈ s.val, IsNarrow n) ∨ WideReads) →
    ((∀ n ∈ selected.take (capacity + 1), IsNarrow n) ∨ WideCopyValue) →
    Run (SelectedCloneReturns selected) (mode s op span) (ResultOf selected span op)

private theorem selectedFromInput {xs : List Number} {n : ℕ} {x : Number}
    (h : x ∈ select n (runs xs)) : x ∈ xs := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  have member := (List.mem_filter.mp hr).1
  clear h hr
  induction xs using runs.induct with
  | case1 => simp [runs] at member
  | case2 a tail ih =>
    rw [runs] at member
    rcases List.mem_cons.mp member with same | later
    · simp [same]
    · exact List.mem_cons_of_mem _ ((List.dropWhile_sublist _).subset (ih later))

theorem result : Checks.result := by
  intro lib s span op
  dsimp only
  intro reads copying
  obtain ⟨it, items, start, trace, values⟩ :=
    ModeReader.scanned lib.magnitude lib.read lib.generate s (Or.inr reads)
  obtain ⟨m, o, mapRun, maxRun, high⟩ := ModeReader.frequency lib.map lib.max it items trace
  have init : Size.new = .ok ⟨initial⟩ := by
    simp only [Size.new, StackExtract.value.ValueLayout.empty, StackExtract.value.LayoutUse.scalar,
      StackExtract.value.ValueLayout.scalar, StackExtract.value.Kinds.EMPTY, Std.bind_ok, initial]
  have same : select (core.option.Option.unwrap_or o 0#usize).val (items.map unpack) =
      select (maximum (runs s.val)) (runs s.val) := by rw [high, values]
  have ran := drain lib.create lib.layout lib.text span op
    (core.option.Option.unwrap_or o 0#usize) items it [] (alloc.vec.Vec.new Value) initial trace
    rfl validEmpty (Nat.zero_le _) (fun x hx => by
      rw [same] at hx
      exact reads.elim (fun narrow => Or.inl (narrow x (selectedFromInput hx))) Or.inr)
    (fun x hx => by
      rw [same, List.length_nil, Nat.sub_zero] at hx
      exact copying.elim (fun narrow => Or.inl (narrow x hx)) Or.inr)
  rw [same, List.nil_append, List.length_nil, Nat.sub_zero] at ran
  unfold ModeReader.counts ModeReader.iterator ModeReader.read ModeReader.snd at mapRun
  unfold ModeReader.largest ModeReader.mapped ModeReader.iterator ModeReader.read ModeReader.snd at maxRun
  simp only [mode, init, start, mapRun, maxRun, lift, Std.bind_ok]
  exact ran

open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open SumDispatch (Transpose cost)
open feelite.feelite_decnum (DecimalScale)

def Checks.delivered : Prop :=
  Library → SumReader.Filter → MedianReader.Extend → MedianReader.Sorts →
    ∀ (s : Slice Value) (xs : List Number) (scale : DecimalScale) (span : Span) (op : Str),
      SumReader.Numbers s xs →
      (xs ≠ [] → WideReads) →
      ∃ out, Modes xs out ∧
        (((∀ n ∈ out.take (capacity + 1), IsNarrow n) ∨ WideCopyValue) →
        (∀ slots : WideSlots,
          Run (SelectedCloneReturns out)
            (StackExtract.eval.builtin_aggregate.evaluate slots (.Numeric .Mode s) scale span op)
            (fun (r, next) => next = slots ∧ ResultOf out span op r)) ∧
        ∀ (a b : Evaluation) (args : BuiltinArguments) (units : Usize),
          SumArguments.Backing → Transpose →
          SumArguments.request span op args = .Ok s → cost args.values = .ok units →
          PowerBudgetExtract.eval.account_data a span op units = .ok (.Ok (), b) →
          Run (SelectedCloneReturns out)
            (eval_builtin_values a span (.Regular (.Aggregate (.Numeric .Mode))) op args)
            (fun (r, next) => next = b ∧ ResultOf out span op r))

theorem delivered : Checks.delivered := by
  intro lib filter extend sort s xs scale span op numbers reads
  obtain ⟨out, facts, execution⟩ :
      ∃ out, Modes xs out ∧
        (((∀ n ∈ out.take (capacity + 1), IsNarrow n) ∨ WideCopyValue) →
          ∀ slots, Run (SelectedCloneReturns out) (RankDispatch.mostFrequent slots s span op)
            (fun (r, next) => next = slots ∧ ResultOf out span op r)) := by
    by_cases empty : s.val.length = 0
    · have nil : xs = [] := List.length_eq_zero_iff.mp (by rwa [numbers, List.length_map] at empty)
      subst xs
      refine ⟨[], ⟨by simp, 0, by simp [ModeRuns.bucket], by simp, by simp [ModeRuns.bucket]⟩, ?_⟩
      intro _ slots
      simp only [RankDispatch.mostFrequent, empty, ↓reduceIte]
      apply runOk
      refine ⟨rfl, ?_⟩
      rw [ResultOf, List.length_nil, ite_eq_left (Nat.zero_le _)]
      exact ⟨_, rfl, rfl, validEmpty⟩
    have wide : WideReads := reads (fun nil => empty (by rw [numbers, nil]; rfl))
    obtain ⟨v, collected, hv⟩ := MedianReader.collect filter extend s xs numbers
    obtain ⟨ys, sorted, _, order, buckets⟩ :=
      sort feelite.eval.builtin_aggregate.aggregate_sort.sort.closure.Insts.CoreOpsFunctionFnMutPairShared4Shared2NumberShared5Shared3NumberOrdering
        () (fun n => BoundarySpec.value (stored n)) v.slice
        (fun x y => ModeReader.compareValues lib.magnitude x y (Or.inl wide))
    let sortedSlice := alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut v).2 ys)
    have view : sortedSlice.val = ys.val := Slice.from_val _ _
    have sortCall : StackExtract.eval.builtin_aggregate.aggregate_sort.sort v.slice = .ok ys := by
      simpa [StackExtract.eval.builtin_aggregate.aggregate_sort.sort,
        feelite.eval.builtin_aggregate.aggregate_sort.sort_numbers,
        feelite.eval.builtin_aggregate.aggregate_sort.sort] using sorted
    refine ⟨select (maximum (runs ys.val)) (runs ys.val), ModeRuns.correct order ?_, ?_⟩
    · intro q
      have source : v.slice.val = xs := hv
      simpa only [ModeRuns.bucket, source] using buckets q
    · intro copying slots
      have relevant := result lib sortedSlice span op (Or.inr wide) (by simpa [view] using copying)
      rw [view] at relevant
      simp only [RankDispatch.mostFrequent, empty, ↓reduceIte, collected, Std.bind_ok, lift,
        alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, sortCall]
      exact NumberStorageProof.run_map relevant (fun _ h => ⟨rfl, h⟩)
  refine ⟨out, facts, fun copies => ⟨?_, ?_⟩⟩
  · intro slots
    rw [RankDispatch.modeSelection lib.create slots s scale span op]
    exact execution copies slots
  · intro a b args units access transpose bound count paid
    rw [RankDispatch.modes lib.text access transpose lib.create a span op args, bound]
    simp only [count, paid, Std.bind_ok, Std.uncurry_apply_pair]
    exact NumberStorageProof.run_map (execution copies b.wide_slots) (fun _ h => ⟨rfl, h.2⟩)

end
end Feelite.ModeBoundary

#print axioms Feelite.ModeReader.scanned
#print axioms Feelite.ModeLayout.append
#print axioms Feelite.ModeBoundary.result
#print axioms Feelite.ModeBoundary.delivered
