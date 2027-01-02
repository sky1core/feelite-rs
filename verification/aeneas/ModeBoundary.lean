import ModeLayout
import ModeReader
import MedianReader
import RankDispatch
import ExactStack
import NumberStorageProof
import RestatementView
import SumReader
import RoundedPowerDriverSpec

namespace Feelite.ModeBoundary

open Aeneas Aeneas.Std Result
open RestatementView (Run WideReads WideCopyValue IsNarrow CloneReturns stored)
open feelite.number (WideSlots)
open BoundarySpec (Number Outcome Failure Span)
open OperandCall.value (Value ValueLayout Collection)
open StackExtract.eval.builtin_aggregate (mode)
open StackExtract.eval.state.Evaluation (list list_from list_loop)
open PowerBudgetExtract.eval.state (Evaluation)
open ModeLayout (Matches)
open feelite.core.num.Usize (saturating_mul)
open ModeReader (Item Iter unpack iterator)
open ModeRuns (maximum select runs Modes)
open PowerDiagnostics (Text)
open IteratorItems (Yields)
open core.iter.traits.collect.IntoIterator (Blanket)
open private make from PowerDiagnostics

noncomputable section

structure ListSizes (header element : Usize) : Prop where
  backing : StackExtract.core.mem.size_of (OperandCall.value.CollectionBacking Value) = .ok header
  row : StackExtract.core.mem.size_of Value = .ok element
  headerPositive : 0 < header.val
  rowPositive : 0 < element.val

def HasListMemory (memory : Usize) (rows : Nat) (fits : Bool) : Prop :=
  ∃ header element, ListSizes header element ∧
    match Usize.checked_sub memory header with
    | none => fits = false
    | some afterHeader => (min (rows * element.val) Usize.max ≤ afterHeader.val ↔ fits = true)

def ResultOf (xs : List Number) (span : Span) (op : Str) (s : Evaluation)
    (r : Outcome Value × Evaluation) : Prop :=
  ∃ header element, ListSizes header element ∧
    match Usize.checked_sub s.memory_remaining header with
    | none => r = (.Err (.Failure (ModeLayout.memoryDiagnostic span op)), s)
    | some afterHeader =>
      let used := min (xs.length * element.val) Usize.max
      if used ≤ afterHeader.val then
        ∃ c : Collection Value, r.1 = .Ok (.List c) ∧
          c.rows.val.rows.val = xs.map Value.Number ∧ Matches xs c.rows.val.layout ∧
          r.2 = { s with memory_remaining := r.2.memory_remaining } ∧
          r.2.memory_remaining.val = afterHeader.val - used
      else r = (.Err (.Failure (ModeLayout.memoryDiagnostic span op)),
          { s with memory_remaining := afterHeader })

private theorem close (create : RankDispatch.New) (out : alloc.vec.Vec Value)
    (layout : ValueLayout) (xs : List Number) (row : out.val = xs.map Value.Number)
    (valid : Matches xs layout) (fits : xs.length < Usize.max) :
    StackExtract.value.Collection.with_layout out layout = .ok ⟨⟨⟨out, layout⟩⟩⟩ := by
  have len : out.length = xs.length := by change out.val.length = _; rw [row, List.length_map]
  have extra : layout.usage.items > out.len := by
    change out.len.val < layout.usage.items.val
    rw [alloc.vec.Vec.len_val, len, valid.1]
    omega
  have empty : (layout.height = 1#usize) = (out.length = 0) := by
    rw [valid.2.2.1, len, ModeLayout.height]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
  unfold RankDispatch.New at create
  simp only [StackExtract.value.Collection.with_layout, extra, massert, ↓reduceIte, Std.bind_ok,
    alloc.vec.Vec.is_empty, decide_eq_true_eq, empty, eq_self, create]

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
  ∀ n ∈ xs, RestatementView.NumberCloneReturns n

private theorem copyRun (x : Number) (content : IsNarrow x ∨ WideCopyValue) :
    Run (RestatementView.NumberCloneReturns x)
      (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone x) (· = x) := by
  cases x with
  | Narrow n => rw [ExactStack.copy (.Narrow n)]; exact runOk rfl
  | Wide p => exact ExactStack.copy (.Wide p) (content.resolve_left (by simp [IsNarrow]))

open core.iter.traits.iterator (Iterator)
open core.iter.adapters.map (Map)
open StackExtract.core.iter.adapters.filter (Filter)

abbrev predicate :=
  mode.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7PairShared5NumberUsizeBool

abbrev copier :=
  mode.closure_2.Insts.CoreOpsFunctionFnMutTuplePairShared5NumberUsizeValue

abbrev filtered :=
  StackExtract.core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iterator predicate

abbrev mapped :=
  StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator filtered copier

def FilterItems : Prop :=
  ∀ (it : Iter) (items : List Item) (high : Usize) (test : Item → Bool),
    (∀ x, predicate.call_mut high x = .ok (test x, high)) →
    Yields (Blanket iterator) it items →
    ∃ next, StackExtract.core.iter.traits.iterator.Iterator.filter.default iterator predicate it high =
      .ok next ∧ Yields (Blanket filtered) next (items.filter test)

def MapItems : Prop :=
  (∀ it, StackExtract.core.iter.traits.iterator.Iterator.map.default filtered copier it () = .ok ⟨it, ()⟩) ∧
  ∀ (it : Filter Iter Usize),
    mapped.next ⟨it, ()⟩ = (do
      let (x, next) ← filtered.next it
      match x with
      | none => .ok (none, ⟨next, ()⟩)
      | some x =>
        let (v, f) ← copier.call_mut () x
        .ok (some v, ⟨next, f⟩))

def ListIter : Prop :=
  ∀ rows : alloc.vec.Vec Value,
    RootCall.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global rows =
      .ok ⟨rows.slice, 0⟩

structure Library : Prop where
  magnitude : NumberMagnitude.Contracts
  read : ModeReader.Library
  generate : ModeReader.FromClosure
  map : ModeReader.MapCounts
  max : ModeReader.Max
  filterItems : FilterItems
  mapItems : MapItems
  listIter : ListIter
  layout : ModeLayout.Library
  create : RankDispatch.New
  memoryOption : ModeLayout.MemoryOption
  sizes : ∃ header element, ListSizes header element
  multiply : RoundedPowerDriver.SaturatingMulFor saturating_mul
  text : Text

private def initial : ValueLayout :=
  ⟨⟨1#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩

private theorem validEmpty : Matches [] initial := by
  simp [Matches, initial, ModeLayout.height, ModeLayout.kinds]
  exact ⟨by scalar_tac, rfl⟩

def Checks.result : Prop :=
  Library → ∀ (s : Slice Number) (span : Span) (op : Str) (state : Evaluation),
    let selected := select (maximum (runs s.val)) (runs s.val)
    ((∀ n ∈ s.val, IsNarrow n) ∨ WideReads) →
    ((∀ n ∈ selected, IsNarrow n) ∨ WideCopyValue) →
    Run (SelectedCloneReturns selected) (mode state s op span) (ResultOf selected span op state)

private theorem selectedSublist (xs : List Number) (n : Nat) :
    (select n (runs xs)).Sublist xs := by
  induction xs using runs.induct with
  | case1 => simp [runs, select]
  | case2 a tail ih =>
    have later := ih.trans (List.dropWhile_sublist _)
    rw [runs, select, List.filter_cons]
    split
    · exact later.cons_cons a
    · exact later.cons a

private theorem iterToList (m : MapItems) (it : Filter Iter Usize) (items : List Item)
    (trace : Yields (Blanket filtered) it items) (acc : List Value)
    (copies : ∀ x ∈ items, IsNarrow x.1 ∨ WideCopyValue) :
    Run (SelectedCloneReturns (items.map Prod.fst))
      (alloc.vec.FromIteratorVec.iterToList mapped ⟨it, ()⟩ acc)
      (· = acc.reverse ++ items.map (Value.Number ∘ Prod.fst)) := by
  induction items generalizing it acc with
  | nil =>
    obtain ⟨last, stop⟩ := trace
    change filtered.next it = .ok (none, last) at stop
    have lastCall : mapped.next ⟨it, ()⟩ = .ok (none, ⟨last, ()⟩) := by
      rw [m.2, stop]
      erw [Std.bind_ok]
      rfl
    rw [alloc.vec.FromIteratorVec.iterToList, lastCall]
    erw [Std.bind_ok]
    simp only [List.map_nil, List.append_nil]
    exact runOk rfl
  | cons x xs ih =>
    obtain ⟨next, step, tail⟩ := trace
    rcases x with ⟨x, count⟩
    change filtered.next it = .ok (some (x, count), next) at step
    have nextCall : mapped.next ⟨it, ()⟩ =
        Std.bind (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone x)
          (fun y => .ok (some (.Number y), ⟨next, ()⟩)) := by
      rw [m.2, step]
      erw [Std.bind_ok]
      change Std.bind (Std.bind (LinearExactExtract.number.Number.Insts.CoreCloneClone.clone x)
        (fun y => .ok (Value.Number y, ())))
        (fun (v, f) => .ok (some v, (⟨next, f⟩ : Map (Filter Iter Usize) mode.closure_2))) = _
      simp only [Std.bind_assoc, Std.bind_ok]
      rfl
    rw [alloc.vec.FromIteratorVec.iterToList, nextCall]
    simp only [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
    refine runBind (copyRun x (copies _ (List.mem_cons_self ..)))
      (fun h => h x (List.mem_cons_self ..)) ?_
    intro y same
    subst y
    have remaining := ih next tail (Value.Number x :: acc)
      (fun y hy => copies y (List.mem_cons_of_mem _ hy))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons,
      Function.comp_apply] at remaining ⊢
    exact ⟨remaining.1, fun h => remaining.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem collect (m : MapItems) (it : Filter Iter Usize) (items : List Item)
    (trace : Yields (Blanket filtered) it items)
    (copies : ∀ x ∈ items, IsNarrow x.1 ∨ WideCopyValue)
    (fit : items.length ≤ Usize.max) :
    Run (SelectedCloneReturns (items.map Prod.fst))
      (core.iter.traits.iterator.Iterator.collect.default mapped
        (core.iter.traits.collect.FromIteratorVec Value) ⟨it, ()⟩)
      (fun v => v.val = (items.map Prod.fst).map Value.Number) := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Std.bind_ok]
  refine runBind (iterToList m it items trace [] copies) id ?_
  intro rows same
  have len : rows.length ≤ Usize.max := by simpa [same] using fit
  simp only [dite_eq_left len]
  apply runOk
  simpa [List.map_map, alloc.vec.Vec.from_val] using same

private theorem listLayout (lib : ModeLayout.Library) (v : Slice Value)
    (i : Nat) (seen : List Number) (layout : ValueLayout) (xs : List Number)
    (rest : v.val.drop i = xs.map Value.Number)
    (valid : Matches seen layout) (reads : ∀ x ∈ xs, IsNarrow x ∨ WideReads) :
    ∃ out, list_loop ⟨v, i⟩ layout = .ok out ∧ Matches (seen ++ xs) out := by
  induction xs generalizing i seen layout with
  | nil =>
    have last : ¬ i < v.len.val := by
      change ¬ i < v.val.length
      have h := congrArg List.length rest
      simp only [List.length_drop, List.map_nil, List.length_nil] at h
      omega
    refine ⟨layout, ?_, by simpa using valid⟩
    rw [list_loop, loop.eq_1]
    simp only [list_loop.body, core.slice.iter.IteratorSliceIter.next, dite_eq_right last,
      Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    have lt : i < v.val.length := by
      have h := congrArg List.length rest
      simp only [List.length_drop, List.length_map, List.length_cons] at h
      omega
    rw [List.drop_eq_getElem_cons lt, List.map_cons] at rest
    obtain ⟨head, tail⟩ := List.cons.inj rest
    have item : core.slice.iter.IteratorSliceIter.next ⟨v, i⟩ =
        .ok (some (.Number x), ⟨v, i + 1⟩) := by
      have bound : i < v.len.val := by rwa [Slice.len_val]
      simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left bound]
      rw [← head]
      rfl
    obtain ⟨append, _, keep⟩ := ModeLayout.append lib seen layout x valid (reads x (List.mem_cons_self ..))
    obtain ⟨out, run, result⟩ := ih (i + 1) (seen ++ [x]) (ModeLayout.add seen layout x)
      tail keep (fun y hy => reads y (List.mem_cons_of_mem _ hy))
    refine ⟨out, ?_, by simpa [List.append_assoc] using result⟩
    have body : list_loop.body ⟨v, i⟩ layout =
        .ok (.cont (⟨v, i + 1⟩, ModeLayout.add seen layout x)) := by
      simp only [list_loop.body, item, Std.bind_ok, Std.uncurry_apply_pair, StackExtract.value.Value.kind]
      rw [← Std.bind_assoc]
      simp only [Std.bind_tc_eq] at append
      rw [append, Std.bind_ok]
    rw [list_loop, loop.eq_1]
    simp only [body, Std.bind_ok]
    exact run

private theorem listResult (lib : Library) (s : Evaluation) (span : Span) (op : Str)
    (xs : List Number) (rows : alloc.vec.Vec Value)
    (values : rows.val = xs.map Value.Number) (reads : ∀ x ∈ xs, IsNarrow x ∨ WideReads)
    (condition : Prop) : Run condition (list s span op rows) (ResultOf xs span op s) := by
  have init : StackExtract.value.ValueLayout.empty = .ok initial := by
    simp only [StackExtract.value.ValueLayout.empty, StackExtract.value.LayoutUse.scalar,
      StackExtract.value.ValueLayout.scalar, StackExtract.value.Kinds.EMPTY, Std.bind_ok, initial]
  obtain ⟨layout, measured, valid⟩ := listLayout lib.layout rows.slice 0 [] initial xs
    (by rw [List.drop_zero]; exact values) validEmpty reads
  simp only [List.nil_append] at valid
  have depth : StackExtract.value.ValueLayout.check_depth layout = .ok (.Ok ()) := by
    simp only [StackExtract.value.ValueLayout.check_depth, valid.2.2.1, ModeLayout.height]
    split <;> rfl
  simp only [list, init, Std.bind_ok]
  have beginIter := lib.listIter rows
  erw [beginIter, Std.bind_ok, measured, Std.bind_ok]
  obtain ⟨header, element, sizes⟩ := lib.sizes
  let build := StackExtract.eval.state.Evaluation.list.closure.Insts.CoreOpsFunctionFnOnceTuplePairVecValueValueLayout
  change Run condition (list_from build s span op rows.len (rows, layout)) _
  obtain ⟨used, payload, amount⟩ := lib.multiply rows.len element
  rw [alloc.vec.Vec.len_val, show rows.length = xs.length by simp [alloc.vec.Vec.length, values]] at amount
  cases h : Usize.checked_sub s.memory_remaining header with
  | none =>
    rw [ModeLayout.list_backing_refused lib.text lib.memoryOption build s span op rows.len
      (rows, layout) header sizes.backing h]
    exact runOk ⟨header, element, sizes, by rw [h]⟩
  | some afterHeader =>
    have headerDebit := Usize.checked_sub_bv_spec s.memory_remaining header
    rw [h] at headerDebit
    have remaining : afterHeader.val < Usize.max := by
      have pos := sizes.headerPositive
      have bound : s.memory_remaining.val ≤ Usize.max := by scalar_tac
      have value := headerDebit.2.1
      omega
    have decision := Usize.checked_sub_bv_spec afterHeader used
    cases debit : Usize.checked_sub afterHeader used with
    | none =>
      rw [ModeLayout.list_rows_refused lib.text lib.memoryOption build s span op rows.len
        (rows, layout) header element used afterHeader sizes.backing sizes.row payload h debit]
      apply runOk
      refine ⟨header, element, sizes, ?_⟩
      have no : ¬ min (xs.length * element.val) Usize.max ≤ afterHeader.val := by
        rw [debit] at decision
        exact not_le.mpr (amount ▸ decision)
      simp only [h, no, ↓reduceIte]
    | some left =>
      rw [debit] at decision
      have fits : xs.length < Usize.max := by
        have lower := Nat.le_mul_of_pos_right xs.length sizes.rowPositive
        omega
      have closed := close lib.create rows layout xs values valid fits
      simp only [list_from, sizes.backing, sizes.row, payload,
        ModeLayout.memory_admitted lib.memoryOption s span op header afterHeader h,
        ModeLayout.memory_admitted lib.memoryOption {s with memory_remaining := afterHeader}
          span op used left debit, Std.bind_ok, Std.uncurry_apply_pair, build,
        StackExtract.eval.state.Evaluation.list.closure.Insts.CoreOpsFunctionFnOnceTuplePairVecValueValueLayout,
        StackExtract.eval.state.Evaluation.list.closure.Insts.CoreOpsFunctionFnOnceTuplePairVecValueValueLayout.call_once,
        depth, closed, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
      apply runOk
      refine ⟨header, element, sizes, ?_⟩
      have yes : min (xs.length * element.val) Usize.max ≤ afterHeader.val := amount ▸ decision.1
      simp only [h, yes, ↓reduceIte]
      exact ⟨_, rfl, values, valid, trivial, by simpa only [← amount] using decision.2.1⟩

theorem result : Checks.result := by
  intro lib s span op state
  dsimp only
  intro reads copying
  obtain ⟨it, items, start, trace, values⟩ :=
    ModeReader.scanned lib.magnitude lib.read lib.generate s (Or.inr reads)
  obtain ⟨m, o, mapRun, maxRun, high⟩ := ModeReader.frequency lib.map lib.max it items trace
  let maxCount := core.option.Option.unwrap_or o 0#usize
  let test := fun p : Item => decide (p.2 = maxCount)
  have pred : ∀ x, predicate.call_mut maxCount x = .ok (test x, maxCount) := by rintro ⟨x, n⟩; rfl
  obtain ⟨f, filterRun, filteredTrace⟩ := lib.filterItems it items maxCount test pred trace
  have same : (items.filter test).map Prod.fst =
      select (maximum (runs s.val)) (runs s.val) := by
    rw [← values, ← high]
    simp [select, List.filter_map, List.map_map, test, maxCount, unpack, UScalar.eq_equiv,
      Function.comp_def]
    rfl
  have sub := selectedSublist s.val (maximum (runs s.val))
  have len : (items.filter test).length ≤ Usize.max := by
    have h := sub.length_le.trans s.property
    simpa [← same] using h
  have gathered := collect lib.mapItems f (items.filter test) filteredTrace
    (fun x hx => copying.elim (fun all => Or.inl (all x.1 (same ▸ List.mem_map_of_mem hx))) Or.inr)
    len
  rw [same] at gathered
  unfold ModeReader.counts ModeReader.iterator ModeReader.read ModeReader.snd at mapRun
  unfold ModeReader.largest ModeReader.mapped ModeReader.iterator ModeReader.read ModeReader.snd at maxRun
  simp only [mode, start, mapRun, maxRun, lift, Std.bind_ok]
  erw [filterRun, Std.bind_ok, lib.mapItems.1 f, Std.bind_ok]
  refine runBind gathered id ?_
  intro rows values
  exact listResult lib state span op _ rows values
    (fun x hx => reads.elim (fun all => Or.inl (all x (sub.subset hx))) Or.inr) _

open StackExtract.eval (BuiltinArguments eval_builtin_values)
open SumDispatch (Transpose cost)
open feelite.feelite_decnum (DecimalScale)

def Checks.delivered : Prop :=
  Library → SumReader.Filter → MedianReader.Extend → MedianReader.Sorts →
    ∀ (s : Slice Value) (xs : List Number) (span : Span) (op : Str),
      SumReader.Numbers s xs →
      (xs ≠ [] → WideReads) →
      ∃ out, Modes xs out ∧
        (((∀ n ∈ out, IsNarrow n) ∨ WideCopyValue) →
        (∀ state : Evaluation,
          Run (SelectedCloneReturns out)
            (StackExtract.eval.builtin_aggregate.evaluate state (.Numeric .Mode s) span op)
            (ResultOf out span op state)) ∧
        ∀ (a b : Evaluation) (args : BuiltinArguments) (units : Usize),
          SumArguments.Backing → Transpose →
          SumArguments.request span op args = .Ok (some s) → cost args.values = .ok units →
          PowerBudgetExtract.eval.account_data a span op units = .ok (.Ok (), b) →
          Run (SelectedCloneReturns out)
            (eval_builtin_values a span (.Regular (.Aggregate (.Numeric .Mode))) op args)
            (ResultOf out span op b))

theorem delivered : Checks.delivered := by
  intro lib filter extend sort s xs span op numbers reads
  obtain ⟨out, facts, execution⟩ :
      ∃ out, Modes xs out ∧
        (((∀ n ∈ out, IsNarrow n) ∨ WideCopyValue) →
          ∀ state, Run (SelectedCloneReturns out) (RankDispatch.mostFrequent state s span op)
            (ResultOf out span op state)) := by
    by_cases empty : s.val.length = 0
    · have nil : xs = [] := List.length_eq_zero_iff.mp (by rwa [numbers, List.length_map] at empty)
      subst xs
      refine ⟨[], ⟨by simp, 0, by simp [ModeRuns.bucket], by simp, by simp [ModeRuns.bucket]⟩, ?_⟩
      intro _ state
      simp only [RankDispatch.mostFrequent, empty, ↓reduceIte]
      exact listResult lib state span op [] (.new Value) rfl (by simp) _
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
    · intro copying state
      have relevant := result lib sortedSlice span op state (Or.inr wide) (by simpa [view] using copying)
      rw [view] at relevant
      simp only [RankDispatch.mostFrequent, empty, ↓reduceIte, collected, Std.bind_ok, lift,
        alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, sortCall]
      exact relevant
  refine ⟨out, facts, fun copies => ⟨?_, ?_⟩⟩
  · intro state
    rw [RankDispatch.modeSelection state s span op]
    exact execution copies state
  · intro a b args units access transpose bound count paid
    rw [RankDispatch.modes lib.text access transpose a span op args, bound]
    simp only [SumDispatch.account, count, paid, Std.bind_ok, Std.uncurry_apply_pair]
    exact execution copies b

end
end Feelite.ModeBoundary

namespace Feelite.HostWarningMemory

open Aeneas Aeneas.Std
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval.state.Evaluation (spend_memory)
open feelite.diagnostic (Diagnostic Span)
open feelite.eval.failure (EvaluationFailure)

noncomputable section

def charge (header operation code message cause : Usize) : Usize :=
  let bytes := core.num.Usize.saturating_add operation code
  let bytes := core.num.Usize.saturating_add bytes message
  let bytes := core.num.Usize.saturating_add bytes cause
  core.num.Usize.saturating_add header bytes

theorem charge_value (header operation code message cause : Usize) :
    (charge header operation code message cause).val =
      min Usize.max (header.val + operation.val + code.val + message.val + cause.val) := by
  simp only [charge, BinaryText.total]
  omega

def retain (state : Evaluation) (span : Span) (operationName : Str)
    (header operation code message cause : Usize) (warning : Diagnostic) :
    Result (core.result.Result Unit EvaluationFailure × Evaluation) :=
  Std.bind (spend_memory state span operationName (charge header operation code message cause))
    (Std.uncurry fun paid after =>
      match paid with
      | .Err failure => .ok (.Err failure, after)
      | .Ok () => do
        let warnings ← alloc.vec.Vec.push after.warnings warning
        .ok (.Ok (), { after with warnings }))

def Checks.retained : Prop :=
  PowerDiagnostics.Text → ModeLayout.MemoryOption →
  ∀ (state : Evaluation) (span : Span) (operationName : Str)
    (header operation code message cause : Usize) (warning : Diagnostic),
    let bytes := charge header operation code message cause
    let run := retain state span operationName header operation code message cause warning
    match Usize.checked_sub state.memory_remaining bytes with
    | none => run = .ok (.Err (.Failure (ModeLayout.memoryDiagnostic span operationName)), state)
    | some left =>
      run = (do
        let warnings ← alloc.vec.Vec.push state.warnings warning
        .ok (.Ok (), { state with memory_remaining := left, warnings })) ∧
      ∀ result, run = .ok result →
        result.1 = .Ok () ∧ result.2.memory_remaining = left ∧
        result.2.warnings.val = state.warnings.val ++ [warning]

theorem retained : Checks.retained := by
  intro text option state span operationName header operation code message cause warning
  dsimp only
  cases available : Usize.checked_sub state.memory_remaining (charge header operation code message cause) with
  | none =>
    simp only [retain, ModeLayout.memory_refused text option state span operationName _ available,
      Std.bind_ok, Std.uncurry_apply_pair]
  | some left =>
    have returned := ModeLayout.memory_admitted option state span operationName _ left available
    constructor
    · simp only [retain, returned, Std.bind_ok, Std.uncurry_apply_pair]
    · intro result ran
      simp only [retain, returned, Std.bind_ok, Std.uncurry_apply_pair] at ran
      obtain ⟨warnings, pushed, eq⟩ := NumberStorageProof.bind_returned ran
      unfold alloc.vec.Vec.push at pushed
      dsimp only at pushed
      split at pushed
      · simp only [Result.ok.injEq] at pushed
        subst warnings
        have pair := Result.ok_injective eq
        subst result
        simp [alloc.vec.Vec.from_val, List.concat_eq_append]
      · simp at pushed

end
end Feelite.HostWarningMemory

#print axioms Feelite.ModeReader.scanned
#print axioms Feelite.ModeLayout.append
#print axioms Feelite.ModeBoundary.result
#print axioms Feelite.ModeBoundary.delivered

#print axioms Feelite.HostWarningMemory.charge_value
#print axioms Feelite.HostWarningMemory.retained
