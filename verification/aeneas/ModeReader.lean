import PrefixCount
import ModeRuns
import AggregateCallDispatch
import MedianOrder
import NumberComparison
import RestatementView
import BoundaryCommon

namespace Feelite.ModeReader

open Aeneas Aeneas.Std Result
open BoundarySpec (Number)
open RestatementView (IsNarrow WideReads stored)
open ModeRuns (runs same maximum Run)
open StackExtract.eval.builtin_aggregate (mode numeric_runs)
open StackExtract.core.iter.sources.from_fn (FromFn)

noncomputable section

abbrev Item := Number × Usize
abbrev check :=
  numeric_runs.closure.matches_value.Insts.CoreOpsFunctionFnMutTupleShared6Shared3Shared4NumberBool
abbrev read :=
  numeric_runs.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairShared0NumberUsize
abbrev snd :=
  mode.closure.Insts.CoreOpsFunctionFnMutTuplePairShared3NumberUsizeUsize

abbrev steps :=
  StackExtract.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Number) check

def Count : Prop :=
  ∀ it n, PrefixCount.Ends steps it n → n ≤ Usize.max →
    ∃ k, StackExtract.core.iter.traits.iterator.Iterator.count.default steps it = .ok k ∧ k.val = n

theorem compareValues (cmp : NumberMagnitude.Contracts) (x y : Number)
    (reads : WideReads ∨ IsNarrow x ∧ IsNarrow y) :
    MedianOrder.comparator x y =
      .ok (compare (BoundarySpec.value (stored x)) (BoundarySpec.value (stored y)), ()) := by
  have value_eq (n : Number) :
      BoundarySpec.value (stored n) = AggregateRestatement.toRational (stored n) := by
    unfold BoundarySpec.value AggregateRestatement.toRational
    rw [BoundaryCommon.valueOf_eq]
    have coefficient :
        PublicClassificationSpec.coefficientValue (stored n).1.coefficient =
          RestatementView.coefficientValue (stored n).1 := rfl
    cases sign : (stored n).1.negative <;> simp [RestatementView.value, coefficient, sign]
  simpa only [value_eq] using MedianOrder.comparison cmp x y reads

private theorem equal (cmp : NumberMagnitude.Contracts) (x y : Number)
    (reads : WideReads ∨ IsNarrow x ∧ IsNarrow y) :
    check.call_mut x y = .ok (same x y, x) := by
  obtain ⟨i, call, _⟩ := NumberComparison.number_compare_correct cmp x y
    (fun wide => reads.elim id (fun narrow => (wide narrow).elim))
  have order := compareValues cmp x y reads
  simp only [MedianOrder.comparator,
    feelite.eval.builtin_aggregate.aggregate_sort.sort.closure.Insts.CoreOpsFunctionFnMutPairShared4Shared2NumberShared5Shared3NumberOrdering.call_mut,
    Std.uncurry_apply_pair, call, Std.bind_ok, lift, ok.injEq, Prod.mk.injEq, and_true] at order
  unfold core.cmp.impls.OrdI8.cmp at order
  have eq : i = 0#i8 ↔ BoundarySpec.value (stored y) = BoundarySpec.value (stored x) := by
    rw [IScalar.eq_equiv, ← compare_eq_iff_eq, order, compare_eq_iff_eq, eq_comm]
  simp only [check,
    numeric_runs.closure.matches_value.Insts.CoreOpsFunctionFnMutTupleShared6Shared3Shared4NumberBool,
    numeric_runs.closure.matches_value.Insts.CoreOpsFunctionFnMutTupleShared6Shared3Shared4NumberBool.call_mut,
    call, Std.bind_ok, same, eq]

private theorem prefixEnds (x : Number) (s : Slice Number)
    (compareItem : ∀ y ∈ s.val, check.call_mut x y = .ok (same x y, x)) :
    PrefixCount.Ends steps ⟨⟨s, 0⟩, false, x⟩ (s.val.takeWhile (same x)).length := by
  suffices ∀ (xs : List Number) (i : ℕ), s.val.drop i = xs →
      PrefixCount.Ends steps (PrefixCount.cursor x s i) (xs.takeWhile (same x)).length by
    exact this s.val 0 List.drop_zero
  have next (i : ℕ) :
      steps.next (PrefixCount.cursor x s i) =
        if h : i < s.val.length then
          if same x s.val[i] then .ok (some s.val[i], PrefixCount.cursor x s (i + 1))
          else .ok (none, ⟨⟨s, i + 1⟩, true, x⟩)
        else .ok (none, PrefixCount.cursor x s i) := by
    change (PrefixCount.steps check).next _ = _
    simp only [PrefixCount.steps, PrefixCount.cursor,
      core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
      Slice.len_val, Slice.length, Bool.false_eq_true, ite_false]
    split
    · rename_i h
      have compared : check.call_mut x s[i] = .ok (same x s.val[i], x) :=
        compareItem _ (List.getElem_mem h)
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      change (Std.bind (check.call_mut x s[i]) _) = _
      rw [compared, Std.bind_ok]
      rfl
    · simp only [Std.bind_ok, Std.uncurry_apply_pair]
  intro xs
  induction xs with
  | nil =>
    intro i view
    have stop : ¬ i < s.val.length := by
      have h := congrArg List.length view
      simp only [List.length_drop, List.length_nil] at h
      omega
    exact .zero (by rw [next, dite_eq_right stop])
  | cons y ys ih =>
    intro i view
    have available : i < s.val.length := by
      have h := congrArg List.length view
      simp only [List.length_drop, List.length_cons] at h
      omega
    have head : s.val[i] = y := by
      simpa [List.head?_drop, available] using congrArg List.head? view
    have tail : s.val.drop (i + 1) = ys := by rw [← List.drop_drop, view]; rfl
    by_cases accept : same x y = true
    · rw [List.takeWhile_cons_of_pos accept, List.length_cons]
      exact .more (by rw [next, dite_eq_left available, head, ite_eq_left accept]) (ih _ tail)
    · rw [List.takeWhile_cons_of_neg accept]
      exact .zero (by rw [next, dite_eq_left available, head, ite_eq_right accept])

private theorem prefixLength (cmp : NumberMagnitude.Contracts) (lib : Count)
    (x : Number) (s : Slice Number)
    (reads : ∀ y ∈ s.val, WideReads ∨ IsNarrow x ∧ IsNarrow y) :
    ∃ n, StackExtract.core.iter.traits.iterator.Iterator.count.default steps ⟨⟨s, 0⟩, false, x⟩ = .ok n ∧
      n.val = (s.val.takeWhile (same x)).length :=
  lib _ _ (prefixEnds x s (fun y hy => equal cmp x y (reads y hy)))
    ((List.takeWhile_prefix _).length_le.trans s.property)

def rest (xs : Slice Number) : Slice Number :=
  Slice.from xs.val.tail (by have := xs.property; simp; omega)

structure Library : Prop where
  count : Count
  split : ∀ xs : Slice Number, StackExtract.core.slice.Slice.split_first xs =
    .ok (xs.val.head?.map (·, rest xs))
  branch : ∀ o : Option (Number × Slice Number),
    StackExtract.core.option.Option.Insts.CoreOpsTry_traitTry.branch o =
      .ok (match o with
           | some p => core.ops.control_flow.ControlFlow.Continue p
           | none => core.ops.control_flow.ControlFlow.Break none)
  residual :
    StackExtract.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      Item none = .ok none

private theorem empty (lib : Library) (s : Slice Number) (h : s.val = []) :
    read.call_mut s () = .ok (none, s) := by
  simp only [read, numeric_runs.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairShared0NumberUsize,
    numeric_runs.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairShared0NumberUsize.call_mut,
    lib.split, h, List.head?_nil, Option.map_none, Std.bind_ok, lib.branch, lib.residual]

private theorem step (cmp : NumberMagnitude.Contracts) (lib : Library) (s : Slice Number)
    (x : Number) (xs : List Number) (h : s.val = x :: xs)
    (reads : ∀ y ∈ xs, WideReads ∨ IsNarrow x ∧ IsNarrow y) :
    ∃ n t, read.call_mut s () = .ok (some (x, n), t) ∧
      n.val = (xs.takeWhile (same x)).length + 1 ∧ t.val = xs.dropWhile (same x) := by
  have hr : (rest s).val = xs := by simp [rest, h]
  obtain ⟨k, run, hk⟩ := prefixLength cmp lib.count x (rest s) (by rwa [hr])
  rw [hr] at hk
  have fits : 1 + k.val ≤ s.val.length := by
    have := (List.takeWhile_prefix (l := xs) (same x)).length_le
    rw [h, List.length_cons]; omega
  obtain ⟨n, add, hn⟩ := DivisionProof.checked (Usize.add_spec (x := 1#usize) (y := k)
    (by simpa using fits.trans s.property))
  have nval : n.val = (xs.takeWhile (same x)).length + 1 := by simpa [hk, Nat.add_comm] using hn
  obtain ⟨t, drop, ht, _⟩ := DivisionProof.checked
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := n } s
      (by change n.val ≤ s.val.length; omega))
  refine ⟨n, t, ?_, nval, ?_⟩
  · simp only [read, numeric_runs.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairShared0NumberUsize,
      numeric_runs.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairShared0NumberUsize.call_mut,
      lib.split, h, List.head?_cons, Option.map_some, Std.bind_ok, lib.branch,
      core.slice.Slice.iter, core.iter.traits.iterator.Iterator.take_while.trait_default,
      core.iter.traits.iterator.Iterator.take_while.default, Std.uncurry_apply_pair]
    unfold steps check at run
    rw [run, Std.bind_ok, add, Std.bind_ok]
    change (Std.bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := n } s) _) = _
    rw [drop, Std.bind_ok]
  · rw [ht, h, nval, List.drop_succ_cons]
    exact (congrArg (List.drop (xs.takeWhile (same x)).length)
      (List.takeWhile_append_dropWhile (p := same x) (l := xs)).symm).trans List.drop_left

open core.iter.traits.collect.IntoIterator (Blanket)
open IteratorItems (Yields)

abbrev Iter := FromFn numeric_runs.closure
abbrev iterator :=
  StackExtract.core.iter.sources.from_fn.FromFn.Insts.CoreIterTraitsIteratorIterator read

def unpack (item : Item) : Run := (item.1, item.2.val)

def FromClosure : Prop :=
  ∀ f : core.ops.function.FnMut (Slice Number) Unit (Option Item),
    ∃ rel : Slice Number → FromFn (Slice Number) → Prop,
      (∀ s, ∃ it, StackExtract.core.iter.sources.from_fn.make f s = .ok it ∧ rel s it) ∧
      ∀ s it o t, rel s it → f.call_mut s () = .ok (o, t) →
        ∃ next, StackExtract.core.iter.sources.from_fn.FromFn.Insts.CoreIterTraitsIteratorIterator.next
          f it = .ok (o, next) ∧ rel t next

def Checks.scanned : Prop :=
  NumberMagnitude.Contracts → Library → FromClosure → ∀ s : Slice Number,
    (s.val.length ≤ 1 ∨ (∀ n ∈ s.val, Feelite.RestatementView.IsNarrow n) ∨ Feelite.RestatementView.WideReads) →
    ∃ it items, numeric_runs s = .ok it ∧ Yields (Blanket iterator) it items ∧
      items.map unpack = runs s.val

theorem scanned : Checks.scanned := by
  intro cmp lib fromFn s reads
  obtain ⟨rel, init, next⟩ := fromFn read
  obtain ⟨it, start, first⟩ := init s
  refine ⟨it, ?_⟩
  suffices ∀ (xs : List Number) (cur : Slice Number) (src : Iter),
      cur.val = xs → rel cur src →
      (xs.length ≤ 1 ∨ (∀ n ∈ xs, IsNarrow n) ∨ WideReads) →
      ∃ items, Yields (Blanket iterator) src items ∧ items.map unpack = runs xs by
    obtain ⟨items, h⟩ := this s.val s it rfl first reads
    exact ⟨items, start, h⟩
  intro xs
  induction xs using runs.induct with
  | case1 =>
    intro cur src hc valid reads
    obtain ⟨after, stop, _⟩ := next _ _ _ _ valid (empty lib cur hc)
    exact ⟨[], ⟨after, stop⟩, by rw [runs, List.map_nil]⟩
  | case2 x xs ih =>
    intro cur src hc valid reads
    have comparisons : ∀ y ∈ xs, WideReads ∨ IsNarrow x ∧ IsNarrow y := by
      intro y hy
      rcases reads with short | narrow | wide
      · have nonempty := List.length_pos_of_mem hy
        simp only [List.length_cons] at short
        omega
      · exact Or.inr ⟨narrow x (by simp), narrow y (List.mem_cons_of_mem _ hy)⟩
      · exact Or.inl wide
    have remaining : (xs.dropWhile (same x)).length ≤ 1 ∨
        (∀ n ∈ xs.dropWhile (same x), IsNarrow n) ∨ WideReads := by
      have sub := List.dropWhile_sublist (l := xs) (same x)
      rcases reads with short | narrow | wide
      · exact Or.inl (sub.length_le.trans (by simpa using Nat.le_of_succ_le short))
      · exact Or.inr (Or.inl (fun n hn => narrow n (List.mem_cons_of_mem _ (sub.subset hn))))
      · exact Or.inr (Or.inr wide)
    obtain ⟨n, t, call, hn, ht⟩ := step cmp lib cur x xs hc comparisons
    obtain ⟨after, more, linked⟩ := next _ _ _ _ valid call
    obtain ⟨items, tail, eq⟩ := ih t after ht linked remaining
    exact ⟨(x, n) :: items, ⟨after, more, tail⟩, by rw [runs, List.map_cons, eq]; simp [unpack, hn]⟩

abbrev mapped :=
  StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iterator snd

abbrev counts (it : Iter) :=
  StackExtract.core.iter.traits.iterator.Iterator.map.default iterator snd it ()

abbrev largest :=
  StackExtract.core.iter.traits.iterator.Iterator.max.default mapped core.cmp.OrdUsize

def MapCounts : Prop :=
  ∀ (ops : core.iter.traits.iterator.Iterator Iter Item)
    (f : core.ops.function.FnMut Unit Item Usize) (g : Item → Usize) (it : Iter) (xs : List Item),
    (∀ x, f.call_mut () x = .ok (g x, ())) → Yields (Blanket ops) it xs →
    ∃ m, StackExtract.core.iter.traits.iterator.Iterator.map.default ops f it () = .ok m ∧
      Yields (Blanket (StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator ops f))
        m (xs.map g)

def Max : Prop :=
  ∀ (m : core.iter.adapters.map.Map Iter Unit) (xs : List Usize), Yields (Blanket mapped) m xs →
    ∃ o, largest m = .ok o ∧ o.map (·.val) = (xs.map (·.val)).max?

theorem frequency (mapping : MapCounts) (maxima : Max) (it : Iter) (xs : List Item)
    (trace : Yields (Blanket iterator) it xs) :
    ∃ m o, counts it = .ok m ∧ largest m = .ok o ∧
      (core.option.Option.unwrap_or o 0#usize).val = maximum (xs.map unpack) := by
  have proj : ∀ x, snd.call_mut () x = .ok (x.2, ()) := by rintro ⟨x, n⟩; rfl
  obtain ⟨m, start, output⟩ := mapping iterator snd Prod.snd it xs proj trace
  obtain ⟨o, call, value⟩ := maxima m _ output
  refine ⟨m, o, start, call, ?_⟩
  simp only [maximum, unpack, List.map_map, Function.comp_def] at value ⊢
  rw [← value]
  cases o <;> rfl

end
end Feelite.ModeReader
