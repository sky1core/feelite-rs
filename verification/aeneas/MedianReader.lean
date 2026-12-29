import MedianSelection
import AggregateCallDispatch
import SumReader
import MedianSortCalls
import AggregateTerms
import MedianOrder
import SumDispatch

namespace Feelite.MedianReader

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open feelite.number (Number)
open OperandCall.value (Value)
open StackExtract.eval.builtin_aggregate (number_references)
open StackExtract.eval.builtin_aggregate (median_pair)
open DecimalStorage (Fits)

noncomputable section

def Extend : Prop :=
  ∀ (src : SumReader.Filtered) (ns : List Number) (len : Usize),
    AggregateTerms.Reads (SumLink.source (SumReader.reader SumDispatch.adapter)) src ns →
    ∃ out,
      StackExtract.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
        (SumReader.reader SumDispatch.adapter) (alloc.vec.Vec.with_capacity Number len) src = .ok out ∧
      out.val = ns

def Sorts : Prop :=
  ∀ {F : Type} (inst : core.ops.function.FnMut F (Number × Number) Ordering) (f : F)
    (key : Number → ℚ) (xs : Slice Number),
    (∀ a b, inst.call_mut f (a, b) = .ok (compare (key a) (key b), f)) →
    ∃ ys, feelite.alloc.slice.Slice.sort_by inst xs f = .ok ys ∧
      ys.val.Perm xs.val ∧ (ys.val.map key).Pairwise (· ≤ ·) ∧
      ∀ q, ys.val.filter (fun x => decide (key x = q)) =
        xs.val.filter (fun x => decide (key x = q))

def Checks.collect : Prop :=
  SumReader.Filter → Extend → ∀ (xs : Slice Value) (ns : List Number),
    SumReader.Numbers xs ns →
    ∃ out, number_references xs = .ok out ∧ out.val = ns

theorem collect : Checks.collect := by
  intro filter extend xs ns numeric
  obtain ⟨src, iter, made, into, yields⟩ := SumReader.read filter xs ns numeric
  obtain ⟨out, call, values⟩ := extend src ns xs.len ⟨iter, into, yields⟩
  refine ⟨out, ?_, values⟩
  unfold SumReader.start at made
  simpa only [number_references, core.slice.Slice.iter, Std.bind_ok, made] using call

private theorem eq_of_sorted_fibers {α : Type} (key : α → ℚ) {xs ys : List α}
    (keys : xs.map key = ys.map key) (ordered : (xs.map key).Pairwise (· ≤ ·))
    (fibers : ∀ q, xs.filter (fun x => decide (key x = q)) =
      ys.filter (fun x => decide (key x = q))) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using keys
  | cons a xs ih =>
    cases ys with
    | nil => simp at keys
    | cons b ys =>
      obtain ⟨head, tail⟩ := List.cons.inj keys
      have heads := fibers (key a)
      simp only [List.filter_cons, decide_true, ite_true, head, eq_self] at heads
      obtain ⟨rfl, _⟩ := List.cons.inj heads
      refine congrArg (List.cons a) (ih tail (List.pairwise_cons.mp ordered).2 ?_)
      intro q
      have same := fibers q
      by_cases eq : key a = q
      · simp only [List.filter_cons, eq, decide_true, ite_true, List.cons.injEq, true_and] at same
        exact same
      · simpa [eq] using same

private theorem stable_positions (ns ys : List Number) (perm : ys.Perm ns)
    (sorted : (ys.map (toRational ∘ stored)).Pairwise (· ≤ ·))
    (ties : ∀ q, ys.filter (fun x => decide (toRational (stored x) = q)) =
      ns.filter (fun x => decide (toRational (stored x) = q))) :
    Stable ns (ns.map stored) ys := by
  let key : Number → ℚ := toRational ∘ stored
  let before : Number × Nat → Number × Nat → Prop :=
    fun a b => key a.1 < key b.1 ∨ key a.1 = key b.1 ∧ a.2 ≤ b.2
  let order := fun a b => decide (before a b)
  let entries := ns.zipIdx.mergeSort order
  have entriesPerm : entries.Perm ns.zipIdx := List.mergeSort_perm ..
  have trans (a b c : Number × Nat) (ab : before a b) (bc : before b c) : before a c := by
    rcases ab with ab | ⟨ab, i⟩ <;> rcases bc with bc | ⟨bc, j⟩
    · exact .inl (ab.trans bc)
    · exact .inl (bc ▸ ab)
    · exact .inl (ab ▸ bc)
    · exact .inr ⟨ab.trans bc, i.trans j⟩
  have total (a b : Number × Nat) : before a b ∨ before b a := by
    rcases lt_trichotomy (key a.1) (key b.1) with h | h | h
    · exact .inl (.inl h)
    · exact (le_total a.2 b.2).imp (fun i => .inr ⟨h, i⟩) (fun i => .inr ⟨h.symm, i⟩)
    · exact .inr (.inl h)
  have ordered : entries.Pairwise before := by
    simpa only [order, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := order)
        (fun a b c ab bc => decide_eq_true (trans a b c (of_decide_eq_true ab) (of_decide_eq_true bc)))
        (fun a b => by simpa only [Bool.or_eq_true, order, decide_eq_true_eq] using total a b)
        ns.zipIdx)
  have indices : (entries.map Prod.snd).Perm (List.range ns.length) := by
    simpa [List.zipIdx_map_snd, List.range_eq_range'] using entriesPerm.map Prod.snd
  have unique : (entries.map Prod.snd).Nodup := indices.nodup_iff.mpr List.nodup_range
  have lookup {p : Number × Nat} (mem : p ∈ entries) : ns[p.2]? = some p.1 :=
    List.mem_zipIdx_iff_getElem?.mp (entriesPerm.mem_iff.mp mem)
  have sortedKeys : ((entries.map Prod.fst).map key).Pairwise (· ≤ ·) := by
    simpa only [List.map_map, List.pairwise_map, Function.comp_apply] using
      ordered.imp (fun h => h.elim le_of_lt (fun e => le_of_eq e.1))
  have sameKeys : ys.map key = (entries.map Prod.fst).map key := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) sorted sortedKeys
    exact (perm.map key).trans (by simpa using (entriesPerm.map Prod.fst).symm.map key)
  have stableFiber (q : ℚ) :
      entries.filter (fun p => decide (key p.1 = q)) =
        ns.zipIdx.filter (fun p => decide (key p.1 = q)) := by
    let fiber : Number × Nat → Bool := fun p => decide (key p.1 = q)
    have same := entriesPerm.filter fiber
    have sourceOrder : (ns.zipIdx.filter fiber).Pairwise (fun a b => a.2 ≤ b.2) := by
      apply List.Pairwise.filter
      rw [← List.pairwise_map (f := Prod.snd), List.zipIdx_map_snd]
      exact (List.pairwise_lt_range').imp Nat.le_of_lt
    have targetOrder : (entries.filter fiber).Pairwise (fun a b => a.2 ≤ b.2) := by
      refine List.Pairwise.imp_of_mem ?_ (ordered.filter fiber)
      intro a b ha hb h
      have aKey : key a.1 = q := of_decide_eq_true (List.mem_filter.mp ha).2
      have bKey : key b.1 = q := of_decide_eq_true (List.mem_filter.mp hb).2
      rcases h with less | ⟨_, atMost⟩
      · exact False.elim (by rw [aKey, bKey] at less; exact (lt_irrefl _ less))
      · exact atMost
    apply List.Perm.eq_of_pairwise _ targetOrder sourceOrder same
    intro a b ha hb ab ba
    have index := Nat.le_antisymm ab ba
    have valA := lookup (List.mem_filter.mp ha).1
    have valB := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hb).1
    rw [index, valB] at valA
    exact Prod.ext (Option.some.inj valA).symm index
  have projected : (entries.map Prod.fst) = ys := by
    symm
    apply eq_of_sorted_fibers key sameKeys sorted
    intro q
    change ys.filter (fun x => decide (toRational (stored x) = q)) = _
    rw [ties q]
    let fiber := fun n : Number => decide (key n = q)
    change ns.filter fiber = (entries.map Prod.fst).filter fiber
    calc
      _ = (ns.zipIdx.map Prod.fst).filter fiber := by rw [List.zipIdx_map_fst]
      _ = List.map Prod.fst (ns.zipIdx.filter (fiber ∘ Prod.fst)) := List.filter_map
      _ = List.map Prod.fst (entries.filter (fiber ∘ Prod.fst)) :=
        congrArg (List.map Prod.fst) (stableFiber q).symm
      _ = _ := List.filter_map.symm
  refine ⟨entries.map Prod.snd, ⟨by simpa using indices, ?_⟩, ?_⟩
  · change (entries.map Prod.snd).Pairwise (· ≠ ·) at unique
    rw [List.pairwise_map] at unique ⊢
    refine List.Pairwise.imp_of_mem ?_ (ordered.and unique)
    intro a b ha hb h
    exact ⟨stored a.1, stored b.1, by simp [List.getElem?_map, lookup ha],
      by simp [List.getElem?_map, lookup hb],
      h.1.imp_right (fun ⟨eq, le⟩ => ⟨eq, lt_of_le_of_ne le h.2⟩)⟩
  · rw [← projected]
    have traverse (es : List (Number × Nat)) (found : ∀ p ∈ es, ns[p.2]? = some p.1) :
        (es.map Prod.snd).mapM (fun i => ns[i]?) = some (es.map Prod.fst) := by
      induction es with
      | nil => rfl
      | cons p ps ih =>
        simp [List.mapM_cons, found p List.mem_cons_self, ih (fun a ha => found a (List.mem_cons_of_mem _ ha))]
    exact traverse entries (fun _ => lookup)

def Checks.stable : Prop :=
  Sorts → NumberMagnitude.Contracts → WideReads → ∀ xs : Slice Number,
    ∃ ys,
      StackExtract.eval.builtin_aggregate.aggregate_sort.sort xs = .ok ys ∧
      Stable xs.val (xs.val.map stored) ys.val

theorem stable : Checks.stable := by
  intro sorts contracts wide xs
  let cmp :=
    feelite.eval.builtin_aggregate.aggregate_sort.sort.closure.Insts.CoreOpsFunctionFnMutPairShared4Shared2NumberShared5Shared3NumberOrdering
  obtain ⟨ys, call, perm, sorted, ties⟩ := sorts cmp () (toRational ∘ stored) xs (by
    intro a b
    exact MedianOrder.comparison contracts a b (.inl wide))
  exact ⟨ys, call, stable_positions xs.val ys.val perm sorted ties⟩

def Checks.ordered : Prop :=
  SumReader.Filter → Extend → Sorts → NumberMagnitude.Contracts → WideReads →
  ∀ (xs : Slice Value) (ns : List Number), SumReader.Numbers xs ns →
    ∃ out ys, number_references xs = .ok out ∧ out.val = ns ∧
      StackExtract.eval.builtin_aggregate.aggregate_sort.sort out.slice = .ok ys ∧
      Stable ns (ns.map stored) ys.val

theorem ordered : Checks.ordered := by
  intro filter extend sorts contracts wide xs ns numeric
  obtain ⟨refs, call, values⟩ := collect filter extend xs ns numeric
  obtain ⟨ys, sorted, evidence⟩ := stable sorts contracts wide refs.slice
  refine ⟨refs, ys, call, values, sorted, ?_⟩
  have sliceValues : refs.slice.val = ns := values
  rwa [sliceValues] at evidence

def Checks.ranked : Prop :=
  MedianPair.SelectionContracts →
  ∀ (xs : Slice Value) (ns : List Number), SumReader.Numbers xs ns → 0 < ns.length →
    (ns.length % 2 = 0 → MedianPair.LeftMax) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ ys hi opt upper lowerValue,
      Stable ns (ns.map stored) ys ∧ median_pair xs = .ok (hi, opt) ∧
      Balanced ys hi opt ∧ ReadPair hi opt upper lowerValue ∧
      Middle ((ns.map stored).map toRational) upper lowerValue ∧
      toRational upper ∈ (ns.map stored).map toRational ∧
      (∀ v ∈ lowerValue, toRational v ∈ (ns.map stored).map toRational) ∧
      (opt = none ↔ ns.length % 2 = 1)

theorem ranked : Checks.ranked := by
  intro contracts xs ns numeric positive left reads
  have layout : NumericSlice xs ns := numeric
  obtain ⟨vs, ys, hi, opt, rfl, ordered, run, balanced⟩ :=
    MedianPair.select contracts xs ns layout positive left reads
  obtain ⟨vs, hi', opt', upper, lowerValue, rfl, chosen, _, pair, middle, highMem, lowMem, odd⟩ :=
    MedianPair.central contracts xs ns layout positive left reads
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans chosen))
  have linked : median_pair xs = RootCall.eval.builtin_aggregate.median_pair xs := rfl
  exact ⟨ys, hi, opt, upper, lowerValue, ordered, linked.trans chosen,
    balanced, pair, middle, highMem, lowMem, odd⟩

def Checks.selection : Prop :=
  MedianPair.SelectionContracts → MedianPair.LeftMax →
  ∀ (xs : Slice Value) (ns : List Number), SumReader.Numbers xs ns →
    0 < ns.length → ns.length % 2 = 0 → (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ hi lo upper lowerValue,
      median_pair xs = .ok (hi, some lo) ∧ ReadPair hi (some lo) upper (some lowerValue) ∧
      Middle ((ns.map stored).map toRational) upper (some lowerValue) ∧
      toRational upper ∈ (ns.map stored).map toRational ∧
      toRational lowerValue ∈ (ns.map stored).map toRational

theorem selection : Checks.selection := by
  intro contracts left xs ns numbers positive even reads
  obtain ⟨_, hi, opt, upper, lowerValue, _, run, _, pair, middle, highMem, lowMem, odd⟩ :=
    ranked contracts xs ns numbers positive (fun _ => left) reads
  cases opt with
  | none => exact False.elim (by have := odd.mp rfl; omega)
  | some lo =>
    cases lowerValue with
    | none => exact False.elim pair.2
    | some lower =>
      exact ⟨hi, lo, upper, lower, run, pair, middle, highMem, lowMem lower rfl⟩

noncomputable abbrev array :=
  BinaryExtract.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Number 2#usize

def ArrayRead : Prop :=
  ∀ a : Array Number 2#usize, AggregateTerms.Reads (SumLink.source array) a a.val

def ArrayCopies : Prop :=
  IteratorItems.CloneYields
    (StackExtract.core.array.iter.IntoIter.Insts.CoreCloneClone 2#usize
      (StackExtract.Shared0T.Insts.CoreCloneClone Number)) array

def PreparedPair : Prop :=
  ∀ (lo hi : Number) (l h : StoredValue), stored lo = l → stored hi = h →
    (WideReads ∨ IsNarrow lo ∧ IsNarrow hi) →
    ∃ ys out, SumLink.prepare array 2#usize (Array.make 2#usize [lo, hi]) = .ok out ∧
      SumGroupsSpec.Converted [SumLink.decimal l.1, SumLink.decimal h.1] ys ∧
      SumGroupsSpec.Arranged ys out.val

def Checks.prepared : Prop :=
  ArrayRead → SumGroupsSpec.Padding → AggregateTerms.Sorts AggregateTerms.sortBy → PreparedPair

theorem prepared : Checks.prepared := by
  intro read padding sort lo hi l h low high reads
  let input := Array.make 2#usize [lo, hi]
  have reading : AggregateTerms.Reads (SumLink.source array) input [lo, hi] := read input
  have domain : WideReads ∨ ∀ n ∈ [lo, hi], IsNarrow n := reads.imp_right (by
    intro bounds n mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact bounds.1
    · exact bounds.2)
  obtain ⟨ys, out, call, converted, arranged⟩ :=
    AggregateTerms.prepare_with_padding padding sort reading 2#usize rfl domain
  exact ⟨ys, out, call, by simpa [AggregateTerms.raw, SumLink.decimal, low, high] using converted, arranged⟩

def Checks.preparedFromWords : Prop :=
  ArrayRead → SliceSearch.LastIndex DivisionWordSearch.find →
  @DecimalNormalization.TrailingZerosContract NormalizeExtractedBridge.exactPrimitives →
  (∀ a b, ∃ c, feelite_decnum.core.num.I64.abs_diff a b = .ok c ∧ c.val = (a.val - b.val).natAbs) →
  (∀ n, ∃ v, feelite_decnum.I64.Insts.CoreConvertFromU32.from n = .ok v ∧ v.val = (n.val : Int)) →
  AggregateTerms.Sorts AggregateTerms.sortBy → PreparedPair

theorem preparedFromWords : Checks.preparedFromWords := by
  intro read search zeros distance widen sort
  exact prepared read (SumReader.padding search zeros distance widen) sort

end
end Feelite.MedianReader
