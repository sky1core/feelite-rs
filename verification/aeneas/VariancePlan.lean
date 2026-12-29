import VariancePreparation
import AggregateTerms

namespace Feelite.VariancePlan

open Aeneas Aeneas.Std Result ControlFlow
open DivisionSpec (FixedExactDecimal exactValue)
open MeanQuotientRunSpec (Divisor word)
open VarianceCalculate (Iteration each Decimals)
open VariancePreparation (width widths raw)
open RootCall.eval.builtin_aggregate.variance (Plan)
open RootCall.number (Number)
open RestatementView (IsNarrow WideReads)
open feelite_decnum

noncomputable section

abbrev Iter := core.slice.iter.Iter FixedExactDecimal

theorem aligned (b : I64) (xs : List FixedExactDecimal) (it : Iter)
    (rest : it.slice.val.drop it.i = xs) (w : U128) :
    Plan.prepare_loop it b w = widths b xs w := by
  induction xs generalizing it w with
  | nil =>
    have ended := List.drop_eq_nil_iff.mp rest
    have item : core.slice.iter.IteratorSliceIter.next it = .ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_right (by simpa only [Slice.len_val] using Nat.not_lt.mpr ended)]
    rw [Plan.prepare_loop, loop.eq_1]
    simp only [Plan.prepare_loop.body, item, Std.bind_ok, Std.uncurry_apply_pair, widths]
  | cons x xs ih =>
    have inBounds : it.i < it.slice.val.length := by
      by_contra! h
      rw [List.drop_eq_nil_iff.mpr h] at rest
      contradiction
    rw [List.drop_eq_getElem_cons inBounds, List.cons.injEq] at rest
    let next : Iter := {it with i := it.i + 1}
    have item : core.slice.iter.IteratorSliceIter.next it = .ok (some x, next) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (by simpa only [Slice.len_val] using inBounds)]
      rw [← rest.1]
      rfl
    have peak (n : U128) : core.cmp.impls.OrdU128.max w n = if w.val ≤ n.val then n else w := by
      simp only [core.cmp.impls.OrdU128.max]
      split <;> split <;> first | rfl | scalar_tac
    have tail := ih next rest.2
    simp only [Plan.prepare_loop, Plan.prepare_loop.body, Std.bind_ok, lift] at tail
    rw [Plan.prepare_loop, loop.eq_1, widths]
    simp only [Plan.prepare_loop.body, item, Std.bind_ok, Std.uncurry_apply_pair, lift, Std.bind_assoc, width, peak]
    iterate 5 refine congrArg _ (funext fun _ => ?_)
    exact tail _

open core.iter.traits.iterator (Iterator IteratorSliceIter)
open core.iter.traits.collect.IntoIterator (Blanket)
open RootCall.core.num.nonzero.NonZeroU64NonZeroU64Inner (saturating_add)
open RootCall.eval.builtin_aggregate.variance.Plan.prepare
open AggregateTerms (Input Reads)
open IteratorItems (Yields)
open SampleVarianceMomentSpec (nonzero)
open SumGroupsSpec (Converted)
open private least from VariancePreparation

abbrev Closure (A B : Type) := core.ops.function.FnMut Unit A B

abbrev mapped {A B : Type} (f : Closure A B) :=
  RootCall.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (IteratorSliceIter A) f

def Maps (A B : Type) : Prop :=
  ∀ (f : Closure A B) (s : Slice A) (xs : List B),
    List.Forall₂ (fun x y => f.call_mut () x = .ok (y, ())) s.val xs →
    ∃ m, RootCall.core.iter.traits.iterator.Iterator.map.default (IteratorSliceIter A) f ⟨s, 0⟩ () = .ok m ∧ Yields (Blanket (mapped f)) m xs

def Minimum : Prop :=
  ∀ {I : Type} (src : Iterator I I64) (it : I) (xs : List I64), Yields (Blanket src) it xs →
    (xs = [] → RootCall.core.iter.traits.iterator.Iterator.min.default src core.cmp.OrdI64 it = .ok none) ∧
    ∀ x ∈ xs, (∀ y ∈ xs, x.val ≤ y.val) → RootCall.core.iter.traits.iterator.Iterator.min.default src core.cmp.OrdI64 it = .ok (some x)

def Saturating : Prop :=
  ∀ (n : Divisor) (k : U64), saturating_add n k = (do
    let start ← core.num.nonzero.NonZero.get word n
    let den ← core.num.nonzero.NonZero.new word (UScalar.saturating_add start k)
    core.option.Option.unwrap den)

structure Library : Prop where
  exponents : Maps FixedExactDecimal I64
  minimum : Minimum
  saturating : Saturating
  iter : Iteration each

variable {V I : Type}

abbrev exponent (src : Input V I) : Closure FixedExactDecimal I64 :=
  closure.Insts.CoreOpsFunctionFnMutTupleShared0FixedExactDecimalI64 src

theorem projected_exponents (src : Input V I) (xs : List FixedExactDecimal) :
    List.Forall₂ (fun x y => (exponent src).call_mut () x = .ok (y, ())) xs
      (xs.map fun x => x.exponent) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

theorem minimum (lib : Library) (src : Input V I) (v : Decimals) :
    ∃ m,
      RootCall.core.iter.traits.iterator.Iterator.map.default (IteratorSliceIter FixedExactDecimal)
        (exponent src) ⟨v.deref, 0⟩ () = .ok m ∧
      RootCall.core.iter.traits.iterator.Iterator.min.default (mapped (exponent src)) core.cmp.OrdI64 m =
        VariancePreparation.minimum v.val := by
  obtain ⟨m, call, values⟩ := lib.exponents (exponent src) v.deref _ (projected_exponents src _)
  have data : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  rw [data] at values
  obtain ⟨empty, hit⟩ := lib.minimum (mapped (exponent src)) m _ values
  refine ⟨m, call, ?_⟩
  rcases least v.val with ⟨nil, result⟩ | ⟨x, mem, result, low⟩
  · rw [result]
    exact empty (by simp [nil])
  · rw [result]
    apply hit _ (List.mem_map_of_mem mem)
    intro k hk
    obtain ⟨y, member, rfl⟩ := List.mem_map.mp hk
    exact low y member

theorem gather {src : Input V I} {input : V} (s : Slice Number) (ys : List FixedExactDecimal)
    (read : Reads src input s.val) (conv : Converted (raw s) ys)
    (reads : (∀ n ∈ s.val, IsNarrow n) ∨ WideReads) :
    ∃ v, RootCall.eval.builtin_aggregate.nonzero_terms src s.len input = .ok v ∧
      VariancePreparation.collect s.val (alloc.vec.Vec.with_capacity FixedExactDecimal s.len) = .ok v := by
  obtain ⟨v, call, data⟩ := AggregateTerms.gather read s.len (Slice.len_val s) conv (Or.comm.mp reads)
  let start := alloc.vec.Vec.with_capacity FixedExactDecimal s.len
  have empty : start.val = [] := by simp [start, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨out, fill, original⟩ := VariancePreparation.collected (xs := s.val) start conv reads
    (by rw [empty, List.length_nil, Nat.zero_add]; exact s.property)
  rw [empty, List.nil_append] at original
  refine ⟨v, call, ?_⟩
  have equal : out = v := by
    cases out
    cases v
    congr 1
    apply Slice.ext
    exact original.trans data.symm
  rw [← equal]
  exact fill

theorem agrees (lib : Library) (leaves : MeanQuotientRunSpec.Premises)
    {src : Input V I} {input : V} (s : Slice Number) (ys : List FixedExactDecimal)
    (read : Reads src input s.val) (conv : Converted (raw s) ys)
    (reads : (∀ n ∈ s.val, IsNarrow n) ∨ WideReads) :
    Plan.prepare src s.len input = VariancePreparation.prepare s := by
  obtain ⟨one, made, _⟩ := DecimalSqrt.min_run leaves
  obtain ⟨v, call, collect⟩ := gather s ys read conv reads
  obtain ⟨m, mapCall, minCall⟩ := minimum lib src v
  obtain ⟨iter, into, rest⟩ := lib.iter v
  unfold each at into
  unfold mapped exponent at minCall
  unfold exponent at mapCall
  have sat := lib.saturating
  unfold Saturating at sat
  have unwrap (o : Option I64) : core.option.Option.unwrap_or o 0#i64 = o.getD 0#i64 := by
    cases o <;> rfl
  simp only [Plan.prepare, VariancePreparation.prepare, VariancePreparation.denominator, made,
    Std.bind_ok, lift, core.slice.Slice.iter, call, collect, sat, mapCall, minCall, unwrap, into,
    aligned _ _ _ rest, Std.bind_assoc]

theorem prepared (lib : Library) (a : SampleRatioLeaves.Arithmetic)
    {src : Input V I} {input : V} {xs : List Number} (read : Reads src input xs)
    (n : Usize) (len : n.val = xs.length) (two : 2 ≤ xs.length) (size : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ AggregateTerms.raw xs, DecimalStorage.Fits 76 (exactValue x))
    (reads : (∀ n ∈ xs, IsNarrow n) ∨ WideReads) :
    ∃ p d, Plan.prepare src n input = .ok p ∧ VarianceCaller.Prepared (AggregateTerms.raw xs) p d := by
  let s := Slice.from xs (by rw [← len]; scalar_tac)
  have vals : s.val = xs := Slice.from_val _ _
  have count : n = s.len := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, Slice.length, vals, len]
  have leaves := SampleRatioLeaves.premises a
  obtain ⟨ys, conv⟩ := SumGroups.convert SumGroups.padding (MeanGrouping.padding a.shared) (raw s)
  have readable : (∀ n ∈ s.val, IsNarrow n) ∨ WideReads := by rwa [vals]
  rw [count, agrees lib leaves.mean s ys (by rwa [vals]) conv readable]
  have data : raw s = AggregateTerms.raw xs := by rw [raw, vals]
  rw [← data] at valid ⊢
  exact VariancePreparation.prepared a (by rwa [vals]) (by rwa [vals]) valid readable

end
end Feelite.VariancePlan
