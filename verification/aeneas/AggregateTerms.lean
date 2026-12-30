import DivisionWordSearch
import RootCallers
import DecimalMean
import SumGroupsPadding
import AggregateRestatement
import IteratorItems

namespace Feelite.AggregateTerms

open IteratorItems (Yields)
open RestatementView

open Aeneas Aeneas.Std Result ControlFlow
open RootCall.eval.builtin_aggregate
open SumGroupsSpec
open DivisionSpec (exactValue)
open SumBandFoldSpec (total)
open DecimalStorage (Fits)

abbrev Number := RootCall.number.Number

def toCore (n : Number) : feelite.number.Number := n
abbrev Input (V I : Type) := core.iter.traits.collect.IntoIterator V Number I
abbrev Key := core.ops.function.FnMut Unit Decimal I64
abbrev SortByKey := Key → Slice Decimal → Unit → Result (Slice Decimal)
noncomputable abbrev sortBy : SortByKey :=
  fun f => RootCall.alloc.slice.Slice.sort_by_key f core.cmp.OrdI64

variable {V I : Type}

def Reads (input : Input V I) (src : V) (xs : List Number) : Prop :=
  ∃ iter, input.into_iter src = .ok iter ∧ Yields input iter xs

def Before (f : Key) (x y : Decimal) : Prop :=
  ∃ a b, f.call_mut () x = .ok (a, ()) ∧ f.call_mut () y = .ok (b, ()) ∧ a.val ≤ b.val

def Sorts (sort : SortByKey) : Prop :=
  ∀ f : Key, (∀ x, ∃ a, f.call_mut () x = .ok (a, ())) →
    ∀ xs : Slice Decimal, ∃ ys, sort f xs () = .ok ys ∧ ys.val.Perm xs.val ∧ ys.val.Pairwise (Before f)

theorem reads_possible : ∃ input : Input (List Number) (List Number), ∀ xs, Reads input xs xs := by
  let input : Input (List Number) (List Number) :=
    { into_iter := ok, iteratorInst := { next := fun
      | [] => .ok (none, [])
      | x :: xs => .ok (some x, xs) } }
  refine ⟨input, fun xs => ⟨xs, rfl, ?_⟩⟩
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih => exact ⟨xs, rfl, ih⟩

theorem sort_possible : ∃ sort, Sorts sort := by
  classical
  let le (f : Key) (x y : Decimal) := decide (Before f x y)
  let sorted (f : Key) (xs : Slice Decimal) :=
    Slice.from (xs.val.mergeSort (le f)) (by rw [List.length_mergeSort]; exact xs.property)
  refine ⟨fun f xs _ => .ok (sorted f xs), ?_⟩
  intro f key xs
  have trans (x y z : Decimal) : le f x y → le f y z → le f x z := by
    intro xy yz
    obtain ⟨a, b, hx, hy, hab⟩ := of_decide_eq_true xy
    obtain ⟨b', c, hy', hz, hbc⟩ := of_decide_eq_true yz
    have eq := hy.symm.trans hy'
    simp only [ok.injEq, Prod.mk.injEq, and_true] at eq
    exact decide_eq_true ⟨a, c, hx, hz, hab.trans (eq.symm ▸ hbc)⟩
  have either (x y : Decimal) : le f x y || le f y x := by
    obtain ⟨a, hx⟩ := key x
    obtain ⟨b, hy⟩ := key y
    rcases Int.le_total a.val b.val with h | h
    · have yes : le f x y := decide_eq_true ⟨a, b, hx, hy, h⟩
      simp [yes]
    · have yes : le f y x := decide_eq_true ⟨b, a, hy, hx, h⟩
      simp [yes]
  refine ⟨sorted f xs, rfl, ?_, ?_⟩
  · simpa only [sorted, Slice.from_val] using List.mergeSort_perm xs.val (le f)
  · simpa only [sorted, Slice.from_val] using
      (List.pairwise_mergeSort trans either xs.val).imp (fun h => of_decide_eq_true h)

theorem sort_exponents (order : Sorts sortBy) (s : Slice Decimal) :
    ∃ out, aggregate_sort.sort_exponents s = .ok out ∧ out.val.Perm s.val ∧ Ordered out.val := by
  let f : Key :=
    aggregate_sort.sort_exponents.closure.Insts.CoreOpsFunctionFnMutTupleShared1FixedExactDecimalI64
  obtain ⟨out, call, perm, sorted⟩ := order f (fun x => ⟨x.exponent, rfl⟩) s
  refine ⟨out, call, perm, sorted.imp ?_⟩
  intro x y h
  obtain ⟨a, b, left, right, le⟩ := h
  change Result.ok (x.exponent, ()) = .ok (a, ()) at left
  change Result.ok (y.exponent, ()) = .ok (b, ()) at right
  simp only [ok.injEq, Prod.mk.injEq, and_true] at left right
  rwa [left, right]

abbrev raw (xs : List Number) : SumGroupsSpec.Group :=
  xs.map fun n => (stored n).1

private theorem exact_operand (n : Number) (reads : WideReads ∨ IsNarrow n) :
    feelite.number.Number.exact_operand n = .ok (stored n).1 := by
  cases n with
  | Narrow x =>
    rcases x with ⟨flags, exponent, coefficient⟩
    have two : coefficient.val.length = 2 := coefficient.property
    obtain ⟨lo, hi, pair⟩ := List.length_eq_two.mp two
    have coeff : coefficient = Array.make 2#usize [lo, hi] :=
      by
      apply Aeneas.Std.Array.ext
      exact pair
    subst coefficient
    have low : Array.index_usize (Array.make 2#usize [lo, hi]) 0#usize = .ok lo := rfl
    have high : Array.index_usize (Array.make 2#usize [lo, hi]) 1#usize = .ok hi := rfl
    have wide : core.convert.num.FromI64I32.from exponent = (⟨BitVec.ofInt 64 exponent.val⟩ : I64) := by
      apply (IScalar.eq_equiv ..).2
      rw [core.convert.num.FromI64I32.from_val_eq]
      change exponent.val = (BitVec.ofInt 64 exponent.val).toInt
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by scalar_tac) (by scalar_tac)]
    cases flags <;>
      simp only [feelite.number.Number.exact_operand, feelite.number.NarrowNumber.exact_operand,
        low, high, Std.bind_ok, Std.lift, wide, stored, narrowFields, pair,
        feelite.number.NarrowFlags.negative, narrowNegative] <;>
      rfl
  | Wide p =>
    unfold feelite.number.Number.exact_operand
    change Std.bind (deref p) (fun w => .ok w.numeric) = _
    rw [reads.resolve_right (by simp [IsNarrow]) p, Std.bind_ok]
    rfl


abbrev Terms := alloc.vec.Vec Decimal

private theorem collect (input : Input V I) {iter : I} {xs : List Number}
    {ys : SumGroupsSpec.Group} (start : Terms) (next : Yields input iter xs)
    (conv : Converted (raw xs) ys) (reads : WideReads ∨ ∀ n ∈ xs, IsNarrow n)
    (room : start.val.length + xs.length ≤ Usize.max) :
    ∃ out, nonzero_terms_loop input iter start = .ok out ∧ out.val = start.val ++ terms ys := by
  induction xs generalizing iter start ys with
  | nil =>
    cases conv
    obtain ⟨i, stop⟩ := next
    refine ⟨start, ?_, by simp [terms]⟩
    rw [nonzero_terms_loop, loop.eq_1]
    simp only [nonzero_terms_loop.body, stop, Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    obtain ⟨i, step, rest⟩ := next
    cases conv with
    | @cons _ y _ ys item tail =>
      have read : RootCall.number.Number.logical_operand x = .ok y := by
        unfold RootCall.number.Number.logical_operand
        rw [exact_operand x (reads.imp_right fun h => h x List.mem_cons_self), Std.bind_ok]
        exact item.call
      have tailReads : WideReads ∨ ∀ n ∈ xs, IsNarrow n :=
        reads.imp_right fun h n hn => h n (List.mem_cons_of_mem x hn)
      have test := item.zeroTest
      rw [List.length_cons] at room
      by_cases zero : magnitude y = 0
      · obtain ⟨out, call, eq⟩ := ih start rest tail tailReads (by omega)
        refine ⟨out, ?_, by simpa [terms, zero] using eq⟩
        rw [nonzero_terms_loop, loop.eq_1]
        simp only [nonzero_terms_loop.body, step, Std.bind_ok, Std.uncurry_apply_pair, read, test, zero,
          decide_true, ite_true]
        exact call
      · obtain ⟨v, pushed, data⟩ := DivisionProof.checked (alloc.vec.Vec.push_spec start y (by omega))
        obtain ⟨out, call, eq⟩ := ih v rest tail tailReads (by rw [data, List.length_append]; simp; omega)
        refine ⟨out, ?_, by simpa [terms, zero, data] using eq⟩
        rw [nonzero_terms_loop, loop.eq_1]
        simp only [nonzero_terms_loop.body, step, Std.bind_ok, Std.uncurry_apply_pair, read, test,
          decide_eq_false zero, Bool.false_eq_true, ite_false, pushed]
        exact call

theorem gather {input : Input V I} {src : V} {xs : List Number} {ys : SumGroupsSpec.Group}
    (read : Reads input src xs) (count : Usize) (size : count.val = xs.length)
    (conv : Converted (raw xs) ys) (reads : WideReads ∨ ∀ n ∈ xs, IsNarrow n) :
    ∃ out, nonzero_terms input count src = .ok out ∧ out.val = terms ys := by
  obtain ⟨iter, first, next⟩ := read
  let start := alloc.vec.Vec.with_capacity Decimal count
  have empty : start.val = [] := by simp [start, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨v, call, data⟩ := collect input start next conv reads
    (by rw [empty, List.length_nil, Nat.zero_add, ← size]; scalar_tac)
  rw [empty, List.nil_append] at data
  unfold start at call
  exact ⟨v, by simp only [nonzero_terms, first, Std.bind_ok, call], data⟩

theorem prepare_with_padding (padding : Padding) (order : Sorts sortBy)
    {input : Input V I} {src : V} {xs : List Number}
    (read : Reads input src xs) (count : Usize) (size : count.val = xs.length)
    (reads : WideReads ∨ ∀ n ∈ xs, IsNarrow n) :
    ∃ ys out, prepare_terms input count src = .ok out ∧
      Converted (raw xs) ys ∧ Arranged ys out.val := by
  obtain ⟨ys, conv⟩ := SumGroups.convert SumGroups.padding padding (raw xs)
  obtain ⟨v, call, data⟩ := gather read count size conv reads
  obtain ⟨s, sorted, perm, ordered⟩ := sort_exponents order v.slice
  refine ⟨ys, ⟨s⟩, ?_, conv, ?_, ordered⟩
  · simp only [prepare_terms, call, Std.bind_ok, lift, alloc.vec.Vec.deref_mut,
      Std.uncurry_apply_pair, sorted]
  · rw [← data]
    exact perm


theorem prepare (search : SliceSearch.LastIndex DivisionWordSearch.find)
    (zeros : @DecimalNormalization.TrailingZerosContract NormalizeExtractedBridge.exactPrimitives)
    (distance : ∀ a b : I64, ∃ c, feelite_decnum.core.num.I64.abs_diff a b = .ok c ∧
      c.val = (a.val - b.val).natAbs)
    (widen : ∀ n : U32, ∃ i, feelite_decnum.I64.Insts.CoreConvertFromU32.from n = .ok i ∧
      i.val = (n.val : Int))
    (order : Sorts sortBy)
    {input : Input V I} {src : V} {xs : List Number}
    (read : Reads input src xs) (count : Usize) (size : count.val = xs.length)
    (reads : WideReads ∨ ∀ n ∈ xs, IsNarrow n) :
    ∃ ys out, prepare_terms input count src = .ok out ∧
      Converted (raw xs) ys ∧ Arranged ys out.val :=
  prepare_with_padding ⟨NormalizeFromLeaves.padding (DivisionWordSearch.premise search) zeros, distance, widen⟩
    order read count size reads

open MeanQuotientRunSpec (Divisor word)
open feelite_decnum

def Denominator (n : Divisor) (count : ℕ) : Prop :=
  ∃ d : U64, d.val = count ∧ core.num.nonzero.NonZero.get word n = .ok d

def Means (xs : SumGroupsSpec.Group) (live : List wide.Wide) : Prop :=
  (∃ n, Denominator n xs.length) ∧
  ∀ last n, SumAcrossBandsSpec.Run (live.headD SumBandFoldSpec.zero) live.tail last →
    Denominator n xs.length → ∀ (t : I32) (s : ℕ), t.val = -(s : ℤ) →
      ∃ k r, fixed_division.mean_quotient.calculate last t n = .ok r ∧
        DecimalMean.Rounded (total xs) xs.length s k ∧
        DecimalMean.storedAt (total xs) xs.length s k t.val
          (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) ∧
        ∀ d, d + s ≤ 76 → (∀ x ∈ xs, Fits d (exactValue x)) →
          ∃ v, r = .Ok v ∧ exactValue v = DivisionSpec.decimalValue k t.val ∧
            DivisionNormalizeCanonical.Canonical v ∧ Fits 76 (exactValue v)

private theorem means (groups : Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    {xs ys zs : SumGroupsSpec.Group} {gs os}
    (pos : 0 < xs.length) (size : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (ready : SumSpanRejectionSpec.Ready xs ys zs gs os) : Means xs (kept os) := by
  let d := U64.ofNatCore xs.length (size.trans_lt (by decide))
  have den : d.val = xs.length := U64.ofNatCore_val_eq _
  obtain ⟨n, _, get⟩ := p.contracts.nonzero.wrap d (by omega)
  refine ⟨⟨n, d, den, get⟩, ?_⟩
  intro last divisor run count t s scale
  have input : DecimalMean.Prepared xs last divisor :=
    ⟨⟨ys, zs, gs, os, ready, run⟩, count⟩
  obtain ⟨k, r, call, h, stored⟩ := DecimalMean.calculate groups p view cmp size valid input t scale
  rw [← scale] at stored
  refine ⟨k, r, call, h, stored, ?_⟩
  intro digits space fits
  have allowed := DecimalMean.rounded_fits h pos space (DecimalMean.total_bound fits)
  rw [← scale] at allowed
  have admitted := stored.1 (Or.inr (DecimalMean.rounded_magnitude h pos space
    (DecimalMean.total_bound fits)))
  cases r with
  | Err e =>
    cases e
    exact False.elim (admitted (DecimalSum.machine_fits allowed))
  | Ok v =>
    obtain ⟨value, normal⟩ := admitted
    change exactValue v = _ at value
    exact ⟨v, rfl, value, normal, value.symm ▸ allowed⟩

theorem aggregate (groups : Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise) (order : Sorts sortBy)
    {input : Input V I} {src : V} {xs : List Number}
    (read : Reads input src xs) (count : Usize) (length : count.val = xs.length)
    (pos : 0 < xs.length) (size : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ raw xs, Fits 76 (exactValue x))
    (reads : WideReads ∨ ∀ n ∈ xs, IsNarrow n) :
    ∃ ys out, prepare_terms input count src = .ok out ∧
      (∀ z ∈ out.val, Reduced z) ∧ Ordered out.val ∧ total out.val = total (raw xs) ∧
      (∃ gs os, SumSpanRejectionSpec.Ready (raw xs) ys out.val gs os) ∧
      ∀ gs os, SumSpanRejectionSpec.Ready (raw xs) ys out.val gs os →
        DecimalSum.Paths (total (raw xs)) out.val (kept os) ∧
        (Fits 76 (total (raw xs)) → DecimalSum.Success (total (raw xs)) out.val (kept os)) ∧
        Means (raw xs) (kept os) := by
  have large : 0 < (raw xs).length := by simpa [raw] using pos
  have small : (raw xs).length ≤ 2 ^ 20 := by simpa [raw] using size
  obtain ⟨ys, out, call, conv, ordered⟩ := prepare_with_padding groups.1 order read count length reads
  obtain ⟨_, same, reduced, _, ⟨gs, partition⟩, split⟩ :=
    ((SumGroups.statement groups (raw xs) small).2 ys conv).2 out.val ordered
  obtain ⟨os, outputs⟩ := (split gs partition).2.1
  refine ⟨ys, out, call, reduced, ordered.2, same,
    ⟨gs, os, conv, ordered, partition, outputs⟩, ?_⟩
  intro parts results ready
  refine ⟨(DecimalSum.paths groups p view (raw xs) small valid).2 ys out.val parts results ready, ?_,
    means groups p view cmp large small valid ready⟩
  intro fits
  exact (DecimalSum.sum groups p view (raw xs) (List.ne_nil_of_length_pos large) small valid fits).2
    ys out.val parts results ready

end Feelite.AggregateTerms

#print axioms Feelite.AggregateTerms.reads_possible
#print axioms Feelite.AggregateTerms.sort_possible
#print axioms Feelite.AggregateTerms.sort_exponents
#print axioms Feelite.AggregateTerms.prepare
#print axioms Feelite.AggregateTerms.aggregate
