import BandWalk

namespace Feelite.BandWalk

open Aeneas Aeneas.Std Result
open BandSplitExtract
open BandSplitExtract.eval.builtin_aggregate
open BandGrouping (Iter test advance)
open SumGroupsSpec (Decimal kept)
open SignedSumAccumulatorSpec (Coeff)
open DivisionProof (checked)
open DivisionSpec (FitsStorage)
open SumAcrossBandsSpec (view)
open feelite_decnum.wide (Wide)
open FoldBandExtract.eval.builtin_aggregate (fold_band merge)
open BandGuard (Abs)

noncomputable section

def retain (rows : Table) (a : Wide) : Result Table := do
  let s ← a.coefficient_words
  let b ← core.slice.Slice.is_empty s
  if b then ok rows else alloc.vec.Vec.push rows a

theorem retained (rows : Table) (small : rows.val.length ≤ 1)
    (a : Wide) (read : a.coefficient_words = .ok a.words.slice) :
    ∃ out, retain rows a = .ok out ∧ out.val = rows.val ++ kept [a] := by
  have len : a.words.slice.length = a.words.val.length := rfl
  simp only [retain, read, core.slice.Slice.is_empty, Std.bind_ok, len]
  by_cases empty : a.words.val = []
  · refine ⟨rows, ?_, ?_⟩ <;> simp [empty, kept]
  · have room : rows.val.length < Usize.max := by
      rcases Usize.bounds_eq with h | h
      · rw [h, U32.max_eq]
        omega
      · rw [h, U64.max_eq]
        omega
    obtain ⟨out, push, values⟩ := checked (alloc.vec.Vec.push_spec rows a room)
    refine ⟨out, ?_, ?_⟩
    · simpa [empty] using push
    · simpa [kept, empty] using values

abbrev Chain := core.iter.adapters.chain.Chain (core.iter.sources.once.Once (Slice Decimal)) Iter
abbrev pull := core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next stream groups

private theorem stop (s : Slice Decimal) (empty : s.val = []) :
    pull (some none, s, ()) = ok (none, none, s, ()) := by
  have last := BandGrouping.empty s empty
  simp only [pull, core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next, Std.bind_ok,
    Std.uncurry_apply_pair, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, last, bind_tc_ok]

private theorem collected (s t : Slice Decimal) (empty : t.val = []) (init : Table)
    (small : init.val.length ≤ 1) (scratch work : Coeff) (b : Wide)
    (second : fold_band s scratch = .ok (b, work))
    (read : b.coefficient_words = .ok b.words.slice) :
    ∃ out, expanded_sum_loop0 (some (some s), t, ()) scratch init = .ok (work, out) ∧
      out.val = init.val ++ kept [b] := by
  obtain ⟨out, add, h⟩ := retained init small b read
  refine ⟨out, ?_, h⟩
  have final :
      expanded_sum_loop0 (some none, t, ()) work out = .ok (work, out) := by
    rw [expanded_sum_loop0, loop.eq_1]
    have endCall := stop t empty
    simp only [expanded_sum_loop0.body, endCall, Std.bind_ok, Std.uncurry_apply_pair]
  have step :
      expanded_sum_loop0.body (some (some s), t, ()) scratch init =
        ok (ControlFlow.cont ((some none, t, ()), work, out)) := by
    have first : pull (some (some s), t, ()) = ok (some s, some none, t, ()) := by
      simp only [pull, core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
        core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next, Std.bind_ok,
        Std.uncurry_apply_pair, Option.isSome_some, ↓reduceIte]
    simp only [retain, read, core.slice.Slice.is_empty, Std.bind_ok] at add
    simp only [expanded_sum_loop0.body, first, second, read, core.slice.Slice.is_empty, Std.bind_ok,
      Std.uncurry_apply_pair]
    split at add
    · rename_i h
      simp only [h, ↓reduceIte, ok.injEq.mp add]
    · rename_i h
      simp only [h, Bool.false_eq_true, ↓reduceIte, add, Std.bind_ok]
  rw [expanded_sum_loop0, loop.eq_1]
  simp only [step, Std.bind_ok]
  exact final

theorem captured (purpose : SumPurpose) (size : Usize) (s t : Slice Decimal) (empty : t.val = [])
    (scratch work : Coeff) (a b : Wide)
    (first : a.coefficient_words = .ok a.words.slice)
    (second : fold_band s scratch = .ok (b, work))
    (read : b.coefficient_words = .ok b.words.slice) :
    ∃ live, collect purpose size a scratch s (t, ()) = check purpose work live ∧
      live.val = kept [a, b] := by
  let start := alloc.vec.Vec.with_capacity Wide size
  obtain ⟨init, push, eq⟩ := retained start (by exact Nat.zero_le _) a first
  have small : init.val.length ≤ 1 := by
    rw [eq, show start.val = [] from rfl, List.nil_append]
    exact List.length_filter_le _ [a]
  obtain ⟨live, run, vals⟩ := collected s t empty init small scratch work b second read
  refine ⟨live, ?_, ?_⟩
  · simp only [retain, first, core.slice.Slice.is_empty, Std.bind_ok, start] at push
    simp only [collect, first, core.slice.Slice.is_empty, Std.bind_ok, push, BandSplitExtract.once,
      core.iter.traits.iterator.Iterator.chain.default,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter, run, Std.uncurry_apply_pair]
  · have fresh : start.val = [] := rfl
    rw [vals, eq, fresh, List.nil_append]
    exact (List.filter_append (l₁ := [a]) (l₂ := [b])).symm

end

end Feelite.BandWalk
