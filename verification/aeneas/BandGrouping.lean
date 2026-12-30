import BandMerge
import BandSplitProbe
import SumDecimalAlignmentShift
import Batteries.Tactic.OpenPrivate

namespace Feelite.BandGrouping

open Aeneas Aeneas.Std
open SumBandFoldSpec (Band)
open SumGroupsSpec (Decimal Group Apart Partition)
open BandSplitExtract (following)
open BandSplitExtract.eval.builtin_aggregate
open private gap_returns from SumDecimalAlignmentShift

abbrev test := expanded_sum.closure.Insts.CoreOpsFunctionFnMutPairShared1FixedExactDecimalShared2FixedExactDecimalBool
abbrev Iter := BandSplitExtract.core.slice.iter.ChunkBy Decimal expanded_sum.closure
abbrev advance := BandSplitExtract.core.slice.iter.ChunkBy.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next test

theorem adjacent (x y : Decimal) :
    expanded_sum.closure.Insts.CoreOpsFunctionFnMutPairShared1FixedExactDecimalShared2FixedExactDecimalBool.call_mut () (x, y) = .ok (decide (y.exponent.val ≤ x.exponent.val + 97), ()) := by
  obtain ⟨d, call, value⟩ := gap_returns y.exponent x.exponent
  have limit : CARRY_SEPARATION = .ok 98#i128 := by
    unfold CARRY_SEPARATION
    rfl
  simp only [expanded_sum.closure.Insts.CoreOpsFunctionFnMutPairShared1FixedExactDecimalShared2FixedExactDecimalBool.call_mut,
    call, limit, Std.bind_ok, Std.uncurry_apply_pair]
  have iff : d < 98#i128 ↔ y.exponent.val ≤ x.exponent.val + 97 := by
    change d.val < 98 ↔ _
    omega
  have b := propext iff
  simp only [b]

theorem through (x : Decimal) (xs rest : Group) (b : Band (x :: xs))
    (sep : Apart (x :: xs) rest) :
    following test () x (xs ++ rest) = .ok (xs.length, ()) := by
  induction xs generalizing x with
  | nil =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      have gap := sep x (by simp) y (by simp)
      have far : ¬ y.exponent.val ≤ x.exponent.val + 97 := by omega
      simp only [List.nil_append, following, adjacent, Std.bind_ok, Std.uncurry_apply_pair,
        decide_eq_false far, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  | cons y ys ih =>
    rw [Band] at b
    have tail : Apart (y :: ys) rest :=
      fun a ha z hz => sep a (List.mem_cons_of_mem _ ha) z hz
    have more := ih y b.2 tail
    simp only [List.cons_append, following, adjacent, Std.bind_ok, Std.uncurry_apply_pair,
      decide_eq_true b.1.2, ↓reduceIte, more, List.length_cons]

theorem empty (s : Slice Decimal) (h : s.val = []) :
    advance (s, ()) = .ok (none, s, ()) := by
  simp only [advance, BandSplitExtract.core.slice.iter.ChunkBy.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, Std.uncurry_apply_pair, h]

theorem next_group (s first rest : Slice Decimal)
    (all : s.val = first.val ++ rest.val) (ne : first.val ≠ [])
    (band : Band first.val) (sep : Apart first.val rest.val) :
    advance (s, ()) = .ok (some first, rest, ()) := by
  have head : s.val.take first.val.length = first.val := by rw [all, List.take_left]
  have tail : s.val.drop first.val.length = rest.val := by rw [all, List.drop_left]
  cases data : first.val with
  | nil => exact (ne data).elim
  | cons x xs =>
    rw [data] at band sep all
    rw [data, List.length_cons] at head tail
    have more := through x xs rest.val band sep
    simp only [advance, BandSplitExtract.core.slice.iter.ChunkBy.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
      all, List.cons_append, more, Std.bind_ok, Std.uncurry_apply_pair]
    apply congrArg Result.ok
    apply Prod.ext
    · apply congrArg some
      apply Slice.ext
      rw [Slice.from_val, data, ← List.cons_append, ← all]
      exact head
    · apply Prod.ext
      · dsimp only
        apply Slice.ext
        rw [Slice.from_val, ← List.cons_append, ← all]
        exact tail
      · rfl

end Feelite.BandGrouping
