import FoldBandProbe
import SumBandFoldProof

namespace Feelite.BandFolding

open Aeneas Aeneas.Std
open SumBandFoldSpec
open SignedSumAccumulatorSpec (Coeff)
open DivisionSpec (FixedExactDecimal)
open DivisionProof (checked)
open feelite_decnum
open wide (Wide WideRead)
open FoldBandExtract.eval.builtin_aggregate

private theorem fresh (c : Contracts) :
    FoldBandExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default = .ok zero := by
  have init := c.2.fresh
  unfold SignedSumAccumulatorSpec.freshVector at init
  simp only [FoldBandExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default,
    init, core.default.DefaultBool.default, Std.bind_ok]
  rfl

private theorem buffer {v : WideRead} {p : wide.mean.RightAlignment}
    (bound : needed v p ≤ Usize.max) (scratch : Coeff) :
    ∃ (k : U128) (steps size : Usize) (tmp : Coeff),
      wide.mean.decimal_alignment_steps (core.convert.num.FromU128U64.from p.right_shift) = .ok k ∧
      Std.lift (UScalar.cast .Usize k) = .ok steps ∧
      v.words.len + steps = Result.ok size ∧
      alloc.vec.Vec.resize core.clone.CloneU64 scratch size 0#u64 = .ok tmp ∧
      Scratch v p tmp.slice := by
  obtain ⟨k, run, hk, _⟩ := SumDecimalAlignment.steps (core.convert.num.FromU128U64.from p.right_shift)
  rw [core.convert.num.FromU128U64.from_val_eq] at hk
  have room : v.words.val.length + k.val ≤ Usize.max := by
    rw [hk]
    exact bound
  obtain ⟨steps, castRun, castEq⟩ := checked
    (UScalar.cast_inBounds_spec .Usize k (by
      rw [UScalar.max_USize_eq]; omega))
  change steps.val = k.val at castEq
  have fits : v.words.len.val + steps.val ≤ Usize.max := by
    rw [Slice.len_val, castEq]
    exact room
  obtain ⟨size, added, value⟩ := checked (Usize.add_spec fits)
  obtain ⟨tmp, resized, resizedEq⟩ := checked
    (alloc.vec.Vec.resize_spec core.clone.CloneU64 scratch size 0#u64 rfl)
  refine ⟨k, steps, size, tmp, run, castRun, added, resized, ?_⟩
  intro _
  change tmp.val.length = needed v p
  rw [resizedEq, List.resize_length, value, Slice.len_val, castEq, hk]
  rfl

private theorem take_prefix (u : Usize) (back rhs : Slice U64)
    (len : u.val ≤ back.val.length) (equal : rhs.val = back.val.take u.val) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
      ⟨back⟩ ⟨u⟩ = .ok rhs := by
  obtain ⟨words, indexed, h, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ back len)
  change words.val = back.val.slice 0 u.val at h
  rw [List.slice_zero_j] at h
  have eq := Slice.ext words rhs (h.trans equal.symm)
  subst rhs
  exact indexed

theorem merge_step {a : Wide} {v : WideRead} {p : wide.mean.RightAlignment}
    {Q : Wide → Prop}
    (read : wide.Wide.read a = .ok ⟨a.words.slice, a.exponent, a.negative⟩)
    (align : wide.mean.right_alignment ⟨a.words.slice, a.exponent, a.negative⟩ v = .ok p)
    (signed : wide.WideRead.signed_words v = .ok ⟨v.words, v.negative⟩)
    (bound : needed v p ≤ Usize.max)
    (advance : ∀ work, Scratch v p work →
      ∃ rhs out, SignedSumAccumulatorSpec.Prepared v.words p.right_shift work rhs ∧
        wide.mean.add_aligned_to a p.exponent ⟨rhs, v.negative⟩ = .ok out ∧ Q out)
    (scratch : Coeff) :
    ∃ out next, merge a v scratch = .ok (out, next) ∧ Q out := by
  by_cases shift : p.right_shift = 0#u64
  · obtain ⟨rhs, out, prepared, add, done⟩ :=
      advance scratch.slice (fun h => False.elim (h (by rw [shift]; rfl)))
    simp only [SignedSumAccumulatorSpec.Prepared, shift, ite_true] at prepared
    subst rhs
    refine ⟨out, scratch, ?_, done⟩
    simp only [merge, read, Std.bind_ok, Std.uncurry_apply_pair, align, signed, shift, ite_true, add]
  · obtain ⟨k, steps, size, tmp, run, castRun, added, resized, space⟩ := buffer bound scratch
    obtain ⟨rhs, out, prepared, add, done⟩ := advance tmp.slice space
    rw [SignedSumAccumulatorSpec.Prepared, ite_eq_right shift] at prepared
    obtain ⟨used, back, scaled, len, equal⟩ := prepared
    refine ⟨out, ⟨back⟩, ?_, done⟩
    have eq : UScalar.cast .Usize k = steps := Result.ok_injective castRun
    subst steps
    have indexed := take_prefix used back rhs len equal
    simp only [merge, read, Std.bind_ok, Std.uncurry_apply_pair, align, signed,
      ite_eq_right shift, Std.lift, run, added, resized,
      alloc.vec.Vec.deref_mut, scaled, indexed, add]

private theorem advance {i : ℕ} {a : Wide} {x : FixedExactDecimal} {Q : Wide → Prop}
    (hi : i < 2 ^ 20) (step : Step i a x Q) (scratch : Coeff) :
    ∃ v out work, wide.borrow_fixed_wide x = .ok v ∧
      merge a v scratch = .ok (out, work) ∧ Q out := by
  obtain ⟨v, p, plan, _, result⟩ := step
  have room : needed v p ≤ Usize.max := by
    apply plan.width.trans
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]; omega
    · rw [h, U64.max_eq]; omega
  obtain ⟨out, next, run, done⟩ := merge_step (Q := Q) plan.read plan.align
    plan.view.signedWords room (fun work space => by
      obtain ⟨rhs, out, edge, ok⟩ := result work space
      exact ⟨rhs, out, edge.prepared, edge.add, ok⟩) scratch
  exact ⟨v, out, next, plan.view.borrow, run, done⟩

private theorem consume (s : Slice FixedExactDecimal) (small : s.val.length ≤ 2 ^ 20)
    (Q : Wide → Prop) (xs : List FixedExactDecimal) (i : ℕ) (a : Wide) (scratch : Coeff)
    (rest : s.val.drop i = xs) (trace : Trace i a xs Q) :
    ∃ out work, fold_band_loop ⟨s, i⟩ scratch a = .ok (out, work) ∧ Q out := by
  induction xs generalizing i a scratch with
  | nil =>
    have last : ¬i < s.len.val := by
      rw [Slice.len_val]
      have := congrArg List.length rest
      rw [List.length_drop, List.length_nil] at this
      change ¬i < s.val.length
      omega
    refine ⟨a, scratch, ?_, trace⟩
    rw [fold_band_loop, loop.eq_1]
    simp only [fold_band_loop.body, core.slice.iter.IteratorSliceIter.next, dite_eq_right last,
      Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    have lt : i < s.val.length := by
      have := congrArg List.length rest
      rw [List.length_drop, List.length_cons] at this
      omega
    have read : core.slice.iter.IteratorSliceIter.next (⟨s, i⟩ : core.slice.iter.Iter _) =
        .ok (some x, ⟨s, i + 1⟩) := by
      have next : i < s.len.val := by rw [Slice.len_val]; exact lt
      rw [List.drop_eq_getElem_cons lt] at rest
      have head := (List.cons.inj rest).1
      rw [← head]
      simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left next]
      rfl
    rw [List.drop_eq_getElem_cons lt] at rest
    have tail := (List.cons.inj rest).2
    rw [Trace] at trace
    obtain ⟨v, b, w, borrow, add, more⟩ := advance (lt.trans_le small) trace scratch
    obtain ⟨out, work, run, post⟩ := ih (i + 1) b w tail more
    refine ⟨out, work, ?_, post⟩
    rw [fold_band_loop, loop.eq_1]
    simp only [fold_band_loop.body, read, Std.bind_ok, Std.uncurry_apply_pair, borrow, add]
    exact run

theorem traced (c : Contracts) (s : Slice FixedExactDecimal)
    (small : s.val.length ≤ 2 ^ 20) (scratch : Coeff) {Q : Wide → Prop}
    (trace : Trace 0 zero s.val Q) :
    ∃ out work, fold_band s scratch = .ok (out, work) ∧ Q out := by
  obtain ⟨out, work, run, final⟩ :=
    consume s small Q s.val 0 zero scratch List.drop_zero trace
  refine ⟨out, work, ?_, final⟩
  simp only [fold_band, fresh c, Std.bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

theorem exact_sum (c : Contracts) (s : Slice FixedExactDecimal)
    (small : s.val.length ≤ 2 ^ 20) (band : Band s.val) (scratch : Coeff) :
    ∃ out work, fold_band s scratch = .ok (out, work) ∧ Final s.val out := by
  exact traced c s small scratch (SumBandFold.statement c s.val small band).1

end Feelite.BandFolding

#print axioms Feelite.BandFolding.exact_sum
