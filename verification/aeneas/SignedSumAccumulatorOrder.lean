import SignedSumAccumulatorSpec

namespace Feelite.SignedSumAccumulator

open Aeneas Aeneas.Std
open SignedSumAccumulatorSpec
open DivisionCorePremises (wordsValue)
open feelite_decnum
open wide.mean.limb_workspace (SignedWords)

private theorem compare_equal_width_correct (c : Comparison)
    (eqWidth : LexStatement) (a b : Slice U64) (h : a.val.length = b.val.length) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) := by
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  rw [← eqWidth a.val b.val h]
  exact c.iterCmp ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl h

theorem order_by_op (eqWidth : LexStatement)
    (ltWidth : ∀ {a b : List U64}, Normal b → a.length < b.length → wordsValue a < wordsValue b) :
    ∀ (_ : Comparison) (a b : SignedWords), Normal a.words.val → Normal b.words.val →
    let sub := a.negative != b.negative
    let ord := if sub then compare (wordsValue a.words.val) (wordsValue b.words.val)
               else compare a.words.val.length b.words.val.length
    wide.mean.limb_workspace.signed_order.byOp a b = .ok (ord, radix_carry.LimbOp.ofSub sub) := by
  intro c a b ha hb
  have equal_run (o : Ordering) :
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq o .eq = .ok (decide (o = .eq)) :=
    c.equal o .eq
  have length_run :
      lift (core.cmp.impls.OrdUsize.cmp (Slice.len a.words) (Slice.len b.words)) =
        .ok (compare a.words.val.length b.words.val.length) := rfl
  unfold wide.mean.limb_workspace.signed_order.byOp
  by_cases hsub : a.negative ≠ b.negative
  · have sub : (a.negative != b.negative) = true := bne_iff_ne.mpr hsub
    simp only [ite_eq_right hsub, length_run, Std.bind_ok, sub, radix_carry.LimbOp.ofSub, ite_true]
    rcases lt_trichotomy a.words.val.length b.words.val.length with hlt | heq | hgt
    · simp only [Nat.compare_eq_lt.mpr hlt, Nat.compare_eq_lt.mpr (ltWidth hb hlt),
        equal_run, Std.bind_ok]
      rfl
    · simp only [Nat.compare_eq_eq.mpr heq, equal_run, Std.bind_ok]
      rw [compare_equal_width_correct c eqWidth a.words b.words heq, Std.bind_ok]
      exact ite_eq_left (decide_true _)
    · simp only [Nat.compare_eq_gt.mpr hgt, Nat.compare_eq_gt.mpr (ltWidth ha hgt),
        equal_run, Std.bind_ok]
      rfl
  · have eq := not_ne_iff.mp hsub
    simp only [ite_true, length_run, Std.bind_ok, eq, bne_self_eq_false,
      radix_carry.LimbOp.ofSub, Bool.false_eq_true, ite_false]

theorem order_correct (eqWidth : LexStatement)
    (ltWidth : ∀ {a b : List U64}, Normal b → a.length < b.length → wordsValue a < wordsValue b) :
    OrderStatement := by
  intro c a b ha hb
  unfold wide.mean.limb_workspace.signed_order
  rw [order_by_op eqWidth ltWidth c a b ha hb, Std.bind_ok]
  cases sub : (a.negative != b.negative) <;> rfl

end Feelite.SignedSumAccumulator
