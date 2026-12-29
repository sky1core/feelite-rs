import AddToWords
import AddToSign
import MeanGrouping
import SignedSumAccumulatorProof
import SumDecimalAlignmentInto
import SampleRatioLeaves

namespace Feelite.AddTo

open Aeneas Aeneas.Std
open SignedSumAccumulatorSpec (Coeff Normal Addition signed)
open DivisionCorePremises (radix wordsValue wordsValue_lt)
open DivisionProof (checked words_append words_cons words_nil)
open RadixCombineChecked (bit)
open AddToWords (Carry Borrow)
open private used_correct from SumDecimalAlignmentInto
open feelite_decnum.wide.mean.limb_workspace (SignedWords signed_order)

noncomputable def store (zs : List U64) (grow : Bool) : Result Coeff :=
  if fits : zs.length ≤ Usize.max then
    let v := alloc.vec.Vec.from zs fits
    if grow then alloc.vec.Vec.push v 1#u64
    else do
      let used ← feelite_decnum.payload.integer_words v.slice
      feelite_decnum.alloc.vec.Vec.truncate alloc.alloc.Global v used
  else .fail .maximumSizeExceeded

theorem stored (c : MeanKernelSpec.Extracted) (zs : List U64) (room : zs.length < Usize.max)
    (grow : Bool) :
    ∃ out, store zs grow = .ok out ∧ Normal out.val ∧
      wordsValue out.val = wordsValue zs + radix ^ zs.length * bit grow := by
  let v := alloc.vec.Vec.from zs room.le
  have dataV : v.val = zs := alloc.vec.Vec.from_val ..
  rw [store, dite_eq_left room.le]
  cases grow with
  | true =>
    obtain ⟨out, pushed, data⟩ := checked (alloc.vec.Vec.push_spec v 1#u64 (by rwa [dataV]))
    rw [dataV] at data
    refine ⟨out, pushed, ?_, ?_⟩
    · intro w last
      rw [data] at last
      have : w = 1#u64 := by simpa using last.symm
      rw [this]
      decide
    · rw [data, words_append, words_cons, words_nil, Nat.mul_zero, Nat.add_zero]
      rfl
  | false =>
    obtain ⟨n, used, trimmed⟩ := used_correct (MeanGrouping.alignment c) v.slice
    obtain ⟨out, truncated, data⟩ := c.buffer.truncate v n
    rw [dataV] at data
    rw [show v.slice.val = zs from dataV] at trimmed
    refine ⟨out, ?_, ?_, ?_⟩
    · change (do
        let u ← feelite_decnum.payload.integer_words v.slice
        feelite_decnum.alloc.vec.Vec.truncate alloc.alloc.Global v u) = _
      rw [used, bind_tc_ok, truncated]
    · rw [data]
      exact trimmed.2.2
    · rw [data, show bit false = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      exact trimmed.value

noncomputable def combine (sub : Bool) (xs ys : List U64) : Result Coeff := do
  let (zs, carry) ← AddToWords.run sub false xs ys
  massert (!carry || !sub)
  store zs (carry && !sub)

theorem combined (c : MeanKernelSpec.Extracted) (ha : Carry) (hb : Borrow)
    (sub : Bool) (xs ys : List U64) (same : xs.length = ys.length)
    (room : xs.length < Usize.max) (order : sub = true → wordsValue ys ≤ wordsValue xs) :
    ∃ out, combine sub xs ys = .ok out ∧ Normal out.val ∧
      (if sub then wordsValue out.val + wordsValue ys = wordsValue xs
       else wordsValue out.val = wordsValue xs + wordsValue ys) := by
  obtain ⟨zs, carry, run, width, value⟩ := AddToWords.correct ha hb sub false xs ys same
  have safe : (carry = true → sub = false) := by
    rintro rfl
    cases sub with
    | false => rfl
    | true =>
      have less := order rfl
      have bound := wordsValue_lt zs
      rw [width] at bound
      simp only [ite_true, bit, Bool.false_eq_true, ite_false, Nat.mul_one] at value
      omega
  obtain ⟨out, put, normal, result⟩ := stored c zs (width.trans_lt room) (carry && !sub)
  refine ⟨out, ?_, normal, ?_⟩
  · have check : massert (!carry || !sub) = .ok () := by
      apply (massert_ok _).2
      cases carry <;> cases sub <;> simp_all
    simp only [combine, run, Std.bind_ok, Std.uncurry_apply_pair, check, put]
  · rw [result, width]
    have keep : (carry && !sub) = carry := by
      cases carry
      · rfl
      · rw [safe rfl]
        rfl
    rw [keep]
    cases sub with
    | false => exact value
    | true =>
      have no : carry = false := by cases carry <;> simp_all
      simpa [no, bit] using value

def pad (xs : List U64) (n : ℕ) : List U64 := xs ++ List.replicate (n - xs.length) 0#u64

private theorem padded (xs : List U64) (n : ℕ) :
    wordsValue (pad xs n) = wordsValue xs := by
  rw [pad, words_append, DivisionProof.words_replicate_zero, Nat.mul_zero, Nat.add_zero]

noncomputable def model (a : Coeff) (negative : Bool) (b : SignedWords) : Result (Bool × Coeff) := do
  let (order, sub) ← signed_order ⟨a.slice, negative⟩ b
  let rev := decide (order = Ordering.lt)
  let width := max a.val.length b.words.val.length
  let x := pad a.val width
  let y := pad b.words.val width
  let out ← combine sub (if rev && sub then y else x) (if rev && sub then x else y)
  let empty ← alloc.vec.Vec.is_empty out
  .ok (!empty && if rev then b.negative else negative, out)

theorem addition (c : MeanKernelSpec.Extracted) (ha : Carry) (hb : Borrow)
    (cmp : SignedSumAccumulatorSpec.Comparison) : Addition model := by
  intro a negative b na nb ra rb
  let sub := negative != b.negative
  let ord := if sub then compare (wordsValue a.val) (wordsValue b.words.val)
    else compare a.val.length b.words.val.length
  let rev := decide (ord = Ordering.lt)
  have sorted : signed_order ⟨a.slice, negative⟩ b = .ok (ord, sub) :=
    SignedSumAccumulator.ordering cmp _ _ na nb
  have reversed : AddToSign.Order a.val b.words.val negative b.negative rev := rfl
  let w := max a.val.length b.words.val.length
  let x := pad a.val w
  let y := pad b.words.val w
  let xs := if rev && sub then y else x
  let ys := if rev && sub then x else y
  have lx : x.length = w := by simp [x, w, pad]
  have ly : y.length = w := by simp [y, w, pad]
  have same : xs.length = ys.length := by unfold xs ys; split <;> simp only [lx, ly]
  have room : xs.length < Usize.max := by
    have enough : w < Usize.max := Nat.max_lt.2 ⟨ra, rb⟩
    unfold xs
    split <;> simpa only [lx, ly]
  have order : sub = true → wordsValue ys ≤ wordsValue xs := by
    intro h
    have ok := AddToSign.magnitude _ _ _ _ _ reversed h
    cases hrev : rev <;> simp [hrev, h, xs, ys, x, y, padded] at ok ⊢ <;> exact ok
  obtain ⟨out, sum, normal, value⟩ := combined c ha hb sub xs ys same room order
  refine ⟨!out.val.isEmpty && if rev then b.negative else negative, out, ?_, normal, ?_⟩
  · simp only [model, sorted, Std.bind_ok, Std.uncurry_apply_pair]
    change (do
      let result ← combine sub xs ys
      let empty ← alloc.vec.Vec.is_empty result
      .ok (!empty && if rev then b.negative else negative, result)) = _
    rw [sum, bind_tc_ok]
    have emp : alloc.vec.Vec.is_empty out = .ok out.val.isEmpty := by
      change Result.ok (decide (out.val.length = 0)) = _
      cases out.val <;> rfl
    rw [emp, bind_tc_ok]
  · apply AddToSign.combine _ _ _ _ _ _
    have : (negative != b.negative) = sub := rfl
    rw [this]
    cases hsub : sub <;> cases hrev : rev <;>
      simp [xs, ys, x, y, hsub, hrev, padded] at value ⊢ <;> exact value

open SignedSumAccumulatorSpec (freshVector empty moveVector Operations)

theorem take (a : Coeff) : moveVector (.ok empty) a = .ok (a, empty) := by
  simp [moveVector, feelite_decnum.core.mem.take, Std.bind_ok]

def Same : Prop :=
  ∀ (a : Coeff) (negative : Bool) (b : SignedWords),
    Normal a.val → Normal b.words.val →
    a.val.length < Usize.max → b.words.val.length < Usize.max →
      feelite_decnum.wide.mean.limb_workspace.add_to a negative b = model a negative b

theorem operations (c : MeanKernelSpec.Extracted) (ha : Carry) (hb : Borrow)
    (cmp : SignedSumAccumulatorSpec.Comparison) (fresh : freshVector = .ok empty) (link : Same) : Operations := by
  refine ⟨fresh, take, ?_⟩
  intro a neg b na nb ra rb
  rw [link a neg b na nb ra rb]
  exact addition c ha hb cmp a neg b na nb ra rb

theorem comparison (arithmetic : SampleRatioLeaves.Arithmetic) : SignedSumAccumulatorSpec.Comparison := by
  refine ⟨?_, arithmetic.orderingEq⟩
  intro a b ia ib width
  rw [SignedSumAccumulator.lexical _ _ width]
  exact arithmetic.iterCmp a b ia ib width

end Feelite.AddTo

#print axioms Feelite.AddTo.stored
#print axioms Feelite.AddTo.combined
#print axioms Feelite.AddTo.addition
#print axioms Feelite.AddTo.take
#print axioms Feelite.AddTo.operations
#print axioms Feelite.AddTo.comparison
