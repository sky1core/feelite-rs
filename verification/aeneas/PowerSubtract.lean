import PowerSubtractProbe
import RoundedPowerReciprocalProof

namespace Feelite.PowerSubtract

open Aeneas Aeneas.Std Result
open RoundedPowerExtracted
open feelite_decnum.rounded_power (subtract_digits_loop subtract_digits subtract_residue)
open MutableSliceZip (PairIter)

private abbrev Pair := PairIter U8

private theorem zipSome (a b : Slice U8) (i : Nat)
    (ha : i < a.val.length) (hb : i < b.val.length) :
    Feelite.MutableSliceZip.next ⟨⟨a,i⟩,⟨b,i⟩⟩ =
      .ok (some (a.val[i],b.val[i]), ⟨⟨a,i+1⟩,⟨b,i+1⟩⟩,
        fun z x => match x with
          | none => z
          | some p => { z with fst := { z.fst with slice := z.fst.slice.setAtNat i p.1 } }) := by
  unfold MutableSliceZip.next core.slice.iter.IteratorIterMut.next core.slice.iter.IteratorSliceIter.next
  simp [ha, hb]
  refine ⟨rfl, rfl, ?_⟩
  funext z x
  cases x <;> rfl

theorem last (a b : Slice U8) (width : b.val.length < a.val.length) :
    let i := b.val.length
    MutableSliceZip.next ⟨⟨a,i⟩,⟨b,i⟩⟩ =
      .ok (none, ⟨⟨a,i+1⟩,⟨b,i⟩⟩, fun z _ => z) := by
  unfold MutableSliceZip.next core.slice.iter.IteratorIterMut.next core.slice.iter.IteratorSliceIter.next
  simp [width]

private def Filled (a v : Slice U8) (i : ℕ) (back : Pair → Pair) : Prop :=
  v.val.length = a.val.length ∧
  v.val.drop i = a.val.drop i ∧
  ∀ z : Pair, z.fst.slice.val.length = a.val.length →
    (back z).fst.slice.val = v.val.take i ++ z.fst.slice.val.drop i

private def update (i : ℕ) (x : U8) (z : Pair) : Pair :=
  { z with fst := { z.fst with slice := z.fst.slice.setAtNat i x } }

private theorem advance (a v : Slice U8) (i : Usize) (back : Pair → Pair) (x : U8)
    (hi : i.val < a.val.length) (h : Filled a v i.val back) :
    Filled a (v.set i x) (i.val + 1) (fun z => back (update i.val x z)) := by
  have hv : i.val < v.val.length := by rw [h.1]; exact hi
  unfold Filled
  simp only [Slice.set_val_eq, List.length_set]
  refine ⟨h.1, ?_, ?_⟩
  · rw [List.drop_set_of_lt (by omega)]
    simpa only [List.drop_drop] using congrArg (List.drop 1) h.2.1
  intro z hz
  have hz' : i.val < z.fst.slice.val.length := by omega
  rw [h.2.2 _ (by simp [update, Slice.setAtNat, hz])]
  simp only [update, Slice.setAtNat, Slice.from_val]
  rw [List.take_succ_eq_append_getElem (by simp [hv]), List.getElem_set_self,
    List.take_set, List.set_eq_of_length_le (show (v.val.take i.val).length ≤ i.val by simp), List.drop_set,
    ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.drop_eq_getElem_cons hz']
  simp only [List.set_cons_zero, List.append_assoc, List.singleton_append]

private theorem walk (a b : Slice U8) (width : b.val.length < a.val.length)
    (i : Usize) (v : Slice U8) (back : Pair → Pair) (borrow : I8)
    (bound : i.val ≤ b.val.length) (filled : Filled a v i.val back) :
    Std.bind (subtract_digits_loop ⟨⟨a,i.val⟩,⟨b,i.val⟩⟩ back borrow)
        (fun p => ok (p.2.fst.slice, p.1)) =
      subtractDigits (b.val.drop i.val) i v borrow := by
  generalize remains : b.val.drop i.val = ys
  induction ys generalizing i v back borrow with
  | nil =>
    have hi : i.val = b.val.length := by have := List.drop_eq_nil_iff.mp remains; omega
    rw [subtract_digits_loop, loop.eq_1, subtractDigits]
    simp only [hi, subtract_digits_loop.body, Std.uncurry_apply_pair, last a b width,
      Std.bind_ok, Result.ok.injEq, Prod.mk.injEq, and_true]
    apply Slice.ext
    rw [filled.2.2 _ rfl]
    rw [← hi, ← filled.2.1, List.take_append_drop]
  | cons y ys ih =>
    have hb : i.val < b.val.length := by
      by_contra h
      simp only [List.drop_of_length_le (Nat.le_of_not_gt h)] at remains
      cases remains
    have ha : i.val < a.val.length := by omega
    have hv : i.val < v.val.length := by rw [filled.1]; exact ha
    rw [List.drop_eq_getElem_cons hb, List.cons.injEq] at remains
    rcases remains with ⟨rfl, tail⟩
    have current := filled.2.1
    rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hv, List.cons.injEq] at current
    obtain ⟨x, read, same⟩ := checked (Slice.index_usize_spec v i hv)
    have hx : x = a.val[i.val] := same.trans current.1
    obtain ⟨j, step, inc⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) (by
      have one : (1#usize).val = 1 := rfl
      rw [one]
      exact Nat.le_trans ha (Slice.length_ineq a)))
    have jv : j.val = i.val + 1 := inc
    have put (d : U8) : Slice.update v i d = .ok (v.set i d) := by
      obtain ⟨s, run, rfl⟩ := checked (Slice.update_spec v i d hv)
      exact run
    rw [subtract_digits_loop, loop.eq_1, subtractDigits]
    simp only [subtract_digits_loop.body, Std.uncurry_apply_pair, zipSome a b i.val ha hb,
      Std.bind_ok, Std.lift, Std.bind_assoc, read, hx, put, step]
    iterate 4
      congr 1
      funext _
    rename_i _ diff _ result
    let low := IScalar.hcast .U8 result
    let carry := core.convert.num.FromI8Bool.from (decide (diff < 0#i8))
    have good := advance a v i back low ha filled
    rw [← jv] at good
    have doneStep := ih j _ _ carry (by omega) good (by rw [jv]; exact tail)
    rw [jv] at doneStep
    simpa only [subtract_digits_loop, subtract_digits_loop.body, Std.uncurry_apply_pair,
      Std.lift, Std.bind_ok, Std.bind_assoc, update, low, carry] using doneStep

theorem digits (a b : Slice U8) (width : b.val.length < a.val.length) :
    Std.bind (subtract_digits a b) (fun p => ok (p.2, p.1)) =
      subtractDigits b.val 0#usize a 0#i8 := by
  have filled : Filled a a 0 (fun z => z) :=
    ⟨rfl, rfl, fun z _ => by simp⟩
  have value := walk a b width 0#usize a (fun z => z) 0#i8 (Nat.zero_le _) filled
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at value
  simp only [subtract_digits, core.slice.Slice.iter_mut, MutableSliceZip.init,
    core.slice.Slice.iter, Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc]
  rw [← value]
  congr 1
  funext ⟨_, _⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

theorem agree (value denominator : Slice U8) :
    subtract_residue value denominator = (do
      let ord ← feelite_decnum.rounded_power.residue_order value denominator
      let below ← feelite_decnum.core.cmp.Ordering.is_lt ord
      massert (¬ below)
      subtractResidue value denominator) := by
  by_cases width : denominator.val.length < value.val.length
  · rw [subtract_residue, subtractResidue, ← digits value denominator width]
    simp only [Std.bind_assoc, Std.lift, Std.bind_ok]
    congr 1
  have empty : value.val[denominator.len.val]? = none :=
    List.getElem?_eq_none (Nat.le_of_not_gt width)
  simp only [subtract_residue, feelite_decnum.rounded_power.residue_order, Slice.index_usize,
    Slice.getElem?_Usize_eq, empty, Std.bind_fail]

theorem difference (c : CoreOrder) (value denominator : Slice U8)
    (width : value.val.length = denominator.val.length + 1) (hv : Decimal value.val)
    (hd : Decimal denominator.val) (ge : lsd denominator.val ≤ lsd value.val) :
    ∃ out, subtract_residue value denominator = .ok out ∧
      out.val.length = value.val.length ∧ Decimal out.val ∧
      lsd out.val + lsd denominator.val = lsd value.val := by
  have notLt : compare (lsd value.val) (lsd denominator.val) ≠ Ordering.lt :=
    fun h => (Nat.not_lt_of_ge ge) (Nat.compare_eq_lt.mp h)
  rw [agree value denominator]
  simpa only [residue_order_spec c value denominator width hv hd, Std.bind_ok, c.isLt,
    massert, notLt, decide_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    using subtract_residue_spec value denominator width hv hd ge

theorem rejected (c : CoreOrder) (value denominator : Slice U8)
    (width : value.val.length = denominator.val.length + 1) (hv : Decimal value.val)
    (hd : Decimal denominator.val) (lt : lsd value.val < lsd denominator.val) :
    subtract_residue value denominator = .fail .assertionFailure := by
  rw [agree value denominator]
  simp only [residue_order_spec c value denominator width hv hd, Std.bind_ok, c.isLt,
    Nat.compare_eq_lt.mpr lt, decide_true, massert, not_true_eq_false, ↓reduceIte, Std.bind_fail]

theorem after_compare (value denominator : Slice U8)
    (o : Ordering)
    (compared : feelite_decnum.rounded_power.residue_order value denominator = .ok o)
    (ge : feelite_decnum.core.cmp.Ordering.is_lt o = .ok false) :
    subtract_residue value denominator = subtractResidue value denominator := by
  rw [agree value denominator]
  simp only [compared, ge, massert, Std.bind_ok, Bool.false_eq_true, not_false_eq_true,
    ↓reduceIte]

end Feelite.PowerSubtract

#print axioms Feelite.PowerSubtract.last
#print axioms Feelite.PowerSubtract.digits
#print axioms Feelite.PowerSubtract.agree
#print axioms Feelite.PowerSubtract.difference
#print axioms Feelite.PowerSubtract.rejected
#print axioms Feelite.PowerSubtract.after_compare
