import PowerAssign
import PowerSubtract

namespace Feelite.PowerReciprocal

open Aeneas Aeneas.Std Result
open RoundedPowerExtracted
open PowerStage.feelite_decnum.rounded_power
  (divide_digits_loop0_loop0 divide_digits_loop0 divide_digits double_digits_loop double_digits
    reciprocal_endpoint)
open PowerStage.feelite_decnum (Uint256)

private theorem bind_success {α β : Type} (r : Result α) (f g : α → Result β)
    (agree : ∀ x, r = .ok x → f x = g x) : Std.bind r f = Std.bind r g := by
  cases r with
  | ret x => simpa only [Std.bind_ok] using agree x rfl
  | div => simp
  | vis e _ =>
    cases e
    rw [Std.bind_vis, Std.bind_vis]
    congr 1
    funext x
    exact PEmpty.elim x

theorem inner (denominator remainder : Slice U8) :
    divide_digits_loop0_loop0 denominator remainder 0#u8 = residueDigit denominator remainder := by
  unfold divide_digits_loop0_loop0 residueDigit
  congr 1
  funext ⟨v, d⟩
  simp only [divide_digits_loop0_loop0.body, residueDigitBody]
  apply bind_success
  intro order cmp
  apply bind_success
  intro below lt
  cases below with
  | true => rfl
  | false => rw [PowerSubtract.after_compare v denominator order cmp lt]

private abbrev Span := core.ops.range.RangeInclusive I128

private def left (r : Span) : ℕ :=
  if r.exhausted then 0 else (r.end.val - r.start.val + 1).toNat

private abbrev step := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
  core.iter.range.StepI128

private theorem empty (r : Span) (n : left r = 0) : step r = .ok (none, r) := by
  have stop : r.is_empty core.iter.range.StepI128.partialOrdInst = .ok true := by
    unfold core.ops.range.RangeInclusive.is_empty
    split
    · rfl
    next h =>
      simp only [left, show r.exhausted = false by simpa using h, Bool.false_eq_true, ↓reduceIte] at n
      have le : core.iter.range.StepI128.partialOrdInst.le r.start r.end = .ok false := by
        change ok (decide (r.start.val ≤ r.end.val)) = ok false
        rw [decide_eq_false (by omega)]
      rw [le, Std.bind_ok]
      rfl
  rw [step, core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next, stop,
    Std.bind_ok, ite_eq_left rfl]

private theorem more (r : Span) (n j : ℕ) (count : left r = n + 1)
    (start : r.start.val = (j : ℤ)) :
    ∃ t, step r = .ok (some r.start, t) ∧ left t = n ∧ (0 < n → t.start.val = (↑(j + 1) : ℤ)) := by
  have run : r.exhausted = false := by
    cases h : r.exhausted <;> simp [left, h] at count ⊢
  simp only [left, run, Bool.false_eq_true, ↓reduceIte] at count
  have stop : r.is_empty core.iter.range.StepI128.partialOrdInst = .ok false := by
    have le : core.iter.range.StepI128.partialOrdInst.le r.start r.end = .ok true := by
      change ok (decide (r.start.val ≤ r.end.val)) = ok true
      rw [decide_eq_true (by omega)]
    rw [core.ops.range.RangeInclusive.is_empty, ite_eq_right (by simp [run]), le, Std.bind_ok]
    rfl
  have lt : core.iter.range.StepI128.partialOrdInst.lt r.start r.end =
      .ok (decide (r.start.val < r.end.val)) := rfl
  rw [step, core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next, stop,
    Std.bind_ok, ite_eq_right (by decide), lt, Std.bind_ok]
  simp only [decide_eq_true_eq]
  split
  next h =>
    have bound := r.end.hBounds
    have room : r.start.val + (1#usize).val ≤ IScalar.max .I128 := by
      rw [show (1#usize).val = 1 by rfl]
      rw [← IScalar.rMax_eq_max, IScalar.rMax_eq_pow_numBits]
      omega
    have forward : ∃ x, core.iter.range.Step.forward_checked core.iter.range.StepI128 r.start 1#usize = .ok (some x) ∧
        x.val = r.start.val + 1 := by
      change ∃ x, core.iter.range.IScalarStep.forward_checked r.start 1#usize = .ok (some x) ∧ _
      rw [core.iter.range.IScalarStep.forward_checked, dite_eq_left room]
      refine ⟨_, rfl, ?_⟩
      simp [show (1#usize).val = 1 by rfl]
    obtain ⟨x, hx, xv⟩ := forward
    refine ⟨⟨x,r.end,r.exhausted⟩, ?_, ?_, ?_⟩
    · rw [hx, Std.bind_ok]
    · simp [left, run, xv]
      omega
    · simp [xv]
      omega
  next h =>
    rw [show core.iter.range.StepI128.cloneInst.clone r.start = .ok r.start by rfl, Std.bind_ok]
    refine ⟨⟨r.start,r.end,true⟩, rfl, ?_, ?_⟩ <;> simp [left] <;> omega

private theorem outer (denominator : Slice U8) (digits : Usize) (n j : ℕ) (r : Span)
    (q : Uint256) (remainder : Slice U8) (count : left r = n)
    (start : 0 < n → r.start.val = (j : ℤ)) :
    Std.bind (divide_digits_loop0 r denominator digits q remainder) (fun p => ok (p.2, p.1)) =
      divideDigits denominator digits n j remainder q := by
  induction n generalizing j r q remainder with
  | zero =>
    have stopped := empty r count
    unfold step at stopped
    rw [divide_digits_loop0, loop.eq_1, divideDigits]
    simp only [divide_digits_loop0.body, Std.uncurry_apply_pair, stopped, Std.bind_ok]
  | succ n ih =>
    have first := start (Nat.succ_pos n)
    obtain ⟨t, run, remaining, idx⟩ := more r n j count first
    unfold step at run
    have zero : (r.start = 0#i128) = (j = 0) := by
      apply propext
      constructor
      · intro h
        rw [h, show (0#i128).val = 0 by rfl] at first
        omega
      · intro h
        apply IScalar.eq_of_val_eq
        rw [first, h]
        rfl
    have recStep (q1 : Uint256) (v : Slice U8) := ih (j+1) t q1 v remaining idx
    rw [divide_digits_loop0, loop.eq_1, divideDigits]
    simp only [divide_digits_loop0.body, Std.uncurry_apply_pair, run, Std.bind_ok, Std.lift,
      Std.bind_assoc, copyWithin, inner, zero, ← recStep]
    iterate 3
      congr 1
      funext _
    congr 1
    funext ⟨_, _⟩
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
    congr 1
    funext _
    simp only [divide_digits_loop0, divide_digits_loop0.body, inner, Std.lift, Std.bind_ok]

theorem divide (denominator : Slice U8) (digits : Usize) (power : I128) (q : Uint256)
    (remainder : Slice U8) :
    Std.bind (divide_digits denominator digits ⟨0#i128, power, false⟩ q remainder)
        (fun p => ok (p.2, p.1)) =
      divideDigits denominator digits (power.val + 1).toNat 0 remainder q := by
  apply outer
  · simp [left]
  · exact fun _ => rfl

private abbrev Cursor := core.slice.iter.IterMut U8

private def Filled (a v : Slice U8) (i : ℕ) (back : Cursor → Cursor) : Prop :=
  v.val.length = a.val.length ∧
  v.val.drop i = a.val.drop i ∧
  ∀ z : Cursor, z.slice.val.length = a.val.length →
    (back z).slice.val = v.val.take i ++ z.slice.val.drop i

private def update (i : ℕ) (x : U8) (z : Cursor) : Cursor :=
  { z with slice := z.slice.setAtNat i x }

private theorem advance (a v : Slice U8) (i : Usize) (back : Cursor → Cursor) (x : U8)
    (hi : i.val < a.val.length) (h : Filled a v i.val back) :
    Filled a (v.set i x) (i.val + 1) (fun z => back (update i.val x z)) := by
  have hv : i.val < v.val.length := by rw [h.1]; exact hi
  unfold Filled
  simp only [Slice.set_val_eq, List.length_set]
  refine ⟨h.1, ?_, ?_⟩
  · rw [List.drop_set_of_lt (by omega)]
    simpa only [List.drop_drop] using congrArg (List.drop 1) h.2.1
  intro z hz
  have hz' : i.val < z.slice.val.length := by omega
  rw [h.2.2 _ (by simp [update, Slice.setAtNat, hz])]
  simp only [update, Slice.setAtNat, Slice.from_val]
  rw [List.take_succ_eq_append_getElem (by simp [hv]), List.getElem_set_self,
    List.take_set, List.set_eq_of_length_le (show (v.val.take i.val).length ≤ i.val by simp), List.drop_set,
    ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.drop_eq_getElem_cons hz']
  simp only [List.set_cons_zero, List.append_assoc, List.singleton_append]


private theorem walk (a : Slice U8) (i : Usize) (v : Slice U8) (back : Cursor → Cursor)
    (carry : U8) (n : ℕ) (count : a.val.length = i.val + n) (filled : Filled a v i.val back) :
    Std.bind (double_digits_loop ⟨a,i.val⟩ back carry) (fun p => ok p.2.slice) =
      doubleDigits n i v carry := by
  induction n generalizing i v back carry with
  | zero =>
    have stop : ¬ i.val < a.len.val := by simpa using count.le
    rw [double_digits_loop, loop.eq_1, doubleDigits]
    simp only [double_digits_loop.body, Std.uncurry_apply_pair, core.slice.iter.IteratorIterMut.next,
      stop, ↓reduceDIte, Std.bind_ok, Result.ok.injEq]
    apply Slice.ext
    rw [filled.2.2 _ rfl, ← filled.2.1, List.take_append_drop]
  | succ n ih =>
    have ha : i.val < a.val.length := by omega
    have hv : i.val < v.val.length := by rw [filled.1]; exact ha
    have current := filled.2.1
    rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hv, List.cons.injEq] at current
    obtain ⟨x, read, same⟩ := checked (Slice.index_usize_spec v i hv)
    have hx : x = a.val[i.val] := same.trans current.1
    obtain ⟨j, step1, inc⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) (by
      rw [show (1#usize).val = 1 by rfl]
      exact Nat.le_trans ha (Slice.length_ineq a)))
    have jv : j.val = i.val + 1 := inc
    have put (d : U8) : Slice.update v i d = .ok (v.set i d) := by
      obtain ⟨s, run, rfl⟩ := checked (Slice.update_spec v i d hv)
      exact run
    have next : core.slice.iter.IteratorIterMut.next (⟨a,i.val⟩ : Cursor) =
        .ok (some a.val[i.val], ⟨a,i.val+1⟩, fun it y => match y with
          | none => it
          | some d => update i.val d it) := by
      simp [core.slice.iter.IteratorIterMut.next, ha, update]
      refine ⟨rfl, ?_⟩
      funext it y
      cases y <;> rfl
    rw [double_digits_loop, loop.eq_1, doubleDigits]
    simp only [double_digits_loop.body, Std.uncurry_apply_pair, next,
      Std.bind_ok, Std.bind_assoc, read, hx, put, step1]
    iterate 4
      congr 1
      funext _
    rename_i _ _ low high
    have good := advance a v i back low ha filled
    rw [← jv] at good
    have doneStep := ih j _ _ high (by omega) good
    rw [jv] at doneStep
    simpa only [double_digits_loop, double_digits_loop.body, Std.uncurry_apply_pair,
      Std.bind_ok, Std.bind_assoc] using doneStep

theorem double (remainder : Slice U8) :
    Std.bind (double_digits ⟨remainder, 0⟩ 0#u8) (fun p => ok p.2.slice) =
      doubleDigits remainder.val.length 0#usize remainder 0#u8 := by
  have filled : Filled remainder remainder 0 (fun z => z) :=
    ⟨rfl, rfl, fun z _ => by simp⟩
  exact walk remainder 0#usize remainder (fun z => z) 0#u8 _ (by simp) filled

open PowerStage.feelite_decnum.rounded_power (Bound)

theorem endpoint (b : Bound) (scale : I32) (limit : Uint256) (rem : Slice U8) :
    reciprocal_endpoint b scale limit rem = reciprocalModel b scale limit rem := by
  have zero : PowerStage.feelite_decnum.rounded_power.ZERO = feelite_decnum.rounded_power.ZERO := by
    unfold PowerStage.feelite_decnum.rounded_power.ZERO feelite_decnum.rounded_power.ZERO
    rfl
  simp only [reciprocal_endpoint, reciprocalModel, Std.lift, Std.bind_ok, zero]
  congr 1
  funext power
  apply bind_success
  intro next increment
  simp only [increment, Std.bind_ok]
  split
  · rfl
  iterate 2
    congr 1
    funext _
  split
  · rfl
  iterate 3
    congr 1
    funext _
  rename_i p
  rcases p with ⟨window,back⟩
  simp only [Std.uncurry_apply_pair, core.ops.range.RangeInclusive.new, Std.bind_ok, ← divide,
    Std.bind_assoc]
  congr 1
  funext cleared
  congr 1
  funext ⟨q, rest⟩
  simp only [Std.uncurry_apply_pair]
  congr 1
  funext order
  split
  · rfl
  simp only [core.slice.Slice.iter_mut, Std.bind_ok, Std.uncurry_apply_pair, ← double, Std.bind_assoc]
  congr 1
  funext ⟨carry, doubled⟩
  simp only [Std.uncurry_apply_pair]
  iterate 5
    congr 1
    funext _
  split <;> simp only [RoundedPowerWords.one, Std.bind_ok, Std.bind_assoc]
  congr 1
  funext ⟨sum, carry1⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

open RoundedPowerStageBoundDigits (AnyFor extractedAny)

theorem control (test : AnyFor extractedAny) : RoundedPowerComposition.Control :=
  PowerAssign.control test (fun b _ _ scale limit rem _ rem' _ _ _ _ _ _ h =>
    ⟨rem', (endpoint b scale limit rem).trans h, rfl⟩)

end Feelite.PowerReciprocal

#print axioms Feelite.PowerReciprocal.inner
#print axioms Feelite.PowerReciprocal.divide
#print axioms Feelite.PowerReciprocal.double
#print axioms Feelite.PowerReciprocal.endpoint
#print axioms Feelite.PowerReciprocal.control
