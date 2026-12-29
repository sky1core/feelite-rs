import DivisionNormalize

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum feelite_decnum.fixed_division

private theorem words_set_balance (xs : List U64) (i : Nat) (hi : i < xs.length) (word : U64) :
    wordsValue (xs.set i word) + xs[i].val * radix ^ i =
      wordsValue xs + word.val * radix ^ i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have he := congrArg (fun n : Nat => a.val + n * radix) (ih i hi')
      simp only [List.set_cons_succ, List.getElem_cons_succ, words_cons, pow_succ]
      simpa only [add_mul, mul_assoc, add_assoc, Nat.mul_comm radix (wordsValue (xs.set i word)),
        Nat.mul_comm radix (wordsValue xs)] using he

private theorem word_increment (word : U64) :
    let result := core.num.U64.overflowing_add word 1#u64
    result.1.val + (if result.2 then radix else 0) = word.val + 1 := by
  have he := core.num.U64.overflowing_add_eq word 1#u64
  dsimp only at he ⊢
  split at he <;> obtain ⟨hv, hb⟩ := he
  · rw [hb, ite_eq_left rfl]
    simpa only [show UScalar.size .U64 = radix by simp [U64.size, U64.numBits, radix], show (1#u64).val = 1 by rfl] using hv
  · rw [hb, ite_eq_right (by decide), Nat.add_zero]
    exact hv

private abbrev Iter := core.slice.iter.IterMut U64
private abbrev IncrementState := Iter × (Iter → Iter)

theorem increment_slice_correct (s : Slice U64) :
    ∃ carry out, radix_carry.add_one s = .ok (carry, out) ∧
      out.val.length = s.val.length ∧
      wordsValue out.val + (if carry then radix ^ s.val.length else 0) = wordsValue s.val + 1 := by
  let inv (st : IncrementState) : Prop :=
    let (it, back) := st
    it.slice = s ∧ it.i ≤ s.length ∧
    ∀ tail : Iter, tail.slice.length = s.length →
      (∀ j : Nat, j < it.i → tail.slice.val[j]! = s.val[j]!) →
      (back tail).slice.length = s.length ∧
      wordsValue (back tail).slice.val + radix ^ it.i = wordsValue tail.slice.val + 1
  let post (res : Bool × Iter) : Prop :=
    res.2.slice.val.length = s.val.length ∧ wordsValue res.2.slice.val +
      (if res.1 then radix ^ s.val.length else 0) = wordsValue s.val + 1
  have run : radix_carry.add_one_loop ⟨s, 0⟩ id ⦃ post ⦄ := by
    unfold radix_carry.add_one_loop
    apply loop.spec_decr_nat (fun st : IncrementState => s.length - st.1.i) inv post
    · rintro ⟨it, back⟩ ⟨hsl, hle, hb⟩
      unfold radix_carry.add_one_loop.body
      apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
      rintro ⟨o, it', update⟩ ⟨hs', hr, hcase⟩
      have hs' : it'.slice = s := hs'.trans hsl
      cases o with
      | none =>
        have hend : it.i = s.length := by rw [hsl] at hcase; omega
        obtain ⟨hout, hv⟩ := hb it' (by rw [hs']) (by simp [hs'])
        change (ok (done (true, back (update it' none))) : Result (ControlFlow IncrementState _)) ⦃ _ ⦄
        rw [WP.spec_ok]
        change post (true, back (update it' none))
        rw [hr]
        change (back it').slice.val.length = s.val.length ∧
          wordsValue (back it').slice.val + radix ^ s.val.length = wordsValue s.val + 1
        rw [hs', hend] at hv
        exact ⟨hout, hv⟩
      | some word =>
        obtain ⟨hlt, hw, hi, hupd⟩ := hcase
        have hlt' : it.i < s.length := by simpa only [hsl] using hlt
        let out := core.num.U64.overflowing_add word 1#u64
        have arith : out.1.val + (if out.2 then radix else 0) = word.val + 1 :=
          word_increment word
        let u (tail : Iter) : Iter := {tail with slice := tail.slice.setAtNat it.i out.1}
        have huLen (tail : Iter) (h : tail.slice.length = s.length) : (u tail).slice.length = s.length := by
          simp [u, h]
        have huLower (tail : Iter) (h : tail.slice.length = s.length) (j : Nat) (hj : j < it.i) :
            (u tail).slice.val[j]! = tail.slice.val[j]! := by
          have h := Slice.getElem!_Nat_setAtNat tail.slice it.i j out.1 (by rwa [h])
          simpa [u, show j ≠ it.i by omega] using h
        have huValue (tail : Iter) (h : tail.slice.length = s.length)
            (hword : tail.slice.val[it.i]! = word) :
            wordsValue (u tail).slice.val + word.val * radix ^ it.i =
              wordsValue tail.slice.val + out.1.val * radix ^ it.i := by
          have hidx : it.i < tail.slice.val.length := by rwa [show tail.slice.val.length = tail.slice.length from rfl, h]
          rw [getElem!_pos tail.slice.val it.i hidx] at hword
          have hv := words_set_balance tail.slice.val it.i hidx out.1
          rw [hword] at hv
          simpa [u, Slice.setAtNat] using hv
        simp only [Std.lift, Std.bind_ok]
        change (if out.2 then ok (cont (it', fun tail => back (update tail (some out.1))))
          else ok (done (false, back (update it' (some out.1))))) ⦃ _ ⦄
        by_cases hc : out.2 = true
        · simp only [hc, ite_true, WP.spec_ok]
          change inv (it', fun tail => back (update tail (some out.1))) ∧
            s.length - it'.i < s.length - it.i
          refine ⟨⟨hs', by omega, ?_⟩, by omega⟩
          intro tail htail hprefix
          have hword : tail.slice.val[it.i]! = word := by
            rw [hprefix _ (by omega), hw, hsl]
          obtain ⟨hl, hv⟩ := hb (u tail) (huLen tail htail)
            (fun j hj => (huLower tail htail j hj).trans (hprefix j (by omega)))
          have hsum := huValue tail htail hword
          have he := congrArg (fun x : Nat => x * radix ^ it.i) arith
          simp only [hc, ite_true, add_mul] at he
          have hh : update tail (some out.1) = u tail := hupd _ _
          change (back (update tail (some out.1))).slice.length = s.length ∧
            wordsValue (back (update tail (some out.1))).slice.val + radix ^ it'.i =
              wordsValue tail.slice.val + 1
          rw [hh]
          refine ⟨hl, ?_⟩
          rw [hi, pow_succ, Nat.mul_comm (radix ^ it.i)]
          omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have htail : it'.slice.length = s.length := by rw [hs']
          have hword : it'.slice.val[it.i]! = word := by rw [hs', hw, hsl]
          obtain ⟨hl, hv⟩ := hb (u it') (huLen _ htail)
            (fun j hj => (huLower it' htail j hj).trans (by rw [hs']))
          have hsum := huValue _ htail hword
          have he := congrArg (fun x : Nat => x * radix ^ it.i) arith
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, add_mul] at he
          have hh : update it' (some out.1) = u it' := hupd _ _
          rw [hh]
          change (back (u it')).slice.val.length = s.val.length ∧
            wordsValue (back (u it')).slice.val + 0 = wordsValue s.val + 1
          rw [hs'] at hsum
          exact ⟨hl, by omega⟩
    · refine ⟨rfl, Nat.zero_le _, ?_⟩
      intro tail hl _
      exact ⟨hl, rfl⟩
  obtain ⟨⟨carry, it⟩, hrun, hl, hv⟩ := checked run
  unfold radix_carry.add_one
  simp only [core.slice.Slice.iter_mut, Std.bind_ok]
  change ∃ carry out, Std.bind (radix_carry.add_one_loop ⟨s, 0⟩ id) _ = _ ∧ _
  rw [hrun, Std.bind_ok]
  exact ⟨carry, it.slice, rfl, hl, hv⟩

theorem increment_correct (_c : Contracts) (s : Slice U64) (hs : s.val.length = 4) :
    ∃ carry out, radix_carry.add_one s = .ok (carry, out) ∧
      out.val.length = 4 ∧
      wordsValue out.val + (if carry then capacity else 0) = wordsValue s.val + 1 := by
  simpa only [hs, show radix ^ 4 = capacity by rfl] using increment_slice_correct s

end Feelite.DivisionProof
