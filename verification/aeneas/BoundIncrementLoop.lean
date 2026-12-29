import BoundIncrementFrames
import BoundIncrementDigits

namespace Feelite.BoundIncrementProof

open Aeneas Aeneas.Std Result ControlFlow
open PowerPrefixMultiplySpec BoundIncrementSpec BoundIncrementMath
open feelite_decnum.rounded_power

private abbrev Iter := core.slice.iter.IterMut U8
private abbrev LoopState := Iter × (Iter → Iter)

/-- The suspended mutable borrows overwrite exactly the visited prefix. -/
private def BackInv (s : Digits) (i : Nat) (back : Iter → Iter) : Prop :=
  ∀ tail : Iter, tail.slice.val.length = s.val.length →
    (back tail).slice.val.length = s.val.length ∧
    (∀ j, j < i → digit (back tail).slice j = 0) ∧
    (∀ j, i ≤ j → j < s.val.length →
      digit (back tail).slice j = digit tail.slice j)

private def Inv (s : Digits) (st : LoopState) : Prop :=
  st.1.slice = s ∧ st.1.i ≤ s.val.length ∧
  (∀ j, j < st.1.i → digit s j = 9) ∧ BackInv s st.1.i st.2

private theorem digits_ext (a b : Digits) (hlen : a.val.length = b.val.length)
    (hd : ∀ j, j < a.val.length → digit a j = digit b j) : a = b := by
  apply Slice.ext
  apply List.ext_getElem
  · exact hlen
  · intro j ha hb
    apply UScalar.eq_of_val_eq
    have hv := hd j ha
    simpa only [digit, dite_eq_left ha, dite_eq_left hb] using hv

private theorem back_carry (s : Digits) (it tail : Iter) (back : Iter → Iter)
    (h : Inv s (it, back)) (ht : tail.slice = s) :
    Carry s (back tail).slice it.i := by
  obtain ⟨hs, hi, h9, hb⟩ := h
  obtain ⟨hl, hz, hr⟩ := hb tail (by rw [ht])
  refine ⟨hl, hi, fun j hj => ⟨h9 j hj, hz j hj⟩, ?_⟩
  intro j hij hj
  rw [hr j hij hj, ht]

private theorem back_advance (s : Digits) (i : Nat) (back : Iter → Iter)
    (hi : i < s.val.length) (hb : BackInv s i back) :
    BackInv s (i + 1) (fun tail =>
      back { tail with slice := tail.slice.setAtNat i 0#u8 }) := by
  intro tail ht
  have hi' : i < tail.slice.val.length := by omega
  obtain ⟨hl, hz, hr⟩ := hb
    { tail with slice := tail.slice.setAtNat i 0#u8 } (by simpa using ht)
  refine ⟨hl, ?_, ?_⟩
  · intro j hj
    by_cases hji : j < i
    · exact hz j hji
    · have hji : j = i := by omega
      subst j
      rw [hr i le_rfl hi, digit_set tail.slice i 0#u8 hi' i]
      simp
  · intro j hj hj'
    rw [hr j (by omega) hj', digit_set tail.slice i 0#u8 hi' j]
    simp [show j ≠ i by omega]

private theorem back_write (s : Digits) (i : Nat) (back : Iter → Iter)
    (hi : i < s.val.length) (hb : BackInv s i back)
    (tail : Iter) (ht : tail.slice.val.length = s.val.length) (d : U8) :
    (back { tail with slice := tail.slice.setAtNat i d }).slice =
      (back tail).slice.setAtNat i d := by
  have hi' : i < tail.slice.val.length := by omega
  obtain ⟨hl, hz, hr⟩ := hb tail ht
  obtain ⟨hl', hz', hr'⟩ := hb
    { tail with slice := tail.slice.setAtNat i d } (by simpa using ht)
  apply digits_ext
  · simpa using hl'.trans hl.symm
  · intro j hj
    have hj' : j < s.val.length := by omega
    rw [digit_set (back tail).slice i d (by omega) j]
    by_cases hlow : j < i
    · rw [hz' j hlow, hz j hlow]
      simp [show j ≠ i by omega]
    · rw [hr' j (by omega) hj', digit_set tail.slice i d hi' j]
      by_cases heq : j = i
      · simp [heq]
      · simp only [heq, ite_false]
        exact (hr j (by omega) hj').symm

theorem increment_loop_correct (before : Bound) (h : Inputs before)
    (s : Digits) (hs : s = active before.digits before.len.val)
    (indexBack : Digits → Digits)
    (hindex : ∀ p, (indexBack p).val = before.digits.val.setSlice! 0 p.val) :
    Bound.increment_loop indexBack (fun it => it.slice) ⟨s, 0⟩ id before.len before.exp
      ⦃ res => Correct before { before with digits := res.1, exp := res.2 } ⦄ := by
  have hnpos := h.range.1
  have hnfit := h.range.2
  have hlen : s.val.length = before.len.val := by
    rw [hs]
    simp only [active, Slice.from_val, List.length_take,
      Nat.min_eq_left h.range.2]
  have hpos : Positive s := by simpa only [hs] using h.positive
  have hvalue : value s = coefficient before := by rw [hs]; rfl
  let post (res : Digits × I128) : Prop :=
    Correct before { before with digits := res.1, exp := res.2 }
  unfold Bound.increment_loop
  apply loop.spec_decr_nat (fun st : LoopState => s.val.length - st.1.i)
    (Inv s) post
  · rintro ⟨it, back⟩ hinv
    obtain ⟨hit, hle, h9, hb⟩ := hinv
    dsimp only at hit hle h9 hb
    unfold Bound.increment_loop.body
    apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
    rintro ⟨o, it', update⟩ ⟨hs', hnone, hcase⟩
    simp only [Std.uncurry]
    have hs' : it'.slice = s := hs'.trans hit
    have hc : Carry s (back it').slice it.i :=
      back_carry s it it' back ⟨hit, hle, h9, hb⟩ hs'
    have hclen : (back it').slice.val.length = s.val.length := hc.1
    cases o with
    | none =>
      dsimp only
      have hendle : s.val.length ≤ it.i := by
        simpa only [hit, Slice.length] using hcase.1
      have hend : it.i = s.val.length := by omega
      have hc' : Carry s (back it').slice s.val.length := by simpa [hend] using hc
      obtain ⟨hnorm, hnormval, hall⟩ := finish_all_nines hpos hc'
      have hover : before.exp.val < I128.max := by
        apply h.exponent
        simpa only [hvalue, hlen] using hall
      obtain ⟨e, he, hev⟩ := checked (I128.add_spec
        (x := before.exp) (y := 1#i128)
        (by scalar_tac)
        (by change before.exp.val + 1 ≤ I128.max; omega))
      obtain ⟨idx, hidx, hidxv, _⟩ := checked
        (Usize.sub_spec (x := before.len) (y := 1#usize)
          (by change 1 ≤ before.len.val; omega))
      change idx.val = before.len.val - 1 at hidxv
      have hidxlen : idx.val = s.val.length - 1 := by omega
      have hrest : (indexBack (back it').slice).val =
          (back it').slice.val ++ before.digits.val.drop before.len.val :=
        restore_val before.digits (back it').slice before.len.val indexBack
          h.range.2 (hclen.trans hlen) hindex
      have hrestlen : (indexBack (back it').slice).val.length =
          before.digits.val.length := by
        rw [hrest, List.length_append, List.length_drop, hclen, hlen]
        omega
      have hbound : idx.val < (indexBack (back it').slice).length := by
        change idx.val < (indexBack (back it').slice).val.length
        rw [hrestlen, hidxv]
        omega
      obtain ⟨out, hout, houtval⟩ := checked
        (Slice.update_spec (indexBack (back it').slice) idx 1#u8 hbound)
      have houtrest : out.val =
          ((back it').slice.setAtNat (s.val.length - 1) 1#u8).val ++
            before.digits.val.drop before.len.val := by
        rw [houtval]
        change ((indexBack (back it').slice).setAtNat idx.val 1#u8).val = _
        rw [hidxlen]
        exact set_restored_val _ _ _ _ _ hrest (by omega)
      have hcorrect : post (out, e) := by
        apply correct_of_prefix before h out
          ((back it').slice.setAtNat (s.val.length - 1) 1#u8) e
        · simpa using hclen.trans hlen
        · exact houtrest
        · exact hnorm
        · right
          refine ⟨?_, ?_, ?_⟩
          · simpa only [hvalue, hlen] using hall
          · simpa only [hlen] using hnormval
          · simpa using hev
      simp only [he, Std.bind_ok, hidx, hnone, hout, WP.spec_ok]
      exact hcorrect
    | some word =>
      dsimp only
      obtain ⟨hlt, hw, hi, hupd⟩ := hcase
      have hi' : it.i < s.val.length := by simpa only [hit] using hlt
      have hword : word.val = digit s it.i := by
        rw [hw, hit]
        exact (digit_get s it.i hi').symm
      have hcword : digit (back it').slice it.i = word.val := by
        rw [hc.2.2.2 it.i le_rfl hi', ← hword]
      by_cases hwlt : word < 9#u8
      · rw [ite_eq_left hwlt]
        have hwval : word.val < 9 := by simpa using hwlt
        obtain ⟨d, hd, hdv⟩ := checked (U8.add_spec (x := word) (y := 1#u8)
          (by change word.val + 1 ≤ U8.max; scalar_tac))
        change d.val = word.val + 1 at hdv
        have hdval : d.val = digit (back it').slice it.i + 1 := by
          simpa only [hcword] using hdv
        obtain ⟨hp, hv, hsmall⟩ := finish_digit hpos hc hi'
          (by rw [hcword]; exact hwval) d hdval
        have hwback : (back (update it' (some d))).slice =
            (back it').slice.setAtNat it.i d := by
          rw [hupd]
          exact back_write s it.i back hi' hb it' (by rw [hs']) d
        have hcorrect : post (indexBack ((back it').slice.setAtNat it.i d), before.exp) := by
          apply correct_of_prefix before h
            (indexBack ((back it').slice.setAtNat it.i d))
            ((back it').slice.setAtNat it.i d) before.exp
          · simpa using hclen.trans hlen
          · exact restore_val before.digits _ before.len.val indexBack h.range.2
              (by simpa using hclen.trans hlen) hindex
          · exact hp
          · left
            exact ⟨by simpa only [hvalue, hlen] using hsmall,
              by simpa only [hvalue] using hv, rfl⟩
        simp only [hd, Std.bind_ok, WP.spec_ok, hwback]
        exact hcorrect
      · rw [ite_eq_right hwlt, WP.spec_ok]
        change Inv s (it', fun tail => back (update tail (some 0#u8))) ∧
          s.val.length - it'.i < s.val.length - it.i
        dsimp only [Inv]
        have hword9 : digit s it.i = 9 := by
          have hbound := hpos.2.1 it.i
          have hnlt : ¬ word.val < 9 := by simpa using hwlt
          omega
        refine ⟨⟨hs', by omega, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases hjold : j < it.i
          · exact h9 j hjold
          · have hj : j = it.i := by omega
            simpa [hj] using hword9
        · simpa only [hupd, hi] using back_advance s it.i back hi' hb
  · dsimp only [Inv, BackInv]
    refine ⟨rfl, Nat.zero_le _, ?_, ?_⟩
    · intro j hj
      omega
    · intro tail ht
      refine ⟨ht, ?_, ?_⟩
      · intro j hj
        omega
      · intro j hj hj'
        rfl

end Feelite.BoundIncrementProof
