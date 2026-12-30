import PowerPrefixMultiplyStore

namespace Feelite.PowerPrefixMultiply

open PowerPrefixMultiplySpec
open Aeneas Aeneas.Std Result ControlFlow
open feelite_decnum.rounded_power (multiply_prefix_loop0_loop0)

private abbrev InnerIter := core.ops.range.RangeInclusive Usize

private def unread (it : InnerIter) : Nat :=
  if it.exhausted then it.«end».val + 1 else it.start.val

private theorem sum_unread_step (f : Nat → Nat) {i j : Nat} (h : i < j) :
    (∑ p ∈ Finset.Ico i j, f p) = f i + ∑ p ∈ Finset.Ico (i + 1) j, f p := by
  have hi : i ∉ Finset.Ico (i + 1) j := by simp
  change i ∉ Finset.Ico (Order.succ i) j at hi
  rw [← Finset.insert_Ico_succ_left_eq_Ico h, Finset.sum_insert hi]
  rfl

theorem inner_correct {a b ring : Digits} (h : Inputs a b ring) : Inner a b := by
  intro k start stop carry hk hstart hstop hcarry
  have ha := h.left.1
  have hb := h.right.1
  have hs : start.val ≤ stop.val := by omega
  have hleft : stop.val < a.val.length := by omega
  have hkstop : stop.val ≤ k.val := by omega
  have hright : k.val - start.val < b.val.length := by omega
  have hcount : stop.val + 1 - start.val ≤ min a.val.length b.val.length := by omega
  let term (i : Nat) := digit a i * digit b (k.val - i)
  let remaining (it : InnerIter) := stop.val + 1 - unread it
  let target := carry.val + diagonal a b k.val
  let inv (s : InnerIter × U64) : Prop :=
    s.1.«end» = stop ∧ start.val ≤ s.1.start.val ∧ s.1.start.val ≤ stop.val ∧
    s.2.val + 81 * remaining s.1 ≤ U64.max ∧
    s.2.val + (∑ i ∈ Finset.Ico (unread s.1) (stop.val + 1), term i) = target
  apply result_ok
  unfold multiply_prefix_loop0_loop0
  apply loop.spec_decr_nat (fun s : InnerIter × U64 => remaining s.1) inv
  · rintro ⟨it, sum⟩ ⟨hEnd, hLo, hHi, hBound, hSum⟩
    dsimp only [Prod.fst, Prod.snd] at hEnd hLo hHi hBound hSum
    unfold multiply_prefix_loop0_loop0.body
    apply WP.spec_bind
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec it)
    rintro ⟨o, next⟩ hnext
    rw [WP.uncurry'_pair] at hnext
    have hEndVal : it.«end».val = stop.val := congrArg UScalar.val hEnd
    have hNotEmpty : ¬ it.«end».val < it.start.val := by omega
    by_cases hDone : it.exhausted = true
    · simp only [hDone, true_or, ↓reduceIte] at hnext
      obtain ⟨rfl, _⟩ := hnext
      change (ok (done sum) : Result (ControlFlow (InnerIter × U64) U64)) ⦃ _ ⦄
      rw [WP.spec_ok]
      change sum.val = target
      simpa only [unread, hDone, ↓reduceIte, hEnd,
        Finset.Ico_eq_empty_of_le (Nat.le_refl _), Finset.sum_empty, Nat.add_zero] using hSum
    · have hActive : unread it = it.start.val := by simp [unread, hDone]
      have hNext : o = some it.start ∧ next.«end» = stop ∧
          start.val ≤ next.start.val ∧ next.start.val ≤ stop.val ∧
          unread next = it.start.val + 1 := by
        have hLive : ¬ (it.exhausted = true ∨ it.«end».val < it.start.val) :=
          not_or.mpr ⟨hDone, hNotEmpty⟩
        rw [ite_eq_right hLive] at hnext
        by_cases hAdvance : it.start.val < it.«end».val
        · simp only [hAdvance, ↓reduceIte] at hnext
          obtain ⟨ho, hn, he, hex⟩ := hnext
          refine ⟨ho, he.trans hEnd, by omega, by omega, ?_⟩
          simp [unread, hex, hn]
        · simp only [hAdvance, ↓reduceIte] at hnext
          obtain ⟨ho, hn, he, hex⟩ := hnext
          refine ⟨ho, he.trans hEnd, by simpa only [hn] using hLo,
            by simpa only [hn] using hHi, ?_⟩
          have hLast : it.«end».val = it.start.val := by omega
          simp [unread, hex, he, hLast]
      obtain ⟨rfl, hEndNext, hLoNext, hHiNext, hUnreadNext⟩ := hNext
      have hi : it.start.val < a.val.length := by omega
      have hj : k.val - it.start.val < b.val.length := by omega
      have hki : it.start.val ≤ k.val := by omega
      apply WP.spec_bind (Slice.index_usize_spec a it.start hi)
      intro left hLeft
      simp only [lift, Std.bind_ok]
      apply WP.spec_bind (UScalar.sub_spec hki)
      rintro j ⟨hjVal, _⟩
      have hj' : j.val < b.val.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec b j hj')
      intro right hRight
      have hLeftVal : (core.convert.num.FromU64U8.from left).val =
          digit a it.start.val := by
        rw [core.convert.num.FromU64U8.from_val_eq, hLeft, digit, dite_eq_left hi]
      have hRightVal : (core.convert.num.FromU64U8.from right).val =
          digit b (k.val - it.start.val) := by
        rw [core.convert.num.FromU64U8.from_val_eq, hRight, ← hjVal, digit, dite_eq_left hj']
      have hTerm : term it.start.val ≤ 81 :=
        Nat.mul_le_mul (Nat.le_of_lt_succ (h.left.2.1 _))
          (Nat.le_of_lt_succ (h.right.2.1 _))
      have hRemaining : remaining it = remaining next + 1 := by
        simp only [remaining, hActive, hUnreadNext]
        omega
      rw [hRemaining] at hBound
      have hMul : (core.convert.num.FromU64U8.from left).val *
          (core.convert.num.FromU64U8.from right).val ≤ U64.max := by
        rw [hLeftVal, hRightVal]
        change term it.start.val ≤ U64.max
        omega
      apply WP.spec_bind (U64.mul_spec hMul)
      intro product hProduct
      rw [hLeftVal, hRightVal] at hProduct
      change product.val = term it.start.val at hProduct
      have hAdd : sum.val + product.val ≤ U64.max := by omega
      apply WP.spec_bind (U64.add_spec hAdd)
      intro sum' hSum'
      rw [WP.spec_ok]
      change inv (next, sum') ∧ remaining next < remaining it
      refine ⟨⟨hEndNext, hLoNext, hHiNext, ?_, ?_⟩, by omega⟩
      · change sum'.val + 81 * remaining next ≤ U64.max
        omega
      · change sum'.val + (∑ i ∈ Finset.Ico (unread next) (stop.val + 1), term i) = target
        rw [hActive, sum_unread_step term (show it.start.val < stop.val + 1 by omega)] at hSum
        rw [hUnreadNext, hSum', hProduct, Nat.add_assoc]
        exact hSum
  · refine ⟨rfl, Nat.le_refl _, hs, ?_, ?_⟩
    · change carry.val + 81 * (stop.val + 1 - start.val) ≤ U64.max
      have hMax := h.diagonal
      omega
    · change carry.val + (∑ i ∈ Finset.Ico start.val (stop.val + 1), term i) = target
      simp only [target, diagonal, hstart, hstop, term]

end Feelite.PowerPrefixMultiply
