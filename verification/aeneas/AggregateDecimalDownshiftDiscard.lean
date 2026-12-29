import AggregateDecimalDownshiftPrefix
import AggregateDecimalDownshiftTail
import AggregateDecimalDownshiftRemainder

namespace Feelite.AggregateDecimalDownshift

open Aeneas Aeneas.Std Result
open AggregateDecimalDownshiftSpec
open DivisionCorePremises (wordsValue)
open DivisionProof (Trimmed checked)
open feelite_decnum

private abbrev State := Words × U128 × Usize × Bool

private def invariant (len n k : Nat) (s : State) : Prop :=
  Valid len n k s.1 s.2.1 s.2.2.1 s.2.2.2

private theorem bind_ok_wp {r : Result α} {x : α} {k : α → Result β}
    {P : β → Prop} (h : r = .ok x) (hk : k x ⦃ P ⦄) : Std.bind r k ⦃ P ⦄ := by
  rw [h, Std.bind_ok]
  exact hk

private theorem remainder_nonzero (r : U64) :
    (r != 0#u64) = decide (r.val ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq]
  exact not_congr (UScalar.eq_equiv r 0#u64)

private theorem loop_correct {W : Nat} (c : ContractsUpTo W W) (s : Words) (p : U128) (u : Usize)
    (width : s.val.length ≤ W)
    (hp : 1 ≤ p.val) (hu : Trimmed s.val u.val) :
    decimal_discard.discard_loop s p u false ⦃ fun st =>
      invariant s.val.length (wordsValue s.val) p.val st ∧
        (st.2.1.val ≤ 20 ∨ st.2.2.1.val = 0) ⦄ := by
  let inv := invariant s.val.length (wordsValue s.val) p.val
  unfold decimal_discard.discard_loop
  apply loop.spec_decr_nat (fun st : State => st.2.1.val) inv
  · rintro ⟨words, places, used, sticky⟩ h
    dsimp only [decimal_discard.discard_loop.body]
    by_cases h20 : 20#u128 < places
    · rw [ite_eq_left h20]
      by_cases hn : used = 0#usize
      · have htest : ¬(used != 0#usize) = true := by simp [hn]
        rw [ite_eq_right htest, WP.spec_ok]
        exact ⟨h, Or.inr (by simp [hn])⟩
      · obtain ⟨hlen, ht, lost⟩ := h
        have hp20 : 20 < places.val := h20
        have hup : 0 < used.val :=
          Nat.pos_of_ne_zero (fun he => hn ((UScalar.eq_equiv used 0#usize).2 he))
        obtain ⟨pre, back, d, r, q, u', hpre, hd, hdiv, hi, hu', hb, ht', heq, hr⟩ :=
          prefix_division_bounded c words
            (hlen.symm ▸ width) used ht hup 19#u32 (by decide) (by decide)
        have htest : (used != 0#usize) = true := by simpa using hn
        rw [ite_eq_left htest]
        apply bind_ok_wp hpre
        apply bind_ok_wp hd
        apply bind_ok_wp hdiv
        apply bind_ok_wp hi
        apply bind_ok_wp hu'
        apply WP.spec_bind (U128.sub_spec (x := places) (y := 19#u128) (show 19 ≤ places.val by omega))
        intro p' hp'
        apply (WP.spec_ok _).2
        change inv (back q, p', u', sticky || (r != 0#u64)) ∧ p'.val < places.val
        have he : p'.val = places.val - 19 := hp'.1
        rw [remainder_nonzero]
        refine ⟨⟨hb.trans hlen, ht', ?_⟩, by omega⟩
        exact advance (p := places.val) (digits := 19) (next := p'.val) lost
          (by omega) (by omega) heq hr
    · rw [ite_eq_right h20, WP.spec_ok]
      exact ⟨h, Or.inl (Nat.le_of_not_gt h20)⟩
  · refine ⟨rfl, hu, hp, 0, 0, Nat.zero_add _, fun _ => rfl, ?_, by decide, rfl⟩
    simp

private theorem run_discard {W : Nat} (c : ContractsUpTo W W) (s : Words)
    (width : s.val.length ≤ W) (p : U128) (hp : 1 ≤ p.val) :
    decimal_discard.discard s p ⦃ fun (out, q) =>
      Output s.val.length (wordsValue s.val) p.val out q ⦄ := by
  obtain ⟨u, hu, ht⟩ := used_correct_bounded c s width
  unfold decimal_discard.discard
  rw [hu, Std.bind_ok]
  obtain ⟨⟨words, places, used, sticky⟩, hloop, hpst⟩ :=
    checked (loop_correct c s p u width hp ht)
  rw [hloop, Std.bind_ok]
  change Std.bind _ _ ⦃ _ ⦄
  let inv := invariant s.val.length (wordsValue s.val) p.val
  let post := fun st : State => inv st ∧ (st.2.1.val ≤ 19 ∨ st.2.2.1.val = 0)
  apply WP.spec_bind (Pₘ := post)
  · obtain ⟨h, hend⟩ := hpst
    by_cases h20 : places = 20#u128
    · rw [ite_eq_left h20]
      by_cases hn : used = 0#usize
      · have htest : ¬(used != 0#usize) = true := by simp [hn]
        rw [ite_eq_right htest, WP.spec_ok]
        exact ⟨h, Or.inr (by simp [hn])⟩
      · obtain ⟨hlen, trim, lost⟩ := h
        have htest : (used != 0#usize) = true := by simpa using hn
        rw [ite_eq_left htest]
        have hup : 0 < used.val := Nat.pos_of_ne_zero (fun h => hn ((UScalar.eq_equiv _ _).2 h))
        obtain ⟨pre, back, d, r, q, u', hpre, hd, hdiv, hi, hu', hb, htr, heq, hr⟩ :=
          prefix_division_bounded c words
            (hlen.symm ▸ width) used trim hup 18#u32 (by decide) (by decide)
        apply bind_ok_wp hpre
        apply bind_ok_wp hd
        apply bind_ok_wp hdiv
        apply bind_ok_wp hi
        apply bind_ok_wp hu'
        apply (WP.spec_ok _).2
        have he : places.val = 18 + 2 := congrArg UScalar.val h20
        rw [remainder_nonzero]
        exact ⟨⟨hb.trans hlen, htr, advance (next := 2) lost he (by decide) heq hr⟩,
          Or.inl (show 2 ≤ 19 by decide)⟩
    · rw [ite_eq_right h20, WP.spec_ok]
      have hv : places.val ≠ 20 := fun h => h20 ((UScalar.eq_equiv _ _).2 h)
      change places.val ≤ 20 ∨ used.val = 0 at hend
      exact ⟨h, show places.val ≤ 19 ∨ used.val = 0 by omega⟩
  · rintro ⟨w, a, v, b⟩ ⟨⟨hlen, trim, lost⟩, hend⟩
    change (if (v != 0#usize) = true then _ else _) ⦃ _ ⦄
    change a.val ≤ 19 ∨ v.val = 0 at hend
    change Trimmed w.val v.val at trim
    change Partial _ _ (wordsValue w.val) a.val b at lost
    by_cases hz : v = 0#usize
    · have he : ¬(v != 0#usize) = true := by simp [hz]
      rw [ite_eq_right he, WP.spec_ok]
      have hv : wordsValue w.val = 0 := by
        rw [← trim.value, hz]
        rfl
      refine ⟨hlen, trim, ?_⟩
      change Summary _ _ (wordsValue w.val) 0 b
      rw [hv] at lost ⊢
      exact exhausted lost
    · have he : (v != 0#usize) = true := by simpa using hz
      have hup : 0 < v.val := Nat.pos_of_ne_zero (fun h => hz ((UScalar.eq_equiv _ _).2 h))
      have hpp := lost.1
      have hne : a ≠ 0#u128 := fun h => Nat.ne_of_gt hpp (congrArg UScalar.val h)
      have hne0 : (a != 0#u128) = true := by simpa using hne
      rw [ite_eq_left he, ite_eq_left hne0]
      have hle : a.val ≤ 19 := hend.resolve_right hup.ne'
      let k := UScalar.cast .U32 a
      have hk : k.val = a.val := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        change a.val < 2^32
        omega
      obtain ⟨pre, back, d, r, q, u', hpre, hd, hdiv, hi, hu', hb, htr, heq, hr⟩ :=
        prefix_division_bounded c w
          (hlen.symm ▸ width) v trim hup k (by omega) (by omega)
      let j := core.num.U32.saturating_sub k 2#u32
      have hj : j.val = k.val - 2 := by
        change (max 0 (k.val - 2)) % 2 ^ 32 = k.val - 2
        rw [max_eq_right (Nat.zero_le _), Nat.mod_eq_of_lt]
        omega
      obtain ⟨split, hspl, hsplit⟩ := small_power10_correct j (by omega)
      have hspos : 0 < split.val := hsplit ▸ Nat.pow_pos (by decide)
      obtain ⟨i, m, leading, flag, hdivLast, hmulFactor, hmulLast, hflag, hv, hf⟩ :=
        last_remainder r split hspos k hr
      apply bind_ok_wp (show lift k = .ok k from rfl)
      apply bind_ok_wp hpre
      apply bind_ok_wp hd
      apply bind_ok_wp hdiv
      apply bind_ok_wp (show lift j = .ok j from rfl)
      apply bind_ok_wp hspl
      apply bind_ok_wp hi
      apply bind_ok_wp hu'
      apply bind_ok_wp hdivLast
      apply bind_ok_wp hmulFactor
      apply bind_ok_wp hmulLast
      apply bind_ok_wp hflag
      apply (WP.spec_ok _).2
      refine ⟨hb.trans hlen, htr, ?_⟩
      change Summary _ _ (wordsValue (back q).val) leading.val (b || decide (¬ flag = true))
      rw [hv, hf, hsplit, hj, hk]
      rw [hk] at heq hr
      exact finish_digits lost heq hr

theorem discard_bounded {W : Nat} (c : ContractsUpTo W W) (s : Words)
    (width : s.val.length ≤ W) (p : U128) (hp : 1 ≤ p.val) :
    ∃ out q, decimal_discard.discard s p = .ok (out, q) ∧
      Output s.val.length (wordsValue s.val) p.val out q := by
  obtain ⟨⟨out, q⟩, run, result⟩ := checked (run_discard c s width p hp)
  exact ⟨out, q, run, result⟩

theorem discard : DiscardStatement := by
  intro c s p hp
  exact discard_bounded (ContractsUpTo.of_full (W := Usize.max) c) s s.property p hp


end Feelite.AggregateDecimalDownshift
