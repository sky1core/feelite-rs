import IntegerProjectionWords
import IntegerProjectionDecimalPowerTable

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std Result ControlFlow
open IntegerProjectionPremises IntegerProjectionSpec
open feelite_decnum
open NumberMultiply (radix)

private theorem bind_ok_wp {r : Result α} {x : α} {k : α → Result β}
    {P : β → Prop} (h : r = .ok x) (hk : k x ⦃ P ⦄) : Std.bind r k ⦃ P ⦄ := by
  rw [h, Std.bind_ok]
  exact hk

private theorem prefix_division (c : Contracts) (s : Slice U64) (u : Usize)
    (hmax : s.val.length ≤ 4) (hu : Trimmed s.val u.val) (hn : 0 < u.val)
    (k : U32) (hk : 1 ≤ k.val) (hk' : k.val ≤ 19) :
    ∃ (pre : Slice U64) (back : Slice U64 → Slice U64) (d r : U64) (q : Slice U64) (u' : Usize),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64) s
        ⟨u⟩ = .ok (pre, back) ∧
      decimal_limb.small_power10 k = .ok d ∧
      div_word.div_word_in_place pre d = .ok (r, q) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
        (back q) ⟨u⟩ = .ok q ∧
      payload.integer_words q = .ok u' ∧
      (back q).val.length = s.val.length ∧ Trimmed (back q).val u'.val ∧
      wordsValue s.val = wordsValue (back q).val * 10 ^ k.val + r.val ∧
      r.val < 10 ^ k.val := by
  have hle : u ≤ s.length := hu.1
  obtain ⟨⟨pre, back⟩, hpre, htake, hlen, hback⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨u⟩ s hle)
  have hp : pre.val.length = u.val := hlen
  obtain ⟨d, hd, hdval⟩ := small_power10_correct k hk'
  obtain ⟨r, q, hdiv, hq, harith, hr⟩ :=
    c.divWordHolds pre d (by omega) (by rw [hp]; exact hu.1.trans hmax) ⟨k.val, hk, hk', hdval⟩
  rw [hp] at hq
  obtain ⟨u', hu', htrim, _⟩ := integer_words_correct c q (hq.trans_le (hu.1.trans hmax))
  have htail : wordsValue (s.val.drop u.val) = 0 := by
    have hv := words_append (s.val.take u.val) (s.val.drop u.val)
    rw [List.take_append_drop, hu.2.1] at hv
    have hpos : 0 < radix ^ (s.val.take u.val).length := Nat.pow_pos (by decide)
    have hz : radix ^ (s.val.take u.val).length * wordsValue (s.val.drop u.val) = 0 := by omega
    exact (Nat.mul_eq_zero.mp hz).resolve_left hpos.ne'
  have hb : (back q).val = q.val ++ s.val.drop u.val := by
    rw [hback]
    have hm : min q.val.length (s.val.length - 0) = q.val.length :=
      Nat.min_eq_left (by simpa using hq.trans_le hu.1)
    rw [List.setSlice!, hm, List.take_length, Nat.zero_add, hq]
    rfl
  have hblen : (back q).val.length = s.val.length := by simp [hback, List.length_setSlice!]
  have hval : wordsValue (back q).val = wordsValue q.val := by
    rw [hb, words_append, htail, Nat.mul_zero, Nat.add_zero]
  obtain ⟨actual, hi, hactual, _⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨u⟩ (back q) (show u.val ≤ (back q).val.length by rwa [hblen]))
  have heq : actual = q := Slice.ext _ _ (by
    rw [hactual]
    change (back q).val.slice 0 u.val = q.val
    rw [hb, ← hq]
    simp [List.slice])
  subst actual
  refine ⟨pre, back, d, r, q, u', hpre, hd, hdiv, hi, hu', hblen, ?_, ?_, hdval ▸ hr⟩
  · refine ⟨hblen ▸ htrim.1.trans (hq.trans_le hu.1), ?_, ?_⟩
    · rw [hval, hb, List.take_append_of_le_length htrim.1]
      exact htrim.2.1
    · rw [hval]; exact htrim.2.2
  · rw [hval, ← hdval]
    change pre.val = s.val.slice 0 u.val at htake
    rwa [htake, show s.val.slice 0 u.val = s.val.take u.val by simp [List.slice],
      hu.2.1] at harith

private def Shift (n places q : Nat) (lost : Bool) : Prop :=
  ∃ r, n = q * 10 ^ places + r ∧ r < 10 ^ places ∧ lost = decide (r ≠ 0)

private theorem shift_zero (n : Nat) : Shift n 0 n false := ⟨0, by simp, by decide, rfl⟩

private theorem shift_empty (places : Nat) : Shift 0 places 0 false :=
  ⟨0, by simp, Nat.pow_pos (by decide), rfl⟩

private theorem Shift.compose {n a q b t : Nat} {lostA lostB : Bool}
    (ha : Shift n a q lostA) (hb : Shift q b t lostB) :
    Shift n (a + b) t (lostA || lostB) := by
  obtain ⟨r, hn, hr, rfl⟩ := ha
  obtain ⟨s, hq, hs, rfl⟩ := hb
  refine ⟨s * 10 ^ a + r, ?_, ?_, ?_⟩
  · rw [hn, hq, Nat.pow_add]
    ring
  · calc
      _ < s * 10^a + 10^a := Nat.add_lt_add_left hr _
      _ = (s + 1) * 10^a := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 10^b * 10^a := Nat.mul_le_mul_right _ hs
      _ = 10^(a + b) := by rw [Nat.pow_add, Nat.mul_comm]
  · simp [Nat.add_eq_zero_iff, Bool.or_comm]

private abbrev State := Slice U64 × U128 × Usize × Bool

private def DiscardInv (len n places : Nat) (s : State) : Prop :=
  let (words, p, u, b) := s
  words.val.length = len ∧ p.val ≤ places ∧ Trimmed words.val u.val ∧
    Shift n (places - p.val) (wordsValue words.val) b

private def DiscardPost (len n places : Nat) (s : State) : Prop :=
  DiscardInv len n places s ∧ (s.2.1.val ≤ 20 ∨ s.2.2.1.val = 0)

private theorem discard_loop_correct (c : Contracts) (s : Slice U64) (p : U128) (u : Usize)
    (hs : s.val.length ≤ 4) (hu : Trimmed s.val u.val) :
    decimal_discard.discard_loop s p u false
      ⦃ DiscardPost s.val.length (wordsValue s.val) p.val ⦄ := by
  let inv := DiscardInv s.val.length (wordsValue s.val) p.val
  let post := DiscardPost s.val.length (wordsValue s.val) p.val
  unfold decimal_discard.discard_loop
  apply loop.spec_decr_nat (fun st : State => st.2.1.val) inv post
  · rintro ⟨words, places, used, sticky⟩ h
    obtain ⟨hlen, hp, ht, hlost⟩ := h
    dsimp only [decimal_discard.discard_loop.body]
    by_cases h20 : 20#u128 < places
    · rw [ite_eq_left h20]
      by_cases hn : used = 0#usize
      · have htest : ¬(used != 0#usize) = true := by simp [hn]
        rw [ite_eq_right htest, WP.spec_ok]
        exact ⟨⟨hlen, hp, ht, hlost⟩, Or.inr (by simp [hn])⟩
      · have hp20 : 20 < places.val := h20
        have hup : 0 < used.val := Nat.pos_of_ne_zero (fun he => hn ((UScalar.eq_equiv used 0#usize).2 he))
        obtain ⟨pre, back, d, r, q, u', hpre, hd, hdiv, hi, hu', hb, ht', heq, hr⟩ :=
          prefix_division c words used (hlen.trans_le hs) ht hup 19#u32 (by decide) (by decide)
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
        have hsum : p.val - places.val + 19 = p.val - p'.val := by omega
        refine ⟨⟨hb.trans hlen, by omega, ht', ?_⟩, by omega⟩
        rw [← hsum]
        apply hlost.compose
        exact ⟨r.val, heq, hr, by
          apply Bool.eq_iff_iff.mpr
          simp only [bne_iff_ne, decide_eq_true_eq]
          exact not_congr (UScalar.eq_equiv r 0#u64)⟩
    · rw [ite_eq_right h20, WP.spec_ok]
      exact ⟨⟨hlen, hp, ht, hlost⟩, Or.inl (Nat.le_of_not_gt h20)⟩
  · exact ⟨rfl, le_rfl, hu, by simpa using shift_zero (wordsValue s.val)⟩

private theorem last_remainder (r split : U64) (h : 0 < split.val) (k : U32)
    (hr : r.val < 10 ^ k.val) :
    ∃ (i m leading : U64) (flag : Bool),
      (r / split : Result U64) = .ok i ∧
      (if k = 1#u32 then .ok 10#u64 else .ok 1#u64 : Result U64) = .ok m ∧
      (i * m : Result U64) = .ok leading ∧
      core.num.U64.is_multiple_of r split = .ok flag ∧
      (leading = 0#u64 ∧ flag = true ↔ r.val = 0) := by
  have hm : ∀ i : U64, i.val = r.val / split.val →
      ∀ m : U64, m = (if k = 1#u32 then 10#u64 else 1#u64) →
        i.val * m.val ≤ U64.max := by
    intro i hi m hm
    subst m
    split
    · rename_i hk
      subst k
      have hsmall : r.val < 10 := hr
      have hle : i.val ≤ r.val := hi ▸ Nat.div_le_self _ _
      have hi10 : i.val * 10 ≤ 18446744073709551615 := by omega
      scalar_tac
    · have := U64.le_max i
      scalar_tac
  obtain ⟨i, hi, hiv⟩ := UScalar.div_spec r h.ne'
  let m : U64 := if k = 1#u32 then 10#u64 else 1#u64
  obtain ⟨l, hl, hlv⟩ := ok_of_spec (U64.mul_spec (x := i) (y := m) (hm i hiv m rfl))
  obtain ⟨flag, hf, hfv⟩ := ok_of_spec (core.num.U64.is_multiple_of.spec r split)
  have mp : 0 < m.val := by unfold m; split <;> decide
  have hif : (if k = 1#u32 then .ok 10#u64 else .ok 1#u64 : Result U64) = .ok m := by
    unfold m; split <;> rfl
  refine ⟨i, m, l, flag, hi, hif, hl, hf, ?_⟩
  · rw [UScalar.eq_equiv, show (0#u64).val = 0 from rfl, hlv, Nat.mul_eq_zero,
      or_iff_left mp.ne', hiv, hfv]
    constructor
    · rintro ⟨hd, hr⟩
      have ha := Nat.mod_add_div r.val split.val
      simpa [hd, hr] using ha.symm
    · intro hz
      simp [hz]

private theorem discard_correct (c : Contracts) (s : Slice U64) (p : U128)
    (hs : s.val.length ≤ 4) :
    decimal_discard.discard s p ⦃ fun (d, out) =>
      out.val.length = s.val.length ∧
        Shift (wordsValue s.val) p.val (wordsValue out.val)
          ((d.leading_two != 0#u64) || d.sticky) ⦄ := by
  obtain ⟨u, hu, ht, _⟩ := integer_words_correct c s hs
  unfold decimal_discard.discard
  rw [hu, Std.bind_ok]
  obtain ⟨⟨words, places, used, sticky⟩, hloop, hpst⟩ :=
    ok_of_spec (discard_loop_correct c s p u hs ht)
  rw [hloop, Std.bind_ok]
  change Std.bind _ _ ⦃ _ ⦄
  let inv := DiscardInv s.val.length (wordsValue s.val) p.val
  let post := fun st : State => inv st ∧ (st.2.1.val ≤ 19 ∨ st.2.2.1.val = 0)
  apply WP.spec_bind (Pₘ := post)
  ·
    obtain ⟨⟨hlen, hp, htrim, hlost⟩, hend⟩ := hpst
    by_cases h20 : places = 20#u128
    · rw [ite_eq_left h20]
      by_cases hn : used = 0#usize
      · have htest : ¬(used != 0#usize) = true := by simp [hn]
        rw [ite_eq_right htest, WP.spec_ok]
        exact ⟨⟨hlen, hp, htrim, hlost⟩, Or.inr (by simp [hn])⟩
      · have htest : (used != 0#usize) = true := by simpa using hn
        rw [ite_eq_left htest]
        have hup : 0 < used.val := Nat.pos_of_ne_zero (fun h => hn ((UScalar.eq_equiv _ _).2 h))
        obtain ⟨pre, back, d, r, q, u', hpre, hd, hdiv, hi, hu', hb, htr, heq, hr⟩ :=
          prefix_division c words used (hlen.trans_le hs) htrim hup 18#u32 (by decide) (by decide)
        apply bind_ok_wp hpre
        apply bind_ok_wp hd
        apply bind_ok_wp hdiv
        apply bind_ok_wp hi
        apply bind_ok_wp hu'
        apply (WP.spec_ok _).2
        have hplace : places.val = 20 := congrArg UScalar.val h20
        have hsum : p.val - places.val + 18 = p.val - 2 := by omega
        have hshift := hlost.compose (show Shift (wordsValue words.val) 18
          (wordsValue (back q).val) (r != 0#u64) from
            ⟨r.val, heq, hr, by
          apply Bool.eq_iff_iff.mpr
          simp only [bne_iff_ne, decide_eq_true_eq]
          exact not_congr (UScalar.eq_equiv r 0#u64)⟩)
        rw [hsum] at hshift
        exact ⟨⟨hb.trans hlen, show 2 ≤ p.val by omega, htr, hshift⟩, Or.inl (show 2 ≤ 19 by decide)⟩
    · rw [ite_eq_right h20, WP.spec_ok]
      have hv : places.val ≠ 20 := fun h => h20 ((UScalar.eq_equiv _ _).2 h)
      change places.val ≤ 20 ∨ used.val = 0 at hend
      have hle : places.val ≤ 19 ∨ used.val = 0 := hend.imp_left (by omega)
      exact ⟨⟨hlen, hp, htrim, hlost⟩, hle⟩
  · rintro ⟨words', places', used', sticky'⟩ ⟨⟨hlen, hp, htrim, hlost⟩, hend⟩
    change (if (used' != 0#usize) = true then _ else _) ⦃ _ ⦄
    change places'.val ≤ 19 ∨ used'.val = 0 at hend
    by_cases hz : used' = 0#usize
    · have he : ¬(used' != 0#usize) = true := by simp [hz]
      rw [ite_eq_right he, WP.spec_ok]
      have hv : wordsValue words'.val = 0 := htrim.2.2.1 (by simp [hz])
      have hh : Shift (wordsValue words'.val) places'.val (wordsValue words'.val) false := by
        rw [hv]; exact shift_empty _
      have ht := hlost.compose hh
      rw [Nat.sub_add_cancel hp, Bool.or_false] at ht
      exact ⟨hlen, ht⟩
    · have he : (used' != 0#usize) = true := by simpa using hz
      rw [ite_eq_left he]
      by_cases h0 : places' = 0#u128
      · have he0 : ¬(places' != 0#u128) = true := by simp [h0]
        rw [ite_eq_right he0, WP.spec_ok]
        refine ⟨hlen, ?_⟩
        simpa [h0] using hlost
      · have hne0 : (places' != 0#u128) = true := by simpa using h0
        rw [ite_eq_left hne0]
        have hup : 0 < used'.val := Nat.pos_of_ne_zero (fun h => hz ((UScalar.eq_equiv _ _).2 h))
        have hpp : 0 < places'.val := Nat.pos_of_ne_zero (fun h => h0 ((UScalar.eq_equiv _ _).2 h))
        have hle : places'.val ≤ 19 := hend.resolve_right hup.ne'
        let k := UScalar.cast .U32 places'
        have hk : k.val = places'.val := by
          rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
          change places'.val < 2^32
          omega
        obtain ⟨pre, back, d, r, q, u', hpre, hd, hdiv, hi, hu', hb, _, heq, hr⟩ :=
          prefix_division c words' used' (hlen.trans_le hs) htrim hup k (by omega) (hk ▸ hle)
        let j := core.num.U32.saturating_sub k 2#u32
        have hj : j.val = k.val - 2 := by
          change (max 0 (k.val - 2)) % 2 ^ 32 = k.val - 2
          rw [max_eq_right (Nat.zero_le _), Nat.mod_eq_of_lt]
          omega
        obtain ⟨split, hspl, hsplit⟩ := small_power10_correct j (by omega)
        have hspos : 0 < split.val := hsplit ▸ Nat.pow_pos (by decide)
        obtain ⟨i, m, leading, flag, hdivLast, hmulFactor, hmulLast, hflag, hzlast⟩ := last_remainder r split hspos k hr
        have hbit : (leading != 0#u64 || !flag) = decide (r.val ≠ 0) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq]
          cases flag
          · simp at hzlast ⊢
            exact hzlast
          · simp at hzlast ⊢
            exact not_congr ((UScalar.eq_equiv leading 0#u64).symm.trans hzlast)
        apply bind_ok_wp (show lift k = .ok k from rfl)
        apply bind_ok_wp hpre
        apply bind_ok_wp hd
        apply bind_ok_wp hdiv
        apply bind_ok_wp (show lift j = .ok j from rfl)
        apply bind_ok_wp hspl
        apply bind_ok_wp hi
        apply bind_ok_wp hu'
        have hshift := hlost.compose (show Shift (wordsValue words'.val) k.val
          (wordsValue (back q).val) (decide (r.val ≠ 0)) from ⟨r.val, heq, hr, rfl⟩)
        rw [hk, Nat.sub_add_cancel hp, ← hbit] at hshift
        apply bind_ok_wp hdivLast
        apply bind_ok_wp hmulFactor
        apply bind_ok_wp hmulLast
        apply bind_ok_wp hflag
        apply (WP.spec_ok _).2
        refine ⟨hb.trans hlen, ?_⟩
        have hnot : decide (¬ flag = true) = !flag := by cases flag <;> rfl
        simpa only [hnot, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using hshift

theorem divide_exact_wide_correct (c : Contracts) (x : Uint256) (drop : U64) :
    ∃ o, Uint256.Insts.Feelite_decnumFixed_indexIntegerCoefficient.divide_exact x drop = .ok o ∧
      (o = none ↔ coefficientValue x % 10 ^ drop.val ≠ 0) ∧
      ∀ y, o = some y →
        y.low.val = (coefficientValue x / 10 ^ drop.val) % radix ∧
        (y.fits_word = true ↔ coefficientValue x / 10 ^ drop.val < radix) := by
  let s := Array.to_slice x
  let p := core.convert.num.FromU128U64.from drop
  have hp : p.val = drop.val := U64.cast_U128_val_eq drop
  have hsv : s.val = x.val := Array.val_to_slice _
  obtain ⟨⟨d, out⟩, hrun, hlen, hshift⟩ :=
    ok_of_spec (discard_correct c s p (by rw [hsv]; exact x.property.le))
  let q := Array.from_slice x out
  have hqv : q.val = out.val := Array.from_slice_val _ _ (by simpa [hsv] using hlen)
  let bit := (d.leading_two != 0#u64) || d.sticky
  have hbit : d.nonzero = .ok bit := by
    unfold bit decimal_discard.Discard.nonzero
    cases (d.leading_two != 0#u64) <;> rfl
  obtain ⟨r, he, hr, hflag⟩ := hshift
  rw [hp, hsv, ← coefficient_words, ← hqv, ← coefficient_words] at he
  rw [hp] at hr
  have hm : coefficientValue x % 10 ^ drop.val = r := by
    rw [he, Nat.mul_comm (coefficientValue q), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hquot : coefficientValue x / 10 ^ drop.val = coefficientValue q :=
    Nat.div_eq_of_lt_le
      (by rw [he]; exact Nat.le_add_right _ _)
      (by rw [he, Nat.succ_mul]; exact Nat.add_lt_add_left hr _)
  unfold Uint256.Insts.Feelite_decnumFixed_indexIntegerCoefficient.divide_exact
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change ∃ o, Std.bind (decimal_discard.discard s p) _ = .ok o ∧ _
  rw [hrun, Std.bind_ok, Std.uncurry_apply_pair, hbit, Std.bind_ok, hm, hquot]
  change bit = decide (r ≠ 0) at hflag
  by_cases hn : r = 0
  · have hb : bit = false := by simp [hflag, hn]
    simp only [hb, Bool.false_eq_true, ite_false]
    obtain ⟨low, a, b, high, hwords⟩ := four_words q.val q.property
    change ∃ o, (do
      let low ← Array.index_usize q 0#usize
      let h1 ← Array.index_usize q 1#usize
      let h2 ← Array.index_usize q 2#usize
      let h3 ← Array.index_usize q 3#usize
      pure (some ({ low, fits_word := decide (h1 ||| h2 ||| h3 = 0#u64) } :
        fixed_index.WholeMagnitude))) = .ok o ∧ _
    simp only [Array.index_usize, Array.getElem?_Usize_eq, hwords,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, bind_tc_ok, pure]
    refine ⟨_, rfl, by simp [hn], ?_⟩
    intro y hy
    cases hy
    have lowBound : low.val < radix := U64.lt_succ_max low
    have hqshape : coefficientValue q = low.val + radix * (a.val + radix * (b.val + radix * high.val)) := by
      rw [coefficient_words, hwords]
      rfl
    rw [hqshape]
    constructor
    · rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lowBound]
    · rw [decide_eq_true_eq, or_zero, or_zero]
      simp only [UScalar.eq_equiv]
      change ((a.val = 0 ∧ b.val = 0) ∧ high.val = 0) ↔
        low.val + 18446744073709551616 *
          (a.val + 18446744073709551616 * (b.val + 18446744073709551616 * high.val)) <
            18446744073709551616
      change low.val < 18446744073709551616 at lowBound
      omega
  · have hb : bit = true := by simp [hflag, hn]
    exact ⟨none, by simp [hb], by simp [hn], by simp⟩

private theorem coefficient_u128_correct (low high : U64) :
    ∃ out, decimal_limb.coefficient_u128 low high = .ok out ∧
      out.val = low.val + radix * high.val := by
  let hi := core.convert.num.FromU128U64.from high
  let lo := core.convert.num.FromU128U64.from low
  obtain ⟨shifted, run, value, _⟩ := ok_of_spec
    (U128.ShiftLeft_IScalar_spec hi 64#i32 (by decide) (by decide))
  have hv : hi.val = high.val := U64.cast_U128_val_eq high
  have lv : lo.val = low.val := U64.cast_U128_val_eq low
  have hbound : high.val < radix := U64.lt_succ_max high
  have lbound : low.val < radix := U64.lt_succ_max low
  change shifted.val = (hi.val <<< 64) % U128.size at value
  have fits : high.val <<< 64 < U128.size := by
    rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
    change high.val * 18446744073709551616 < 340282366920938463463374607431768211456
    change high.val < 18446744073709551616 at hbound
    omega
  rw [hv, Nat.mod_eq_of_lt fits] at value
  refine ⟨shifted ||| lo, ?_, ?_⟩
  · unfold decimal_limb.coefficient_u128
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (hi <<< 64#i32) _ = _
    rw [run, Std.bind_ok]
  · rw [UScalar.val_or, value, lv, ← Nat.shiftLeft_add_eq_or_of_lt lbound, Nat.shiftLeft_eq]
    change high.val * radix + low.val = low.val + radix * high.val
    ring

private theorem power10_u128_correct (places : U32) (bound : places.val ≤ 38) :
    ∃ divisor, decimal_limb.power10_u128 places = .ok divisor ∧ divisor.val = 10 ^ places.val := by
  obtain ⟨table, run, rows⟩ := Feelite.IntegerProjectionDecimalPowerTable.powers10_correct
  let i := UScalar.cast .Usize places
  have iVal : i.val = places.val := U32.cast_Usize_val_eq places
  obtain ⟨row, read, rowVal⟩ := ok_of_spec
    (Array.index_usize_spec table i (by
      change i.val < table.val.length
      rw [Array.length_eq]
      change i.val < 78
      rw [iVal]
      omega))
  obtain ⟨low, high, a, b, words⟩ := four_words row.val row.property
  obtain ⟨divisor, packed, value⟩ := coefficient_u128_correct low high
  refine ⟨divisor, ?_, ?_⟩
  · unfold decimal_limb.power10_u128
    rw [run, Std.bind_ok]
    simp only [Std.lift, Std.bind_ok]
    rw [read, Std.bind_ok]
    simpa only [Array.index_usize, Array.getElem?_Usize_eq, words,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok] using packed
  · have rowValue : wordsValue row.val = 10 ^ places.val := by
      rw [rowVal]
      simpa only [iVal] using rows i.val (by rw [iVal]; exact bound.trans_lt (by decide))
    have below : (10 : Nat) ^ places.val < radix ^ 2 :=
      (Nat.pow_le_pow_right (by decide) bound).trans_lt (by decide)
    rw [words] at rowValue
    change low.val + radix * (high.val + radix * (a.val + radix * b.val)) = _ at rowValue
    rw [value, ← rowValue]
    change low.val + 18446744073709551616 * high.val =
      low.val + 18446744073709551616 *
        (high.val + 18446744073709551616 * (a.val + 18446744073709551616 * b.val))
    change 10 ^ places.val < 340282366920938463463374607431768211456 at below
    change low.val + 18446744073709551616 *
      (high.val + 18446744073709551616 * (a.val + 18446744073709551616 * b.val)) = _ at rowValue
    omega

private theorem read_uint256_correct (s : Slice U64) (bound : s.val.length ≤ 4) :
    ∃ words, payload.read_uint256 s = .ok words ∧ coefficientValue words = wordsValue s.val := by
  let zero := Array.repeat 4#usize 0#u64
  let src := zero.to_slice
  have len : (Slice.len s).val ≤ src.length := by
    change s.length ≤ src.length
    simpa [src, zero, Slice.length, Array.val_to_slice, Array.repeat_val] using bound
  obtain ⟨⟨pre, back⟩, run, _, preLen, backVal⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨Slice.len s⟩ src len)
  obtain ⟨copied, copy, same⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 pre s preLen)
  subst copied
  let words := zero.from_slice (back s)
  refine ⟨words, ?_, ?_⟩
  · have index : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨Slice.len s⟩ =
        .ok (pre, zero.from_slice ∘ back) := by
      unfold core.array.Array.index_mut
      change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
        ⟨Slice.len s⟩ src) _ = _
      rw [run, Std.bind_ok]
      rfl
    unfold payload.read_uint256
    change Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨Slice.len s⟩) _ = _
    rw [index, Std.bind_ok]
    change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64 pre s) _ = _
    rw [copy, Std.bind_ok]
    rfl
  · have content := backVal s
    rw [show src.val = zero.val from Array.val_to_slice _, Array.repeat_val] at content
    have full : (back s).val.length = (4#usize).val := by
      rw [content, List.length_setSlice!]
      rfl
    have shape : words.val = s.val ++ List.replicate (4 - s.val.length) 0#u64 := by
      rw [Array.from_slice_val _ _ full, content, List.setSlice!]
      simp only [Nat.sub_zero, Nat.zero_add, List.take_zero, List.nil_append, List.length_replicate,
        show (4#usize).val = 4 from rfl, Nat.min_eq_left bound, List.take_length, List.drop_replicate]
    rw [coefficient_words, shape, words_append]
    have zeros : wordsValue (List.replicate (4 - s.val.length) 0#u64) = 0 :=
      words_zero _ |>.mpr fun w mem => (List.eq_of_mem_replicate mem)
    rw [zeros, Nat.mul_zero, Nat.add_zero]

private def FractionSplit (n : Nat) (drop : U64) (o : Option fixed_index.WholeMagnitude) : Prop :=
  (o = none ↔ n % 10 ^ drop.val ≠ 0) ∧
  ∀ y, o = some y → y.low.val = (n / 10 ^ drop.val) % radix ∧
    (y.fits_word = true ↔ n / 10 ^ drop.val < radix)

private theorem fraction_none {n : Nat} {drop : U64} (h : n % 10 ^ drop.val ≠ 0) :
    FractionSplit n drop none := ⟨by simp [h], by simp⟩

private theorem fraction_too_far {n width : Nat} {drop : U64}
    (hn : n ≠ 0) (h : n < (10 : Nat) ^ width) (hd : width ≤ drop.val) :
    FractionSplit n drop none :=
  fraction_none (by rw [Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hd))]; exact hn)

private theorem divide_exact_word_correct (word : U64) (drop : U64) (nonzero : word.val ≠ 0) :
    ∃ o, U64.Insts.Feelite_decnumFixed_indexIntegerCoefficient.divide_exact word drop = .ok o ∧
      FractionSplit word.val drop o := by
  unfold U64.Insts.Feelite_decnumFixed_indexIntegerCoefficient.divide_exact
  have fits : word.val < radix := U64.lt_succ_max word
  by_cases far : 19#u64 < drop
  · rw [ite_eq_left far]
    exact ⟨none, rfl, fraction_too_far nonzero (fits.trans (by decide : radix < 10^20)) (by
      change 19 < drop.val at far
      omega)⟩
  · rw [ite_eq_right far]
    let places := UScalar.cast .U32 drop
    have dp : drop.val ≤ 19 := by
      change ¬ 19 < drop.val at far
      omega
    have pv : places.val = drop.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by change drop.val < 2 ^ 32; omega)]
    obtain ⟨divisor, run, dv⟩ := small_power10_correct places (pv ▸ dp)
    rw [pv] at dv
    have pos : 0 < divisor.val := dv ▸ Nat.pow_pos (by decide)
    simp only [Std.lift, Std.bind_ok]
    rw [run, Std.bind_ok]
    have multiple : core.num.U64.is_multiple_of word divisor =
        .ok (word.val % 10 ^ drop.val == 0) := by
      simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, dv]
    rw [multiple, Std.bind_ok]
    by_cases exactDiv : word.val % 10 ^ drop.val = 0
    · simp only [exactDiv, beq_self_eq_true, ite_true]
      obtain ⟨q, div, qv⟩ := UScalar.div_spec word pos.ne'
      rw [dv] at qv
      rw [div, Std.bind_ok]
      have qFit : word.val / 10 ^ drop.val < radix := (Nat.div_le_self ..).trans_lt fits
      refine ⟨some ⟨q, true⟩, ?_, ?_⟩
      · change Result.ok (some (⟨q, decide (q = q)⟩ : fixed_index.WholeMagnitude)) = _
        simp
      · refine ⟨by simp [exactDiv], ?_⟩
        rintro y eq
        cases eq
        simp [qv, Nat.mod_eq_of_lt qFit, qFit]
    · simp only [beq_eq_false_iff_ne.mpr exactDiv, Bool.false_eq_true, ite_false]
      exact ⟨none, rfl, fraction_none exactDiv⟩

private theorem divide_exact_double_correct (word : U128) (drop : U64) (nonzero : word.val ≠ 0) :
    ∃ o, U128.Insts.Feelite_decnumFixed_indexIntegerCoefficient.divide_exact word drop = .ok o ∧
      FractionSplit word.val drop o := by
  unfold U128.Insts.Feelite_decnumFixed_indexIntegerCoefficient.divide_exact
  by_cases far : 38#u64 < drop
  · rw [ite_eq_left far]
    have size : word.val < 10^39 :=
      (U128.lt_succ_max word).trans (by decide : 2^128 < 10^39)
    exact ⟨none, rfl, fraction_too_far nonzero size (by
      change 38 < drop.val at far
      omega)⟩
  · rw [ite_eq_right far]
    let places := UScalar.cast .U32 drop
    have dp : drop.val ≤ 38 := by
      change ¬ 38 < drop.val at far
      omega
    have pv : places.val = drop.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by change drop.val < 2 ^ 32; omega)]
    obtain ⟨divisor, run, dv⟩ := power10_u128_correct places (pv ▸ dp)
    rw [pv] at dv
    have pos : 0 < divisor.val := dv ▸ Nat.pow_pos (by decide)
    simp only [Std.lift, Std.bind_ok]
    rw [run, Std.bind_ok]
    have multiple : core.num.U128.is_multiple_of word divisor =
        .ok (word.val % 10 ^ drop.val == 0) := by
      simp only [core.num.U128.is_multiple_of, UScalar.is_multiple_of, dv]
    rw [multiple, Std.bind_ok]
    by_cases exactDiv : word.val % 10 ^ drop.val = 0
    · simp only [exactDiv, beq_self_eq_true, ite_true]
      obtain ⟨q, div, qv⟩ := UScalar.div_spec word pos.ne'
      rw [dv] at qv
      rw [div, Std.bind_ok]
      let low := UScalar.cast .U64 q
      let wide := core.convert.num.FromU128U64.from low
      have lv : low.val = q.val % radix := UScalar.cast_val_eq .U64 q
      have wv : wide.val = low.val := U64.cast_U128_val_eq low
      refine ⟨some ⟨low, decide (q = wide)⟩, rfl, ?_⟩
      refine ⟨by simp [exactDiv], ?_⟩
      rintro y eq
      cases eq
      refine ⟨lv.trans (by rw [qv]), ?_⟩
      rw [decide_eq_true_eq, UScalar.eq_equiv, wv, lv, qv]
      exact ⟨fun h => h ▸ Nat.mod_lt _ (by decide : 0 < radix),
        fun h => (Nat.mod_eq_of_lt h).symm⟩
    · simp only [beq_eq_false_iff_ne.mpr exactDiv, Bool.false_eq_true, ite_false]
      exact ⟨none, rfl, fraction_none exactDiv⟩

theorem strip_fraction_correct (c : Contracts) (s : Slice U64) (drop : U64)
    (bound : s.val.length ≤ 4) (nonzero : wordsValue s.val ≠ 0) :
    ∃ o, fixed_index.strip_fraction s drop = .ok o ∧ FractionSplit (wordsValue s.val) drop o := by
  unfold fixed_index.strip_fraction
  rw [decimal_limb.MAX_POWER10_SHIFT]
  by_cases far : 77#u64 < drop
  · rw [ite_eq_left far]
    have cap : wordsValue s.val < radix ^ 4 :=
      (words_bound s.val).trans_le (Nat.pow_le_pow_right (by decide) bound)
    refine ⟨none, rfl, fraction_too_far nonzero (cap.trans (by decide : radix^4 < 10^78)) ?_⟩
    change 77 < drop.val at far
    omega
  · rw [ite_eq_right far]
    dsimp only
    by_cases one : (Slice.len s).val = 1
    · have shape : ∃ w, s.val = [w] := by
        change s.val.length = 1 at one
        generalize s.val = xs at one ⊢
        obtain _ | ⟨w, _ | ⟨z, zs⟩⟩ := xs <;> simp_all
      obtain ⟨w, hw⟩ := shape
      have index : Slice.index_usize s 0#usize = .ok w := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hw,
          show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
      have value : wordsValue s.val = w.val := by simp [hw, wordsValue]
      rw [value] at nonzero ⊢
      rw [one, index, Std.bind_ok]
      exact divide_exact_word_correct w drop nonzero
    · by_cases two : (Slice.len s).val = 2
      · have shape : ∃ a b, s.val = [a, b] := by
          change s.val.length = 2 at two
          generalize s.val = xs at two ⊢
          obtain _ | ⟨a, _ | ⟨b, _ | ⟨z, zs⟩⟩⟩ := xs <;> simp_all
        obtain ⟨low, high, hw⟩ := shape
        obtain ⟨word, run, value⟩ := coefficient_u128_correct low high
        have read : payload.read_u128 s = .ok word := by
          have notOne : Slice.len s ≠ 1#usize := fun eq => one (congrArg UScalar.val eq)
          unfold payload.read_u128
          rw [ite_eq_right notOne]
          simpa only [Slice.index_usize, Slice.getElem?_Usize_eq, hw,
            show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok] using run
        have exactValue : word.val = wordsValue s.val := by
          rw [value, hw]
          simp [wordsValue]
        rw [← exactValue] at nonzero ⊢
        rw [two, read, Std.bind_ok]
        exact divide_exact_double_correct word drop nonzero
      · obtain ⟨words, load, value⟩ := read_uint256_correct s bound
        have bounded : (Slice.len s).val ≤ 4 := bound
        generalize (Slice.len s).val = size at one two bounded ⊢
        interval_cases size <;> try contradiction
        all_goals
          rw [load, Std.bind_ok, ← value]
          exact divide_exact_wide_correct c words drop

end Feelite.IntegerProjectionProofs
