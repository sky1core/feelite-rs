import IntegerProjectionWords

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std Result ControlFlow Error
open feelite_decnum IntegerProjectionPremises ExactComparisonPremiseModels
open NumberMultiply (Iter radix)

private abbrev V := wordsValue
private abbrev cap : Nat := 2^256

private theorem first_mut_empty (h : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (s : Slice U64) (hs : s.val = []) :
    ∃ write, feelite_decnum.core.slice.Slice.first_mut s = .ok (none, write) ∧ write none = s := by
  obtain ⟨write, run, written⟩ := h s
  simp only [hs, List.head?_nil] at run written
  exact ⟨write, run, written⟩

private theorem V_bound (xs : List U64) (h : xs.length = 4) : V xs < cap := by
  simpa only [h, cap, radix, ← pow_mul] using words_bound xs

private theorem zero_array_value : V (Array.repeat 4#usize (0#u64)).val = 0 := by rfl

abbrev State := Iter × (Iter → Iter) × U64

def prefixValue (xs : List U64) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixValue xs n + xs[n]!.val * radix ^ n

def value (xs : List U64) : Nat := prefixValue xs xs.length

private def Inv (orig : Slice U64) (factor incoming : U64) (s : State) : Prop :=
  let (it, back, carry) := s
  it.slice = orig ∧ it.i ≤ orig.length ∧
  ∀ tail : Iter, tail.slice.length = orig.length →
    (back tail).slice.length = orig.length ∧
    prefixValue (back tail).slice.val it.i + carry.val * radix ^ it.i =
      prefixValue orig.val it.i * factor.val + incoming.val ∧
    ∀ j, it.i ≤ j → j < orig.length →
      (back tail).slice.val[j]! = tail.slice.val[j]!

private def Post (orig : Slice U64) (factor incoming : U64) (r : U64 × Iter) : Prop :=
  r.2.slice.length = orig.length ∧
  value r.2.slice.val + r.1.val * radix ^ orig.length =
    value orig.val * factor.val + incoming.val

private theorem carry_step {p q k a b l h f c x : Nat}
    (hp : p + c * k = q * f + x)
    (hl : l + h * b = a * f + c) :
    (p + l * k) + h * (k * b) = (q + a * k) * f + x := by
  calc
    _ = p + (l + h * b) * k := by ring
    _ = p + (a * f + c) * k := by rw [hl]
    _ = (p + c * k) + (a * k) * f := by ring
    _ = _ := by rw [hp]; ring

private theorem loop_correct (hmul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (orig : Slice U64) (factor incoming : U64) :
    radix_carry.multiply_add_loop ⟨orig, 0⟩ id factor incoming
      ⦃ Post orig factor incoming ⦄ := by
  unfold radix_carry.multiply_add_loop
  apply loop.spec_decr_nat (fun s : State => orig.length - s.1.i)
    (Inv orig factor incoming) (Post orig factor incoming)
  · rintro ⟨it, back, carry⟩ ⟨hsl, hle, hb⟩
    unfold radix_carry.multiply_add_loop.body
    apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
    rintro ⟨o, it1, next_back⟩ ⟨hs, hn, ho⟩
    simp only [uncurry]
    cases o with
    | none =>
      obtain ⟨hend, -⟩ := ho
      have iend : it.i = orig.length := by rw [hsl] at hend; omega
      obtain ⟨hlen, heq, -⟩ := hb it1 (congrArg Slice.length (hs.trans hsl))
      simp only [WP.spec_ok, hn, Post]
      exact ⟨hlen, by simpa [value, hlen, iend] using heq⟩
    | some word =>
      obtain ⟨hlt, hw, hi, hback⟩ := ho
      obtain ⟨low, high, hrun, harith⟩ := hmul word factor carry
      have hlt' : it.i < orig.length := by simpa only [hsl] using hlt
      dsimp only
      rw [hrun]
      simp only [Std.bind_ok]
      change (ok (.cont (it1, (fun im => back (next_back im (some low))), high)) : Result (ControlFlow State (U64 × Iter))) ⦃ _ ⦄
      simp only [WP.spec_ok, hback, Inv]
      refine ⟨⟨hs.trans hsl, by omega, ?_⟩, by omega⟩
      intro tail htail
      let upd : Iter := { tail with slice := tail.slice.setAtNat it.i low }
      have hupd : upd.slice.length = orig.length := by simp [upd, htail]
      obtain ⟨hlen, hp, hsame⟩ := hb upd hupd
      refine ⟨hlen, ?_, ?_⟩
      · have hslot : (back upd).slice.val[it.i]! = low := by
          rw [hsame _ (Nat.le_refl _) hlt']
          exact (by
            have := Slice.getElem!_Nat_setAtNat tail.slice it.i it.i low
              (by simpa only [htail] using hlt')
            simpa [upd] using this)
        rw [hi, prefixValue, prefixValue, hslot, pow_succ]
        rw [hsl] at hw
        rw [← hw]
        exact carry_step hp harith
      · intro j hj hjl
        rw [hsame j (by omega) hjl]
        have hne : j ≠ it.i := by omega
        have := Slice.getElem!_Nat_setAtNat tail.slice it.i j low
          (by simpa only [htail] using hlt')
        simpa [upd, hne] using this
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    intro tail htail
    exact ⟨htail, by simp [prefixValue], fun _ _ _ => rfl⟩

private theorem multiply_add_correct (hmul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (words : Slice U64) (factor incoming : U64) :
    ∃ carry out, radix_carry.multiply_add words factor incoming = .ok (carry, out) ∧
      out.length = words.length ∧
      value out.val + carry.val * (2 : Nat) ^ (64 * words.length) =
        value words.val * factor.val + incoming.val := by
  unfold radix_carry.multiply_add
  simp only [core.slice.Slice.iter_mut, Std.bind_ok]
  change ∃ carry out,
    (radix_carry.multiply_add_loop ⟨words, 0⟩ id factor incoming >>= fun (c, it) =>
      .ok (c, it.slice)) = .ok (carry, out) ∧ _
  have hl := loop_correct hmul words factor incoming
  cases he : radix_carry.multiply_add_loop ⟨words, 0⟩ id factor incoming with
  | ret r =>
    have hp : Post words factor incoming r := by
      rw [he] at hl
      simpa only [WP.spec_ok] using hl
    refine ⟨r.1, r.2.slice, ?_, hp.1, by simpa [radix, pow_mul] using hp.2⟩
    change Std.bind (.ok r) _ = _
    rw [Std.bind_ok]
  | vis _ _ => rw [he] at hl; simp only [WP.spec_vis] at hl
  | div => rw [he] at hl; simp only [WP.spec_div] at hl

private theorem four_value_agrees (xs : List U64) (h : xs.length = 4) :
    value xs = V xs := by
  obtain ⟨a,b,c,d,rfl⟩ := four_words xs h
  simp [value, prefixValue, radix, V, wordsValue]
  ring

private theorem split_full (s : Slice U64) (used : Usize) (hlen : s.length = used.val) :
    ∃ tail back, core.slice.Slice.split_at_mut s used = .ok ((s, tail), back) ∧
      tail.val = [] ∧ ∀ out : Slice U64, out.length = s.length → back (out, tail) = out := by
  have hle : used ≤ s.length := by scalar_tac
  obtain ⟨⟨⟨pre, tail⟩, back⟩, hrun, hpre, htail, htake, hdrop, hback⟩ :=
    ok_of_spec (core.slice.Slice.split_at_mut.spec s used hle)
  have heq : pre = s := Slice.ext _ _ (by simpa [← hlen] using htake)
  have ht : tail.val = [] := by simpa [← hlen] using hdrop
  subst pre
  refine ⟨tail, back, hrun, ht, fun out hout => Slice.ext _ _ ?_⟩
  have hp := hback out tail (hout.trans hlen) htail
  simpa [ht] using hp.1

theorem zero_iff_val_zero (word : U64) : word = 0#u64 ↔ word.val = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply UScalar.val_eq_imp
    exact h

private theorem cap_chunk_le_total (v k rest : Nat) :
    v * 10^k ≤ v * 10^k * 10^rest := by
  have h : 1 ≤ (10 : Nat)^rest := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (v * 10^k) h

abbrev ScaleState := Slice U64 × Usize × U64
abbrev ScaleResult := Usize × U64 × Slice U64

def ScaleInv (target : Nat) (s : ScaleState) : Prop :=
  s.1.length = 4 ∧ s.2.1.val = 4 ∧ V s.1.val * 10^s.2.2.val = target

def ScalePost (target : Nat) (out : ScaleResult) : Prop :=
  out.1.val = 4 ∧ out.2.2.length = 4 ∧
    (out.2.1 = 0#u64 → V out.2.2.val = target) ∧
    (out.2.1 ≠ 0#u64 → cap ≤ target)

private theorem scale_words_full (hmul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (hfirst : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) (s : Slice U64) (hs : s.length = 4)
    (n : U64) :
    decimal_limb.scale_words_loop s 4#usize n ⦃ ScalePost (V s.val * 10^n.val) ⦄ := by
  let target := V s.val * 10^n.val
  unfold decimal_limb.scale_words_loop
  apply loop.spec_decr_nat (fun s : ScaleState => s.2.2.val) (ScaleInv target) (ScalePost target)
  · rintro ⟨words, used, places⟩ ⟨hlen, hused, hinv⟩
    dsimp only at hlen hused hinv
    unfold decimal_limb.scale_words_loop.body
    simp only [bne_iff_ne]
    by_cases hp : places = 0#u64
    · rw [ite_eq_right (not_not_intro hp)]
      apply (WP.spec_ok _).2
      rw [hp] at hinv
      exact ⟨hused, hlen, fun _ => by simpa using hinv, fun h => (h rfl).elim⟩
    · rw [ite_eq_left hp]
      let k64 := core.cmp.impls.OrdU64.min places
        (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS)
      let k := UScalar.cast .U32 k64
      have hk64 : k64.val = min places.val 19 := by
        unfold k64 core.cmp.impls.OrdU64.min
        rw [decimal_limb.POWER10_CHUNK_DIGITS]
        change (if (19#u64) < places then (19#u64) else places).val = _
        by_cases hh : (19#u64) < places
        · rw [ite_eq_left hh, min_eq_right (by scalar_tac)]
          rfl
        · rw [ite_eq_right hh, min_eq_left (by scalar_tac)]
      have hk64le : k64.val ≤ 19 := by rw [hk64]; exact Nat.min_le_right _ _
      have hkEq : k.val = k64.val := by
        unfold k
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        change k64.val < 4294967296
        omega
      have hk_le : k.val ≤ places.val := by
        rw [hkEq, hk64]
        exact Nat.min_le_left _ _
      have hk_pos : 0 < k.val := by
        have hpval : 0 < places.val := by
          have h := mt (zero_iff_val_zero places).2 hp
          omega
        rw [hkEq, hk64]
        omega
      obtain ⟨tail, back, hsplit, hempty, hback⟩ :=
        split_full words used (hlen.trans hused.symm)
      obtain ⟨factor, hf, hfactor⟩ := small_power10_correct k (hkEq.trans_le hk64le)
      obtain ⟨carry, out, hr, hout, hproduct⟩ := multiply_add_correct
        hmul words factor 0#u64
      have hout4 : out.length = 4 := hout.trans hlen
      rw [four_value_agrees _ hout4, four_value_agrees _ hlen, hfactor] at hproduct
      have hprod : V out.val + carry.val * cap = V words.val * 10^k.val := by
        simpa [hlen, cap] using hproduct
      have hback' := hback out hout
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hsplw : core.slice.Slice.split_at_mut words used ⦃ r =>
          r = ((words, tail), back) ⦄ := by rw [hsplit, WP.spec_ok]
      apply WP.spec_bind hsplw
      rintro r rfl
      have hfw : decimal_limb.small_power10 k ⦃ r => r = factor ⦄ := by rw [hf, WP.spec_ok]
      apply WP.spec_bind hfw
      intro fv hfv
      subst fv
      have hmw : radix_carry.multiply_add words factor 0#u64 ⦃ r => r = (carry, out) ⦄ :=
        by rw [hr, WP.spec_ok]
      apply WP.spec_bind hmw
      intro res hres
      subst res
      change (if carry ≠ 0#u64 then _ else _) ⦃ _ ⦄
      by_cases hc : carry = 0#u64
      · rw [ite_eq_right (not_not_intro hc)]
        rw [hback']
        apply WP.spec_bind (U64.sub_spec (x := places)
          (y := core.convert.num.FromU64U32.from k) (by
            change (UScalar.cast .U64 k).val ≤ places.val
            rwa [U32.cast_U64_val_eq]))
        intro p hpval
        apply (WP.spec_ok _).2
        have hv : V out.val = V words.val * 10^k.val := by simpa [hc] using hprod
        have hs' : p.val = places.val - k.val := by
          have hh := hpval.1
          change p.val = places.val - (UScalar.cast .U64 k).val at hh
          rwa [U32.cast_U64_val_eq] at hh
        have hsum : k.val + p.val = places.val := by omega
        refine ⟨⟨hout4, hused, ?_⟩, by change p.val < places.val; omega⟩
        calc
          V out.val * 10^p.val = (V words.val * 10^k.val) * 10^p.val := by rw [hv]
          _ = V words.val * 10^(k.val + p.val) := by rw [Nat.pow_add, Nat.mul_assoc]
          _ = target := by rw [hsum]; exact hinv
      · obtain ⟨put, firstRun, putNone⟩ := first_mut_empty hfirst tail hempty
        rw [ite_eq_left hc, firstRun, Aeneas.Std.bind_ok]
        apply (WP.spec_ok _).2
        change ScalePost target (used, carry, back (out, put none))
        rw [putNone, hback']
        refine ⟨hused, hout4, fun h => (hc h).elim, fun _ => ?_⟩
        have hcpos : 1 ≤ carry.val := by
          have h := mt (zero_iff_val_zero carry).2 hc
          omega
        have hcarry : cap ≤ carry.val * cap := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right cap hcpos
        have hchunk : cap ≤ V words.val * 10^k.val := by
          rw [← hprod]
          exact Nat.le_trans hcarry (Nat.le_add_left _ _)
        have heq : k.val + (places.val - k.val) = places.val := by omega
        rw [← hinv, ← heq, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.le_trans hchunk (cap_chunk_le_total _ _ _)
  · exact ⟨hs, rfl, rfl⟩

noncomputable abbrev Scale := decimal_limb.Uint256.scale

private theorem large_shift_overflows (x shift : Nat) (hx : x ≠ 0) (hn : 77 < shift) :
    cap ≤ x * 10^shift := by
  have h : cap ≤ (10 : Nat)^78 := by decide
  have hp : (10 : Nat)^78 ≤ 10^shift := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 10^shift ≤ x * 10^shift := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (10^shift) (show 1 ≤ x by omega)
  exact h.trans (hp.trans hm)

theorem scale_correct (hmul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (hfirst : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) (x : Uint256) (n : U64) :
    ∃ (y : Uint256) (fits : Bool),
      Scale x n = .ok (y, fits) ∧
      (fits = true ↔ V x.val * 10^n.val < cap) ∧
      (fits = true → V y.val = V x.val * 10^n.val) ∧
      (fits = false → V y.val = 0) := by
  have hlen := (x : Array U64 4#usize).property
  let z : Uint256 := Array.repeat 4#usize 0#u64
  have hzv : V z.val = 0 := zero_array_value
  unfold Scale decimal_limb.Uint256.scale
  rw [is_zero_correct, coefficient_words, Aeneas.Std.bind_ok]
  by_cases hzero : V x.val = 0
  · simp only [hzero, decide_true, ite_true, Nat.zero_mul]
    exact ⟨x, true, rfl, by simp [cap], fun _ => hzero, by simp⟩
  simp only [hzero, decide_false, Bool.false_eq_true, ite_false]
  by_cases hn : n = 0#u64
  · subst n
    simp only [ite_true]
    refine ⟨x, true, rfl, ?_, ?_, by simp⟩
    · simp only [true_iff]
      change V x.val * 10^0 < cap
      simpa only [Nat.pow_zero, Nat.mul_one] using V_bound _ hlen
    · intro _
      change V x.val = V x.val * 10^0
      simp
  simp only [hn, ite_false, gt_iff_lt]
  rw [decimal_limb.MAX_POWER10_SHIFT]
  by_cases hbig : (77#u64) < n
  · rw [ite_eq_left hbig]
    have h := large_shift_overflows (V x.val) n.val hzero (by scalar_tac)
    exact ⟨z, false, rfl, by simp [Nat.not_lt.mpr h], by simp, fun _ => hzv⟩
  rw [ite_eq_right hbig]
  let s := Array.to_slice (x : Array U64 4#usize)
  have hsv : s.val = x.val := Array.val_to_slice _
  have hs : s.length = 4 := by
    change s.val.length = 4
    rw [hsv]
    exact hlen
  have hp := scale_words_full hmul hfirst s hs n
  obtain ⟨⟨used, carry, words⟩, hloop, _, hwords, hgood, hbad⟩ := ok_of_spec hp
  have hf : decimal_limb.scale_words s 4#usize n = .ok ((used, carry), words) := by
    unfold decimal_limb.scale_words
    rw [hloop, Aeneas.Std.bind_ok]
    rfl
  simp only [Array.to_slice_mut, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  change ∃ (y : Uint256) (fits : Bool),
    Aeneas.Std.bind (decimal_limb.scale_words s 4#usize n) (fun pair =>
      if pair.1.2 = 0#u64 then .ok (Array.from_slice x pair.2, true) else .ok (z, false)) =
      .ok (y, fits) ∧
    (fits = true ↔ V x.val * 10^n.val < cap) ∧
    (fits = true → V y.val = V x.val * 10^n.val) ∧
    (fits = false → V y.val = 0)
  rw [hf, Aeneas.Std.bind_ok]
  rw [hsv] at hgood hbad
  by_cases hc : carry = 0#u64
  · rw [ite_eq_left hc]
    let y := Array.from_slice (x : Array U64 4#usize) words
    have hy : y.val = words.val := Array.from_slice_val _ _ hwords
    refine ⟨y, true, rfl, ?_, ?_, by simp⟩
    · simp only [true_iff]
      rw [← hgood hc]
      exact V_bound _ hwords
    · intro _
      rw [hy]
      exact hgood hc
  · rw [ite_eq_right hc]
    have hh := hbad hc
    exact ⟨z, false, rfl, by simp [Nat.not_lt.mpr hh], by simp, fun _ => hzv⟩

end Feelite.IntegerProjectionProofs
