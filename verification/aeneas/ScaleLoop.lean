import ScaleBase

namespace Feelite.NumberScale
open Aeneas Aeneas.Std Result ControlFlow Error
open feelite.feelite_decnum
open NumberMultiply (IntrinsicContract)

theorem ok_of_spec {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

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

theorem scale_words_full (hmul : IntrinsicContract)
    (hfirst : FirstMutContract) (s : Slice U64) (hs : s.length = 4)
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
      obtain ⟨factor, hf, hfactor⟩ := small_power10_exact k (hkEq.trans_le hk64le)
      obtain ⟨carry, out, hr, hout, hproduct⟩ := NumberMultiply.multiply_add_correct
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

#print axioms ok_of_spec
#print axioms split_full
#print axioms zero_iff_val_zero
#print axioms cap_chunk_le_total
#print axioms scale_words_full

end Feelite.NumberScale
