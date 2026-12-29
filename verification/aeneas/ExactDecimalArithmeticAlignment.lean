import ExactDecimalArithmeticCarry

namespace Feelite.ExactDecimalArithmeticProof
open Aeneas Aeneas.Std Result ControlFlow
open ExactDecimalArithmeticSpec ExactDecimalArithmeticPremises
open feelite_decnum
open fixed_exact.normalized
open feelite_decnum.ArrayU648.Insts
  (Feelite_decnumFixed_exactNormalizedWorkspace.from_words
   Feelite_decnumFixed_exactNormalizedWorkspace.scale)

private abbrev ScaleState := Slice U64 × Usize × U64
private abbrev ScaleResult := Usize × U64 × Slice U64

private def ScaleInvariant (total : Nat) (s : ScaleState) : Prop :=
  s.1.val.length = 8 ∧ s.2.1.val ≤ 8 ∧
  wordsValue (s.1.val.drop s.2.1.val) = 0 ∧
  wordsValue s.1.val * 10^s.2.2.val = total

private def ScalePost (total : Nat) (out : ScaleResult) : Prop :=
  out.2.2.val.length = 8 ∧
  (out.2.1 = 0#u64 → wordsValue out.2.2.val = total) ∧
  (out.2.1 ≠ 0#u64 → radix ^ 8 ≤ total)

private theorem scale_loop_correct (c : Contracts) (s : Slice U64) (gap : U64)
    (used : Usize) (hlen : s.val.length = 8) (hused : used.val ≤ 8)
    (hzero : wordsValue (s.val.drop used.val) = 0) :
    decimal_limb.scale_words_loop s used gap ⦃ ScalePost (wordsValue s.val * 10^gap.val) ⦄ := by
  let total := wordsValue s.val * 10^gap.val
  unfold decimal_limb.scale_words_loop
  apply loop.spec_decr_nat (fun s : ScaleState => s.2.2.val) (ScaleInvariant total) (ScalePost total)
  · rintro ⟨words, used, places⟩ ⟨hl, hu', hz, heq⟩
    dsimp only at hl hu' hz heq
    have hwlen : words.length = 8 := hl
    unfold decimal_limb.scale_words_loop.body
    simp only [bne_iff_ne]
    by_cases hp : places = 0#u64
    · rw [ite_eq_right (not_not_intro hp), WP.spec_ok]
      refine ⟨hl, fun _ => ?_, fun h => (h rfl).elim⟩
      rw [hp] at heq
      simpa using heq
    · rw [ite_eq_left hp]
      let k64 := core.cmp.impls.OrdU64.min places
        (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS)
      let k := UScalar.cast .U32 k64
      have hpv : places.val ≠ 0 := fun hv => hp ((UScalar.eq_equiv ..).mpr hv)
      have hk64 : k64.val = min places.val 19 := by
        unfold k64
        rw [core.cmp.impls.OrdU64.min_val, decimal_limb.POWER10_CHUNK_DIGITS,
          core.convert.num.FromU64U32.from_val_eq]
        rfl
      have hkbound : k64.val ≤ 19 := by omega
      have hkval : k.val = k64.val := by
        unfold k
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        change k64.val < 4294967296
        omega
      have hkle : k.val ≤ places.val := by omega
      have hkpos : 0 < k.val := by omega
      have hs : used ≤ words.length := by
        change used.val ≤ words.val.length
        omega
      obtain ⟨⟨⟨pre, tail⟩, back⟩, hsplit, hpre, htail, hpv', htv, hback⟩ :=
        checked (core.slice.Slice.split_at_mut.spec words used hs)
      dsimp only at hpre htail hpv' htv hback
      obtain ⟨factor, hf, hfactor⟩ := small_power10_correct k (by omega)
      obtain ⟨carry, out, hr, hout, hprod⟩ := multiply_add_correct c pre factor 0#u64
      have hlenOut : out.length = used.val := hout.trans hpre
      have htailval : wordsValue tail.val = 0 := by rwa [htv]
      have hwords : wordsValue words.val = wordsValue pre.val := by
        conv_lhs => rw [← List.take_append_drop used.val words.val]
        rw [words_append, ← hpv', ← htv, htailval, Nat.mul_zero, Nat.add_zero]
      have hprod' : wordsValue out.val + carry.val * radix^used.val =
          wordsValue words.val * 10^k.val := by
        have hh : pre.val.length = used.val := hpre
        simpa only [hh, hfactor, hwords, show (0#u64).val = 0 from rfl, Nat.add_zero] using hprod
      have hstep (p : U64) (hpval : p.val = places.val - k.val) :
          10^k.val * 10^p.val = (10 : Nat)^places.val := by
        rw [← pow_add, show k.val + p.val = places.val by omega]
      let k' := core.convert.num.FromU64U32.from k
      have hk' : k'.val = k.val := core.convert.num.FromU64U32.from_val_eq k
      have hSub := U64.sub_spec (x := places) (y := k') (by omega)
      simp only [Std.lift, Std.bind_ok]
      rw [show core.slice.Slice.split_at_mut words used = .ok ((pre, tail), back) from hsplit,
        Std.bind_ok]
      change (do
        let f ← decimal_limb.small_power10 k
        let (carry, out) ← radix_carry.multiply_add pre f 0#u64
        _) ⦃ _ ⦄
      rw [hf, Std.bind_ok, hr, Std.bind_ok]
      change (if carry ≠ 0#u64 then
        (do
          let (o, put) ← feelite_decnum.core.slice.Slice.first_mut tail
          match o with
          | none => ok (done (used, carry, back (out, put none)))
          | some _ =>
            let u ← used + 1#usize
            let p ← places - k'
            ok (cont (back (out, put (some carry)), u, p)))
        else do
          let p ← places - k'
          ok (cont (back (out, tail), used, p))) ⦃ _ ⦄
      by_cases hc : carry = 0#u64
      · have hn : ¬ carry ≠ 0#u64 := not_not_intro hc
        rw [ite_eq_right hn]
        apply WP.spec_bind hSub
        intro p hpval
        rw [WP.spec_ok]
        obtain ⟨hv, hl'⟩ := hback out tail hlenOut htail
        have hv' : wordsValue (back (out, tail)).val = wordsValue words.val * 10^k.val := by
          rw [hv, words_append, htailval, Nat.mul_zero, Nat.add_zero]
          simpa [hc] using hprod'
        have hp' : p.val = places.val - k.val := by
          have hh := hpval.1
          change p.val = places.val - k'.val at hh
          rwa [hk'] at hh
        refine ⟨⟨hl'.trans hl, hu', ?_, ?_⟩, by change p.val < places.val; omega⟩
        · rw [hv, ← hlenOut, List.drop_left]
          exact htailval
        · change wordsValue (back (out, tail)).val * 10^p.val = total
          rw [hv', Nat.mul_assoc, hstep p hp', heq]
      · rw [ite_eq_left hc]
        obtain ⟨put, firstRun, written⟩ := c.firstMutHolds tail
        rw [firstRun, Std.bind_ok]
        have hcv : 1 ≤ carry.val := by
          have hne : carry.val ≠ 0 := fun h => hc ((UScalar.eq_equiv ..).mpr h)
          omega
        obtain ⟨hv, hl'⟩ := hback out tail hlenOut htail
        cases hts : tail.val with
        | nil =>
          simp only [hts, List.head?_nil] at written
          change (ok (done (used, carry, back (out, put none))) :
            Result (ControlFlow ScaleState ScaleResult)) ⦃ _ ⦄
          rw [written]
          rw [WP.spec_ok]
          refine ⟨hl'.trans hl, fun h => (hc h).elim, fun _ => ?_⟩
          have ht0 : tail.length = 0 := by simp only [Slice.length, hts, List.length_nil]
          have hu8 : used.val = 8 := by omega
          have hlarge : radix ^ 8 ≤ radix^used.val := by rw [hu8]
          have hclarge := Nat.mul_le_mul_right (radix^used.val) hcv
          have hval : radix ^ 8 ≤ wordsValue words.val * 10^k.val := by omega
          have hle := Nat.le_mul_of_pos_right (wordsValue words.val * 10^k.val)
            (Nat.pow_pos (n := places.val - k.val) (by decide : 0 < 10))
          have hpow : 10^k.val * (10 : Nat)^(places.val - k.val) = 10^places.val := by
            rw [← pow_add, show k.val + (places.val - k.val) = places.val by omega]
          rw [Nat.mul_assoc, hpow, heq] at hle
          exact hval.trans hle
        | cons v rest =>
          have htail' : tail.length = rest.length + 1 := by simp [Slice.length, hts]
          have hrest : wordsValue rest = 0 := by
            rw [hts, words_cons] at htailval
            have := (Nat.add_eq_zero_iff.mp htailval).2
            exact (Nat.mul_eq_zero.mp this).resolve_left (by decide)
          simp only [hts, List.head?_cons] at written
          change (do
            let u ← used + 1#usize
            let p ← places - k'
            ok (cont (back (out, put (some carry)), u, p))) ⦃ _ ⦄
          rw [written carry]
          let updated := tail.setAtNat 0 carry
          have hupdated : updated.val = carry :: rest := by simp [updated, Slice.setAtNat, hts]
          change (do
            let u ← used + 1#usize
            let p ← places - k'
            ok (cont (back (out, updated), u, p))) ⦃ _ ⦄
          have hadd : used.val + 1 ≤ Usize.max := by
            exact le_trans (show used.val + 1 ≤ words.val.length by omega) words.property
          apply WP.spec_bind (Usize.add_spec (x := used) (y := 1#usize) hadd)
          intro u huv
          apply WP.spec_bind hSub
          intro p hpval
          rw [WP.spec_ok]
          have hu1 : u.val = used.val + 1 := huv
          have hp' : p.val = places.val - k.val := by
            have hh := hpval.1
            change p.val = places.val - k'.val at hh
            rwa [hk'] at hh
          have hUL : updated.length = words.length - used.val := by
            change updated.val.length = _
            rw [hupdated, List.length_cons]
            omega
          obtain ⟨hv', hl''⟩ := hback out updated hlenOut hUL
          have hO : out.val.length = used.val := hlenOut
          have hv'' : wordsValue (back (out, updated)).val = wordsValue words.val * 10^k.val := by
            rw [hv', words_append, hO, hupdated]
            simpa [hrest, Nat.mul_comm (radix ^ used.val) carry.val] using hprod'
          have houtLen : (back (out, updated)).val.length = 8 := hl''.trans hl
          refine ⟨⟨houtLen, show u.val ≤ 8 by omega, ?_, ?_⟩,
            by change p.val < places.val; omega⟩
          · change wordsValue ((back (out, updated)).val.drop u.val) = 0
            rw [hv', hu1, ← hO, ← List.drop_drop, List.drop_left, hupdated, List.drop_succ_cons, List.drop_zero]
            exact hrest
          · change wordsValue (back (out, updated)).val * 10^p.val = total
            rw [hv'', Nat.mul_assoc, hstep p hp', heq]
  · exact ⟨hlen, hused, hzero, rfl⟩

theorem copy_into_zero (size : Usize) (s : Slice U64) (h : s.val.length ≤ size.val) :
    ∃ w, (do
      let zero := Array.repeat size 0#u64
      let (dest, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨Slice.len s⟩
      let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU64 dest s
      ok (back copied)) = .ok w ∧
      w.val = s.val ++ List.replicate (size.val - s.val.length) 0#u64 := by
  let zero := Array.repeat size 0#u64
  let used := Slice.len s
  have hu : used.val = s.val.length := Slice.len_val s
  obtain ⟨⟨dest, back⟩, index, _, hd, restore⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨used⟩ zero.to_slice (by rw [hu, Slice.length, slice_array_val, zero.property]; exact h))
  obtain ⟨copied, run, content⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 dest s
      (hd.trans hu))
  subst copied
  have length : (back s).val.length = size.val := by
    rw [restore, List.length_setSlice!]
    rw [slice_array_val, zero.property]
  refine ⟨zero.from_slice (back s), ?_, ?_⟩
  · have arrayIndex : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨used⟩ =
        .ok (dest, Array.from_slice zero ∘ back) := by
      unfold core.array.Array.index_mut
      change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨used⟩ zero.to_slice) _ = _
      rw [index, Std.bind_ok]
      rfl
    change Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨used⟩) _ = _
    rw [arrayIndex, Std.bind_ok]
    change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64 dest s) _ = _
    rw [run, Std.bind_ok]
    rfl
  · rw [Array.from_slice_val _ _ length, restore, slice_array_val, Array.repeat_val,
      List.setSlice!, Nat.sub_zero, Nat.zero_add, List.take_zero, List.nil_append,
      List.length_replicate, min_eq_left h, List.take_length, List.drop_replicate]

theorem scratch_correct (s : Slice U64) (h : s.val.length ≤ 8) :
    ∃ w, Feelite_decnumFixed_exactNormalizedWorkspace.from_words s = .ok w ∧
      w.val = s.val ++ List.replicate (8 - s.val.length) 0#u64 := by
  have bound : s.val.length ≤ (8#usize).val := h
  obtain ⟨w, hw, shape⟩ := copy_into_zero 8#usize s bound
  exact ⟨w, hw, shape⟩

theorem align_correct (c : Contracts) (w : Scratch) (gap : U32)
    (fits : wordsValue w.val * 10 ^ gap.val < radix ^ 8) :
    ∃ out, Feelite_decnumFixed_exactNormalizedWorkspace.scale w gap = .ok out ∧
      wordsValue out.val = wordsValue w.val * 10 ^ gap.val := by
  let g := core.convert.num.FromU64U32.from gap
  have hg : g.val = gap.val := core.convert.num.FromU64U32.from_val_eq gap
  have hlen : w.to_slice.val.length = 8 := by rw [slice_array_val]; exact w.property
  obtain ⟨initial, hInitial, trim⟩ := integer_words_correct c w.to_slice (.inr hlen)
  rw [slice_array_val] at trim
  have hzero : wordsValue (w.to_slice.val.drop initial.val) = 0 := by
    rw [slice_array_val, trim.2.1, words_replicate_zero]
  obtain ⟨⟨used, carry, out⟩, hs, hlen, hno, hyes⟩ := checked
    (scale_loop_correct c w.to_slice g initial hlen (by have := trim.1; rw [w.property] at this; exact this) hzero)
  have hcarry : carry = 0#u64 := by
    by_contra h
    have hbig := hyes h
    rw [slice_array_val, hg] at hbig
    exact (Nat.not_le_of_lt fits) hbig
  have hscaled : decimal_limb.scale_words w.to_slice initial g = .ok ((used, carry), out) := by
    unfold decimal_limb.scale_words
    rw [hs, Std.bind_ok]
    rfl
  unfold Feelite_decnumFixed_exactNormalizedWorkspace.scale
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok, hInitial]
  change ∃ out, Std.bind (decimal_limb.scale_words w.to_slice initial g) _ = .ok out ∧ _
  rw [hscaled, Std.bind_ok]
  change ∃ res, Std.bind (massert (carry = 0#u64)) (fun _ => .ok (w.from_slice out)) = .ok res ∧ _
  rw [massert, ite_eq_left hcarry, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [Array.from_slice_val w out hlen]
  simpa only [slice_array_val, hg] using hno hcarry

end Feelite.ExactDecimalArithmeticProof
