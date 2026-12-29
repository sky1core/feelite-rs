import DecimalModuloCarry
import ModuloDecimalPowerTable

namespace Feelite.DecimalModuloProof
open Aeneas Aeneas.Std Result ControlFlow
open DecimalModuloSpec DecimalModuloPremises
open feelite_decnum
open fixed_division.DivisorAlignment (Exact OneCarry Wider)

private abbrev ScaleState := Slice U64 × Usize × U64
private abbrev ScaleResult := Usize × U64 × Slice U64

private def ScaleInvariant (total : Nat) (s : ScaleState) : Prop :=
  s.1.val.length = 5 ∧ 4 ≤ s.2.1.val ∧ s.2.1.val ≤ 5 ∧
  wordsValue (s.1.val.drop s.2.1.val) = 0 ∧
  wordsValue s.1.val * 10^s.2.2.val = total

private def ScalePost (total : Nat) (out : ScaleResult) : Prop :=
  out.2.2.val.length = 5 ∧
  (out.2.1 = 0#u64 → wordsValue out.2.2.val = total) ∧
  (out.2.1 ≠ 0#u64 → 2 * capacity ≤ total)

private theorem scale_loop_correct (c : Contracts) (s : Slice U64) (gap : U64)
    (hlen : s.val.length = 5) (hzero : wordsValue (s.val.drop 4) = 0) :
    decimal_limb.scale_words_loop s 4#usize gap ⦃ ScalePost (wordsValue s.val * 10^gap.val) ⦄ := by
  let total := wordsValue s.val * 10^gap.val
  unfold decimal_limb.scale_words_loop
  apply loop.spec_decr_nat (fun s : ScaleState => s.2.2.val) (ScaleInvariant total) (ScalePost total)
  · rintro ⟨words, used, places⟩ ⟨hl, hu, hu', hz, heq⟩
    dsimp only at hl hu hu' hz heq
    have hwlen : words.length = 5 := hl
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
        (by change 4 ≤ pre.length; omega) (by change pre.length ≤ 5; omega)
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
        refine ⟨⟨hl'.trans hl, hu, hu', ?_, ?_⟩, by change p.val < places.val; omega⟩
        · rw [hv, ← hlenOut, List.drop_left]
          exact htailval
        · change wordsValue (back (out, tail)).val * 10^p.val = total
          rw [hv', Nat.mul_assoc, hstep p hp', heq]
      · rw [ite_eq_left hc]
        have ht : tail.val.length ≤ 1 := by change tail.length ≤ 1; omega
        obtain ⟨put, firstRun, written⟩ := c.firstMutHolds tail ht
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
          have hu5 : used.val = 5 := by omega
          have hlarge : 2 * capacity ≤ radix^used.val := by rw [hu5]; decide
          have hclarge := Nat.mul_le_mul_right (radix^used.val) hcv
          have hval : 2 * capacity ≤ wordsValue words.val * 10^k.val := by omega
          have hle := Nat.le_mul_of_pos_right (wordsValue words.val * 10^k.val)
            (Nat.pow_pos (n := places.val - k.val) (by decide : 0 < 10))
          have hpow : 10^k.val * (10 : Nat)^(places.val - k.val) = 10^places.val := by
            rw [← pow_add, show k.val + (places.val - k.val) = places.val by omega]
          rw [Nat.mul_assoc, hpow, heq] at hle
          exact hval.trans hle
        | cons v rest =>
          have hnil : rest = [] := by simpa [hts] using ht
          subst rest
          have htail' : tail.length = 1 := by simp [Slice.length, hts]
          have hu4 : used.val = 4 := by omega
          simp only [hts, List.head?_cons] at written
          change (do
            let u ← used + 1#usize
            let p ← places - k'
            ok (cont (back (out, put (some carry)), u, p))) ⦃ _ ⦄
          rw [written carry]
          let updated := tail.setAtNat 0 carry
          have hupdated : updated.val = [carry] := by simp [updated, Slice.setAtNat, hts]
          change (do
            let u ← used + 1#usize
            let p ← places - k'
            ok (cont (back (out, updated), u, p))) ⦃ _ ⦄
          apply WP.spec_bind (Usize.add_spec (x := used) (y := 1#usize) (by scalar_tac))
          intro u huv
          apply WP.spec_bind hSub
          intro p hpval
          rw [WP.spec_ok]
          have hu5 : u.val = 5 := by change u.val = used.val + 1 at huv; omega
          have hp' : p.val = places.val - k.val := by
            have hh := hpval.1
            change p.val = places.val - k'.val at hh
            rwa [hk'] at hh
          have hUL : updated.length = words.length - used.val := by
            change updated.val.length = _
            rw [hupdated, List.length_singleton]
            omega
          obtain ⟨hv', hl''⟩ := hback out updated hlenOut hUL
          have hO : out.val.length = used.val := hlenOut
          have hv'' : wordsValue (back (out, updated)).val = wordsValue words.val * 10^k.val := by
            rw [hv', words_append, hO, hupdated]
            simpa [Nat.mul_comm (radix ^ used.val) carry.val] using hprod'
          have houtLen : (back (out, updated)).val.length = 5 := hl''.trans hl
          refine ⟨⟨houtLen, show 4 ≤ u.val by omega, show u.val ≤ 5 by omega, ?_, ?_⟩,
            by change p.val < places.val; omega⟩
          · change wordsValue ((back (out, updated)).val.drop u.val) = 0
            rw [List.drop_of_length_le (by omega : (back (out, updated)).val.length ≤ u.val)]
            rfl
          · change wordsValue (back (out, updated)).val * 10^p.val = total
            rw [hv'', Nat.mul_assoc, hstep p hp', heq]
  · exact ⟨hlen, Nat.le_refl 4, Nat.le_succ 4, hzero, rfl⟩

def AlignmentValue (a : fixed_division.DivisorAlignment) (n : Nat) : Prop :=
  match a with
  | .Exact x => coefficientValue x = n
  | .OneCarry x => coefficientValue x + capacity = n
  | .Wider => 2 * capacity ≤ n

private theorem five_words (xs : List U64) (h : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, fs⟩⟩⟩⟩⟩⟩ := xs
  all_goals simp_all

theorem decimal_shift_correct (c : Contracts) (b : Uint256) (gap : U64)
    (hb : coefficientValue b ≠ 0) :
    ∃ a, fixed_division.NonzeroDivisor.decimal_shift b gap = .ok a ∧
      AlignmentValue a (coefficientValue b * 10^gap.val) := by
  unfold fixed_division.NonzeroDivisor.decimal_shift
  rw [decimal_limb.MAX_POWER10_SHIFT]
  by_cases hg : gap.val > 77
  · have hh : gap > 77#u64 := hg
    rw [ite_eq_left hh]
    refine ⟨.Wider, rfl, ?_⟩
    change 2 * capacity ≤ coefficientValue b * 10^gap.val
    have hp : (10 : Nat)^78 ≤ 10^gap.val := Nat.pow_le_pow_right (by decide) (by omega)
    have hbound : 2 * capacity ≤ (10 : Nat)^78 := by decide
    have hge := Nat.mul_le_mul_right ((10 : Nat)^gap.val) (show 1 ≤ coefficientValue b by omega)
    omega
  · have hh : ¬ gap > 77#u64 := hg
    rw [ite_eq_right hh]
    obtain ⟨w0, w1, w2, w3, hws⟩ := four_words b.val (uint256_length b)
    simp only [fixed_division.NonzeroDivisor.value, Std.bind_ok, Array.index_usize,
      Array.getElem?_Usize_eq, hws, show (0#usize).val = 0 from rfl,
      show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
      show (3#usize).val = 3 from rfl, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Array.to_slice_mut, Std.lift]
    let buf := Array.make 5#usize [w0, w1, w2, w3, 0#u64]
    have hb0 : wordsValue (buf.to_slice.val.drop 4) = 0 := by simp [buf]
    obtain ⟨⟨used, carry, out⟩, hs, hl, hno, hyes⟩ := checked
      (scale_loop_correct c buf.to_slice gap (by simp [buf]) hb0)
    have hval : wordsValue buf.to_slice.val = coefficientValue b := by
      rw [coefficient_words b, hws, slice_array_val]
      change wordsValue ([w0,w1,w2,w3] ++ [0#u64]) = _
      rw [words_append]
      simp
    let scaled := Array.from_slice buf out
    dsimp only at hl hno hyes
    have hl' : scaled.val = out.val := Array.from_slice_val buf out (show out.val.length = (5#usize).val from hl)
    obtain ⟨v0, v1, v2, v3, high, hvs⟩ :=
      five_words scaled.val ((congrArg List.length hl').trans hl)
    have hscaled : decimal_limb.scale_words buf.to_slice 4#usize gap = .ok ((used, carry), out) := by
      unfold decimal_limb.scale_words
      rw [hs, Std.bind_ok]
      rfl
    change ∃ a, Std.bind (decimal_limb.scale_words buf.to_slice 4#usize gap) _ = .ok a ∧ _
    rw [hscaled, Std.bind_ok]
    change ∃ a, (do
      let a ← Array.index_usize scaled 0#usize
      let b ← Array.index_usize scaled 1#usize
      let c ← Array.index_usize scaled 2#usize
      let d ← Array.index_usize scaled 3#usize
      let top ← Array.index_usize scaled 4#usize
      match carry with
      | 0#uscalar =>
        match top with
        | 0#uscalar => ok (Exact (Array.make 4#usize [a,b,c,d]))
        | 1#uscalar => ok (OneCarry (Array.make 4#usize [a,b,c,d]))
        | _ => ok Wider
      | _ => ok Wider) = .ok a ∧ _
    simp only [Std.bind_tc_eq, Array.index_usize, Array.getElem?_Usize_eq, hvs,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
      show (4#usize).val = 4 from rfl, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Std.bind_ok]
    let low := Array.make 4#usize [v0, v1, v2, v3]
    have hsplit : wordsValue out.val = coefficientValue low + capacity * high.val := by
      rw [← hl', hvs, coefficient_words]
      change wordsValue ([v0,v1,v2,v3] ++ [high]) = wordsValue [v0,v1,v2,v3] + capacity * high.val
      rw [words_append]
      simp
    by_cases hc : carry = 0#u64
    · have he := hno hc
      rw [hval, hsplit] at he
      subst carry
      by_cases h0 : high = 0#u64
      · subst high
        exact ⟨.Exact low, rfl, by simpa [AlignmentValue] using he⟩
      · by_cases h1 : high = 1#u64
        · subst high
          exact ⟨.OneCarry low, rfl, by simpa [AlignmentValue] using he⟩
        · refine ⟨.Wider, ?_, ?_⟩
          · split
            · split
              · exact (h0 rfl).elim
              · exact (h1 rfl).elim
              · rfl
            · rfl
          · have hge : 2 ≤ high.val := by
              have h0' : high.val ≠ 0 := fun h => h0 ((UScalar.eq_equiv ..).mpr h)
              have h1' : high.val ≠ 1 := fun h => h1 ((UScalar.eq_equiv ..).mpr h)
              omega
            have h := Nat.mul_le_mul_left capacity hge
            change 2 * capacity ≤ coefficientValue b * 10^gap.val
            omega
    · have h := hyes hc
      rw [hval] at h
      refine ⟨.Wider, ?_, h⟩
      split
      · exact (hc rfl).elim
      · rfl

private theorem leading_zeros_value (w : U64) (pos : 0 < w.val) :
    (core.num.U64.leading_zeros w).val = 64 - w.val.log2 - 1 := by
  have hzero : w.bv ≠ 0 := fun h => Nat.ne_of_gt pos (BitVec.toNat_inj.mpr h)
  change (BitVec.ofNat 32 (BitVec.leadingZeros w.bv)).toNat = _
  rw [BitVec.toNat_ofNat]
  unfold BitVec.leadingZeros
  rw [ite_eq_right hzero]
  change (64 - Nat.log 2 w.val - 1) % 2 ^ 32 = _
  rw [← Nat.log2_eq_log_two, Nat.mod_eq_of_lt (by omega)]

theorem words_last_bounds (xs : List U64) (last : U64)
    (endWord : xs.getLast? = some last) (positive : 0 < last.val) :
    2 ^ (64 * (xs.length - 1) + last.val.log2) ≤ wordsValue xs ∧
      wordsValue xs < 2 ^ (64 * (xs.length - 1) + last.val.log2 + 1) := by
  have shape := List.dropLast_append_getLast? (l := xs) last (by simp [endWord])
  have length : xs.dropLast.length = xs.length - 1 := List.length_dropLast
  have value : wordsValue xs = wordsValue xs.dropLast + radix ^ (xs.length - 1) * last.val := by
    conv_lhs => rw [← shape]
    simp only [words_append, length, words_cons, words_nil, Nat.mul_zero, Nat.add_zero]
  have hprev := wordsValue_lt xs.dropLast
  rw [length, radix, ← pow_mul] at hprev
  have lower := Nat.log2_self_le (Nat.ne_of_gt positive)
  have upper := Nat.lt_log2_self (n := last.val)
  rw [value, radix, ← pow_mul]
  simp only [pow_add, pow_one, Nat.mul_assoc]
  exact ⟨(Nat.mul_le_mul_left _ lower).trans (Nat.le_add_left _ _), by
    generalize (2 : Nat) ^ (64 * (xs.length - 1)) = r at *
    calc
      _ < r * (last.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ r * (2 ^ last.val.log2 * 2) := Nat.mul_le_mul_left r (by
        rw [← pow_succ]
        exact upper)⟩

private theorem words_bit_len (d : fixed_exact.normalized.ExactDecimalRef)
    (size : d.coefficient.val.length ≤ 4) (last : U64)
    (endWord : d.coefficient.val.getLast? = some last) (positive : 0 < last.val) :
    ∃ bits, d.bit_len = .ok bits ∧ bits.val ≤ 256 ∧
      wordsValue d.coefficient.val < 2 ^ bits.val ∧
      2 ^ (64 * (d.coefficient.val.length - 1)) ≤ wordsValue d.coefficient.val := by
  let s := d.coefficient
  have nonempty : s.val ≠ [] := by intro h; change s.val.getLast? = _ at endWord; simp [h] at endWord
  have len : 0 < (Slice.len s).val := by
    change 0 < s.val.length
    exact List.length_pos_iff.mpr nonempty
  obtain ⟨i, subRun, iv, _⟩ := checked (Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by
    change 1 ≤ (Slice.len s).val
    omega))
  change i.val = s.val.length - 1 at iv
  have iBound : i.val < s.val.length := by change 0 < s.val.length at len; omega
  let j := UScalar.cast .U32 i
  have jValue : j.val = i.val := by
    rw [show j = UScalar.cast .U32 i from rfl, UScalar.cast_val_eq]
    change i.val % 2 ^ 32 = i.val
    exact Nat.mod_eq_of_lt (by change s.val.length ≤ 4 at size; omega)
  obtain ⟨w, read, wv⟩ := checked (Slice.index_usize_spec s i iBound)
  have same : w = last := by
    change s.val.getLast? = _ at endWord
    rw [List.getLast?_eq_getElem?, ← iv, List.getElem?_eq_getElem iBound, ← wv] at endWord
    exact Option.some.inj endWord
  subst w
  let zeros := core.num.U64.leading_zeros last
  have kz : zeros.val = 64 - last.val.log2 - 1 := leading_zeros_value last positive
  have lastUpper : last.val < 2 ^ 64 := U64.lt_succ_max last
  have logUpper := (Nat.log2_lt (Nat.ne_of_gt positive)).mpr lastUpper
  obtain ⟨base, mulRun, baseValue⟩ := checked (U32.mul_spec (x := j) (y := 64#u32) (by
    rw [U32.max, U32.numBits, UScalarTy.numBits]
    change j.val * 64 ≤ 4294967295
    change s.val.length ≤ 4 at size
    omega))
  change base.val = j.val * 64 at baseValue
  obtain ⟨top, addRun, topValue⟩ := checked (U32.add_spec (x := base) (y := 64#u32) (by
    rw [U32.max, U32.numBits, UScalarTy.numBits]
    change base.val + 64 ≤ 4294967295
    change s.val.length ≤ 4 at size
    omega))
  change top.val = base.val + 64 at topValue
  obtain ⟨out, outRun, outValue, _⟩ := checked (U32.sub_spec (x := top) (y := zeros) (by
    omega))
  change out.val = top.val - zeros.val at outValue
  have exactBits : out.val = 64 * (s.val.length - 1) + last.val.log2 + 1 := by omega
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · unfold fixed_exact.normalized.ExactDecimalRef.bit_len
    simp only [Std.lift, Std.bind_ok, show d.coefficient = s from rfl, subRun,
      show UScalar.cast .U32 i = j from rfl, mulRun, addRun, read, same]
    exact outRun
  · change s.val.length ≤ 4 at size
    omega
  · rw [exactBits]
    exact (words_last_bounds _ _ endWord positive).2
  · exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans
      (words_last_bounds _ _ endWord positive).1

private def TopWord (row : Uint256) (i : Usize) : Prop :=
  ∃ hi : i.val < 4, row.val[i.val]'(by simpa [Array.length_eq] using hi) ≠ 0#u64 ∧
    ∀ j : Nat, i.val < j → ∀ hj : j < 4,
      row.val[j]'(by simpa [Array.length_eq] using hj) = 0#u64

private theorem power_row_top (table : Array Uint256 78#usize)
    (run : decimal_limb.POWERS10 = .ok table)
    (i : Usize) (bound : i.val < 78)
    (pos : 0 < coefficientValue (table.val[i.val]'(by simpa [Array.length_eq] using bound))) :
    ∃ top, decimal_limb.power10_bits_loop0_loop0 i 3#usize = .ok top ∧
      TopWord (table.val[i.val]'(by simpa [Array.length_eq] using bound)) top := by
  have iBound : i.val < table.val.length := by simpa [Array.length_eq] using bound
  let row := table.val[i.val]
  obtain ⟨r, read, value⟩ := checked (Array.index_usize_spec table i iBound)
  have same : r = row := value
  subst r
  change 0 < coefficientValue row at pos
  unfold decimal_limb.power10_bits_loop0_loop0
  apply checked
  let inv := fun j : Usize => ∃ hj : j.val < 4,
    ∀ k : Nat, j.val < k → ∀ hk : k < 4,
      row.val[k]'(by simpa [Array.length_eq] using hk) = 0#u64
  refine loop.spec_decr_nat (fun j : Usize => j.val) inv (TopWord row)
    (decimal_limb.power10_bits_loop0_loop0.body i) 3#usize ?_ ⟨by decide, ?_⟩
  · rintro j ⟨hj, highZero⟩
    have index : j.val < row.val.length := by simpa [Array.length_eq] using hj
    obtain ⟨w, get, wv⟩ := checked (Array.index_usize_spec row j index)
    have getRow : Array.index_usize table.val[i.val] j = .ok w := get
    unfold decimal_limb.power10_bits_loop0_loop0.body
    simp only [run, read, Std.bind_ok, getRow]
    by_cases h : w = 0#u64
    · rw [ite_eq_left h]
      have jPos : 0 < j.val := by
        by_contra! hz
        have zero : j.val = 0 := by omega
        have allZero : ∀ k (hk : k < row.val.length), row.val[k] = 0#u64 := by
          intro k hk
          have hk' : k < 4 := by simpa [Array.length_eq] using hk
          by_cases keq : k = j.val
          · subst k
            exact wv.symm.trans h
          · exact highZero k (by omega) hk'
        have values : wordsValue row.val = 0 := (words_zero _).2 (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          exact allZero k hk)
        exact (Nat.ne_of_gt pos) values
      obtain ⟨k, sub, kv, _⟩ := checked (Usize.sub_spec (x := j) (y := 1#usize) (by
        change 1 ≤ j.val
        omega))
      change k.val = j.val - 1 at kv
      simp only [sub, Std.bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro l hl h4
      by_cases eq : l = j.val
      · subst l
        exact wv.symm.trans h
      · exact highZero l (by omega) h4
    · rw [ite_eq_right h, WP.spec_ok]
      exact ⟨hj, fun hz => h (wv.trans hz), highZero⟩
  · intro k hk h4
    change 3 < k at hk
    omega

private theorem top_word_bits (row : Uint256) (top : Usize) (highest : TopWord row top) :
    ∃ bits : U32, (∀ {C : Type} (next : U32 → Result C), (do
      let base ← 64#u32 * UScalar.cast .U32 top
      let topBits ← base + 64#u32
      let w ← Array.index_usize row top
      let bits ← topBits - core.num.U64.leading_zeros w
      next bits) = next bits) ∧
      bits.val ≤ 256 ∧ coefficientValue row < 2 ^ bits.val := by
  obtain ⟨hit, nonzero, higher⟩ := highest
  have hrow : top.val < row.val.length := by simpa [Array.length_eq] using hit
  obtain ⟨last, read, lastV⟩ := checked (Array.index_usize_spec row top hrow)
  have lastPos : 0 < last.val :=
    Nat.pos_of_ne_zero (fun h => nonzero (lastV ▸ (UScalar.eq_equiv ..).mpr h))
  have high : row.val.drop (top.val + 1) = List.replicate (4 - (top.val + 1)) 0#u64 := by
    apply List.ext_getElem
    · simp
    · intro n ha hb
      rw [List.getElem_replicate, List.getElem_drop]
      apply higher
      · omega
      · have hlen : (row.val.drop (top.val + 1)).length = 4 - (top.val + 1) := by
          simp
        omega
  let active := row.val.take (top.val + 1)
  have activeLen : active.length = top.val + 1 := by simp [active, Nat.min_eq_left (by omega : top.val + 1 ≤ 4)]
  have activeEnd : active.getLast? = some last := by
    unfold active
    rw [List.getLast?_take, ite_eq_right (by omega), show top.val + 1 - 1 = top.val by omega,
      List.getElem?_eq_getElem hrow, ← lastV]
    rfl
  have activeVal : wordsValue active = coefficientValue row := by
    rw [coefficient_words]
    conv_rhs => rw [← List.take_append_drop (top.val + 1) row.val]
    rw [words_append, high, words_replicate_zero, Nat.mul_zero, Nat.add_zero]
  let i := UScalar.cast .U32 top
  have iv : i.val = top.val := by
    rw [UScalar.cast_val_eq]
    change top.val % (2 ^ 32) = top.val
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨base, mul, mv⟩ := checked (U32.mul_spec (x := 64#u32) (y := i) (by
    rw [U32.max, U32.numBits, UScalarTy.numBits]
    change 64 * i.val ≤ 4294967295
    omega))
  change base.val = 64 * i.val at mv
  obtain ⟨topBits, add, av⟩ := checked (U32.add_spec (x := base) (y := 64#u32) (by
    rw [U32.max, U32.numBits, UScalarTy.numBits]
    change base.val + 64 ≤ 4294967295
    omega))
  change topBits.val = base.val + 64 at av
  have zeros := leading_zeros_value last lastPos
  have logUpper := (Nat.log2_lt (Nat.ne_of_gt lastPos)).mpr (show last.val < 2^64 from U64.lt_succ_max last)
  obtain ⟨out, sub, sv, _⟩ := checked (U32.sub_spec (x := topBits)
    (y := core.num.U64.leading_zeros last) (by omega))
  change out.val = topBits.val - (core.num.U64.leading_zeros last).val at sv
  have form : out.val = 64 * (active.length - 1) + last.val.log2 + 1 := by omega
  refine ⟨out, ?_, by omega, ?_⟩
  · intro C next
    simp only [Std.bind_ok, show UScalar.cast .U32 top = i from rfl,
      mul, add, read, sub]
  · rw [form, ← activeVal]
    exact (words_last_bounds _ _ activeEnd lastPos).2

private theorem power10_bits_correct :
    ∃ table : Array U32 78#usize, decimal_limb.POWER10_BITS = .ok table ∧
      ∀ t (ht : t < 78), let n := table.val[t]'(by simpa [Array.length_eq] using ht)
        n.val ≤ 256 ∧ (10 : Nat) ^ t < 2 ^ n.val := by
  obtain ⟨powers, powersRun, rows⟩ := Feelite.ModuloDecimalPowerTable.powers10_correct
  unfold decimal_limb.POWER10_BITS decimal_limb.power10_bits decimal_limb.power10_bits_loop0
  let inv := fun (s : Array U32 78#usize × Usize) => s.2.val ≤ 78 ∧
    ∀ t (ht : t < 78), t < s.2.val →
      let n := s.1.val[t]'(by simpa [Array.length_eq] using ht)
      n.val ≤ 256 ∧ (10 : Nat) ^ t < 2 ^ n.val
  apply checked
  refine loop.spec_decr_nat (fun s : Array U32 78#usize × Usize => 78 - s.2.val)
    inv (fun table => ∀ t (ht : t < 78), let n :=
      table.val[t]'(by simpa [Array.length_eq] using ht)
      n.val ≤ 256 ∧ (10 : Nat) ^ t < 2 ^ n.val)
    (fun (table, i) => decimal_limb.power10_bits_loop0.body table i)
    (Array.repeat 78#usize 0#u32, 0#usize) ?_ ?_
  · rintro ⟨table, i⟩ ⟨bound, done⟩
    dsimp only at bound done
    have len : (Slice.len table.to_slice).val = 78 := by
      change table.to_slice.val.length = 78
      rw [Array.val_to_slice, Array.length_eq]
      rfl
    unfold decimal_limb.power10_bits_loop0.body
    simp only [Std.lift, Std.bind_ok, UScalar.lt_equiv, len]
    by_cases hi : i.val < 78
    · rw [ite_eq_left hi]
      have ip : i.val < powers.val.length := by simpa [Array.length_eq] using hi
      let row := powers.val[i.val]
      have rowValue : coefficientValue row = 10 ^ i.val := rows i.val hi
      obtain ⟨top, topRun, highest⟩ := power_row_top powers powersRun i hi
        (rowValue ▸ Nat.pow_pos (by decide))
      obtain ⟨bits, bitsRun, maxBits, boundBits⟩ := top_word_bits row top highest
      obtain ⟨r, read, rowEq⟩ := checked (Array.index_usize_spec powers i ip)
      have same : r = row := rowEq
      subst r
      simp only [topRun, Std.bind_ok, powersRun, read]
      have tail := bitsRun (C := ControlFlow (Array U32 78#usize × Usize) (Array U32 78#usize)) (fun n => do
        let table' ← Array.update table i n
        let i' ← i + 1#usize
        ok (ControlFlow.cont (table', i')))
      change (do
        let base ← 64#u32 * UScalar.cast .U32 top
        let topBits ← base + 64#u32
        let w ← Array.index_usize row top
        let n ← topBits - core.num.U64.leading_zeros w
        let table' ← Array.update table i n
        let i' ← i + 1#usize
        ok (ControlFlow.cont (table', i'))) ⦃ _ ⦄
      rw [tail]
      obtain ⟨next, update, nv⟩ := checked (Array.update_spec table i bits (by simpa [Array.length_eq] using hi))
      obtain ⟨j, add, jv⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at jv
      simp only [update, Std.bind_ok, add, WP.spec_ok]
      refine ⟨⟨show j.val ≤ 78 by omega, ?_⟩, show 78 - j.val < 78 - i.val by omega⟩
      intro t ht before
      change t < j.val at before
      subst next
      have hindex : t < (table.set i bits).val.length := by simpa [Array.length_eq] using ht
      by_cases sameIndex : t = i.val
      · subst t
        have readEq : (table.set i bits).val[i.val]'hindex = bits := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hindex, Array.set_val_eq]
          exact List.getElem?_set_self (by simpa [Array.length_eq] using hi)
        rw [readEq]
        exact ⟨maxBits, rowValue ▸ boundBits⟩
      · have old : t < table.val.length := by simpa [Array.length_eq] using ht
        have readEq : (table.set i bits).val[t]'hindex = table.val[t]'old := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hindex, Array.set_val_eq, List.getElem?_set_ne (Ne.symm sameIndex),
            List.getElem?_eq_getElem old]
        rw [readEq]
        exact done t ht (by omega)
    · rw [ite_eq_right hi, WP.spec_ok]
      exact fun t ht => done t ht (by omega)
  · refine ⟨by decide, ?_⟩
    intro t _ impossible
    exact (Nat.not_lt_zero _ impossible).elim

private theorem scaled_bit_bound_correct (bits : U32) (bound : bits.val ≤ 256)
    (places : Usize) (small : places.val < 78) :
    ∃ out, decimal_limb.scaled_bit_bound bits places = .ok out ∧
      ∀ n : Nat, n < 2 ^ bits.val → n * 10 ^ places.val < 2 ^ out.val := by
  unfold decimal_limb.scaled_bit_bound
  by_cases zero : places = 0#usize
  · subst places
    exact ⟨bits, by simp only [ite_true], by simp [show (0#usize).val = 0 from rfl]⟩
  · rw [ite_eq_right zero]
    obtain ⟨table, run, rows⟩ := power10_bits_correct
    obtain ⟨shift, read, shiftVal⟩ := checked (Array.index_usize_spec table places
      (by simpa [Array.length_eq] using small))
    have ⟨shiftSize, power⟩ := rows places.val small
    rw [← shiftVal] at shiftSize power
    obtain ⟨out, add, outVal⟩ := checked (U32.add_spec (x := bits) (y := shift) (by
      rw [U32.max, U32.numBits, UScalarTy.numBits]
      omega))
    refine ⟨out, by simp only [run, Std.bind_ok, read, add], fun n nFits => ?_⟩
    rw [outVal, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt nFits power

theorem width_bounds (gap : U64) (scaled unscaled : U32) (limit : scaled.val ≤ 256)
    (x y : Nat) (xFits : x < 2 ^ scaled.val) (yFits : y < 2 ^ unscaled.val) :
    ∃ width, (if gap ≤ decimal_limb.MAX_POWER10_SHIFT then do
      let b ← decimal_limb.scaled_bit_bound scaled (UScalar.cast .Usize gap)
      fixed_exact.normalized.Width.for_bits (core.cmp.impls.OrdU32.max b unscaled)
      else Result.ok .EightWords) = .ok width ∧
      match width with
      | .Word => x * 10 ^ gap.val < 2 ^ 64 ∧ y < 2 ^ 64
      | .DoubleWord => x * 10 ^ gap.val < 2 ^ 128 ∧ y < 2 ^ 128
      | .EightWords => True := by
  by_cases hg : gap ≤ decimal_limb.MAX_POWER10_SHIFT
  · rw [ite_eq_left hg]
    let n := UScalar.cast .Usize gap
    have gval : gap.val ≤ 77 := by
      have wrapped : gap.val ≤ decimal_limb.MAX_POWER10_SHIFT.val := hg
      rw [decimal_limb.MAX_POWER10_SHIFT] at wrapped
      exact wrapped
    have nval : n.val = gap.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    obtain ⟨scaledBits, sbRun, sbValue⟩ :=
      scaled_bit_bound_correct scaled limit n (by omega)
    let widest := core.cmp.impls.OrdU32.max scaledBits unscaled
    have wideV : widest.val = max scaledBits.val unscaled.val := core.cmp.impls.OrdU32.max_val _ _
    have hs := sbValue x xFits
    rw [nval] at hs
    have sizeX : scaledBits.val ≤ widest.val := by rw [wideV]; exact le_max_left _ _
    have sizeY : unscaled.val ≤ widest.val := by rw [wideV]; exact le_max_right _ _
    have bounds (k : Nat) (h : widest.val ≤ k) :
        x * 10 ^ gap.val < 2 ^ k ∧ y < 2 ^ k :=
      ⟨hs.trans_le (Nat.pow_le_pow_right (by decide) (sizeX.trans h)),
        yFits.trans_le (Nat.pow_le_pow_right (by decide) (sizeY.trans h))⟩
    simp only [Std.bind_ok, show UScalar.cast .Usize gap = n from rfl,
      sbRun, show core.cmp.impls.OrdU32.max scaledBits unscaled = widest from rfl]
    unfold fixed_exact.normalized.Width.for_bits
    simp only [UScalar.le_equiv, show (0#u32).val = 0 from rfl, Nat.zero_le, ite_true,
      show (64#u32).val = 64 from rfl, show (65#u32).val = 65 from rfl,
      show (128#u32).val = 128 from rfl]
    by_cases word : widest.val ≤ 64
    · exact ⟨.Word, by rw [ite_eq_left word], bounds _ word⟩
    · rw [ite_eq_right word, ite_eq_left (show 65 ≤ widest.val by omega)]
      by_cases two : widest.val ≤ 128
      · exact ⟨.DoubleWord, by rw [ite_eq_left two], bounds _ two⟩
      · exact ⟨.EightWords, by rw [ite_eq_right two], trivial⟩
  · exact ⟨.EightWords, by rw [ite_eq_right hg], trivial⟩

structure ModuloOperand (d : fixed_exact.normalized.ExactDecimalRef) : Prop where
  length : d.coefficient.val.length ≤ 4
  top : ∃ last, d.coefficient.val.getLast? = some last ∧ 0 < last.val

theorem ModuloOperand.positive {d : fixed_exact.normalized.ExactDecimalRef}
    (valid : ModuloOperand d) : 0 < wordsValue d.coefficient.val := by
  obtain ⟨last, endWord, pos⟩ := valid.top
  exact (Nat.pow_pos (by decide)).trans_le (words_last_bounds _ _ endWord pos).1

theorem ModuloOperand.bits {d : fixed_exact.normalized.ExactDecimalRef}
    (valid : ModuloOperand d) :
    ∃ n, d.bit_len = .ok n ∧ n.val ≤ 256 ∧
      wordsValue d.coefficient.val < 2 ^ n.val := by
  obtain ⟨last, endWord, positive⟩ := valid.top
  obtain ⟨bits, run, cap, upper, _⟩ := words_bit_len d valid.length last endWord positive
  exact ⟨bits, run, cap, upper⟩

theorem ModuloOperand.nonempty {d : fixed_exact.normalized.ExactDecimalRef}
    (valid : ModuloOperand d) : 0 < d.coefficient.val.length := by
  obtain ⟨last, endWord, _⟩ := valid.top
  by_contra! h
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)] at endWord
  cases endWord

theorem ModuloOperand.width {d : fixed_exact.normalized.ExactDecimalRef}
    (valid : ModuloOperand d) (k : Nat)
    (fits : wordsValue d.coefficient.val < 2 ^ (64 * k)) : d.coefficient.val.length ≤ k := by
  obtain ⟨last, endWord, positive⟩ := valid.top
  have lower := (words_last_bounds d.coefficient.val last endWord positive).1
  by_contra! large
  have hle := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
    (show 64 * k ≤ 64 * (d.coefficient.val.length - 1) + last.val.log2 by omega)
  omega

end Feelite.DecimalModuloProof
