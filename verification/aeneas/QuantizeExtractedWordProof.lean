import FixedDecimalQuantizationProof
import QuantizeExtractedWords.IncrementSlice
import QuantizeExtractedWords.PowerTable
import WordDivisionQuantizeContract
import WordDivisionTraversal
import Batteries.Tactic.OpenPrivate
import DecimalPadding

namespace Feelite.QuantizeExtractedWordProof

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open Feelite.DecimalQuantizationPremises Feelite.DecimalQuantizationProof
open feelite_decnum

private theorem increment_below_modulus {value modulus : Nat}
    (h : value ≤ (modulus - 1) / 10) (hm : 1 < modulus) :
    value + 1 < modulus := by omega

theorem addOne64 :
    AddOnePremise (fun c : U64 => c.val) radix
      U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one := by
  intro c h
  have fits := increment_below_modulus h (show 1 < radix by decide)
  refine ⟨core.num.U64.wrapping_add c 1#u64, false, ?_, ?_, ?_⟩
  · simp only [U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one,
      Std.lift, Std.bind_ok]
  · simpa only [show (1#u64).val = 1 by decide, show UScalar.size .U64 = radix by simp [U64.size, U64.numBits, radix]]
      using core.num.U64.wrapping_add_val_eq c 1#u64
  · simp [Nat.not_le_of_gt fits]

theorem addOne128 :
    AddOnePremise (fun c : U128 => c.val) (radix ^ 2)
      U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one := by
  intro c h
  have fits := increment_below_modulus h (show 1 < radix ^ 2 by decide)
  refine ⟨core.num.U128.wrapping_add c 1#u128, false, ?_, ?_, ?_⟩
  · simp only [U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one,
      Std.lift, Std.bind_ok]
  · simpa only [show (1#u128).val = 1 by decide, show UScalar.size .U128 = radix ^ 2 by simp [U128.size, U128.numBits, radix]]
      using core.num.U128.wrapping_add_val_eq c 1#u128
  · simp [Nat.not_le_of_gt fits]

theorem addOne256 :
    AddOnePremise (fun c : Uint256 => wordsValue c.val) (radix ^ 4)
      Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one := by
  intro c h
  obtain ⟨carry, out, run, hLength, balance⟩ :=
    QuantizeIncrementSlice.increment_slice_correct c.to_slice
  let sum := (Array.to_slice_mut c).2 out
  have contents : c.to_slice.val = c.val := by simp [Array.to_slice]
  have width : c.to_slice.val.length = 4 := by rw [contents, c.property]; decide
  rw [width, contents] at balance
  have fits := increment_below_modulus h (show 1 < radix ^ 4 by decide)
  have noCarry : carry = false := by
    cases carry <;> simp_all
    omega
  have outValue : wordsValue out.val = wordsValue c.val + 1 := by
    simpa [noCarry] using balance
  have value : wordsValue sum.val = wordsValue out.val := by
    rw [show sum = Array.from_slice c out by rfl,
      Array.from_slice_val c out (hLength.trans width)]
  refine ⟨sum, carry, ?_, ?_, ?_⟩
  · unfold Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
    simp only [Std.lift, Std.bind_ok, Std.uncurry_apply_pair, Array.to_slice_mut] at run ⊢
    rw [run, Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  · change wordsValue sum.val = (wordsValue c.val + 1) % radix ^ 4
    rw [value, outValue, Nat.mod_eq_of_lt fits]
  · simp [noCarry, Nat.not_le_of_gt fits]

theorem stripPadding64 :
    StripPaddingPremise (fun c : U64 => c.val) 19
      U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding := by
  intro c limit
  let inv (s : U64 × U32) : Prop :=
    s.2.val ≤ limit.val ∧ c.val = s.1.val * 10 ^ s.2.val ∧
      (c.val = 0 → s.2.val = 0)
  let post (s : U64 × U32) : Prop :=
    s.2.val ≤ limit.val ∧ s.2.val ≤ 19 ∧ c.val = s.1.val * 10 ^ s.2.val ∧
      (c.val = 0 → s.2.val = 0) ∧ (c.val ≠ 0 → s.2.val < limit.val → s.1.val % 10 ≠ 0)
  suffices h :
      (U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding c limit) ⦃ post ⦄ by
    obtain ⟨⟨reduced, removed⟩, run, properties⟩ := result_witness h
    exact ⟨reduced, removed, run, properties⟩
  unfold U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
    decimal_factors.strip_u64_trailing_zeros decimal_factors.strip_u64_trailing_zeros_loop
  apply loop.spec_decr_nat (fun s : U64 × U32 => s.1.val) inv post
  · rintro ⟨word, removed⟩ ⟨within, value, zeroCount⟩
    change removed.val ≤ limit.val at within
    change c.val = word.val * 10 ^ removed.val at value
    change c.val = 0 → removed.val = 0 at zeroCount
    have maxCount : removed.val ≤ 19 := by
      by_cases hz : word.val = 0
      · rw [hz, Nat.zero_mul] at value
        rw [zeroCount value]
        decide
      · by_contra! large
        have power := Nat.pow_le_pow_right (by decide : 0 < 10) (show 20 ≤ removed.val by omega)
        have product := Nat.le_mul_of_pos_left (10 ^ removed.val) (Nat.pos_of_ne_zero hz)
        have bound : c.val < 2 ^ 64 := U64.lt_succ_max c
        omega
    unfold decimal_factors.strip_u64_trailing_zeros_loop.body
    simp only [Std.lift, Std.bind_ok]
    by_cases below : removed.val < limit.val
    · have castBelow : core.convert.num.FromU64U32.from removed < limit := by
        change (core.convert.num.FromU64U32.from removed).val < limit.val
        rwa [core.convert.num.FromU64U32.from_val_eq]
      rw [ite_eq_left castBelow]
      by_cases hz : word = 0#u64
      · rw [hz, ite_eq_right (by decide : ¬ ((0#u64 != 0#u64) = true)), WP.spec_ok]
        refine ⟨within, maxCount, hz ▸ value, zeroCount, ?_⟩
        intro hn _
        exact (hn (by simpa [hz, show (0#u64).val = 0 by rfl] using value)).elim
      · have hword : 0 < word.val := by
          by_contra! h
          have hz' := (SliceSearch.val_zero_iff_bne_false word).mp (Nat.eq_zero_of_le_zero h)
          rw [bne_iff_ne.mpr hz] at hz'
          contradiction
        have hne : (word != 0#u64) = true := bne_iff_ne.mpr hz
        rw [ite_eq_left hne]
        unfold core.num.U64.is_multiple_of UScalar.is_multiple_of
        simp only [show (10#u64).val = 10 by rfl, Std.bind_ok, beq_iff_eq]
        by_cases multiple : word.val % 10 = 0
        · rw [ite_eq_left multiple]
          obtain ⟨q, qRun, qValue⟩ := UScalar.div_spec word (y := 10#u64) (by decide)
          obtain ⟨next, nextRun, nextValue⟩ := result_witness
            (UScalar.add_spec (x := removed) (y := 1#u32) (by
              rw [show (1#u32).val = 1 by rfl, UScalar.max_U32_eq]
              omega))
          rw [qRun, Std.bind_ok, nextRun, Std.bind_ok, WP.spec_ok]
          have divided : q.val * 10 = word.val := by
            rw [qValue, show (10#u64).val = 10 by rfl,
              Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero multiple)]
          change next.val = removed.val + 1 at nextValue
          refine ⟨⟨by change next.val ≤ limit.val; omega, ?_, ?_⟩, ?_⟩
          · change c.val = q.val * 10 ^ next.val
            rw [nextValue, pow_succ', ← Nat.mul_assoc, divided, ← value]
          · intro hzero
            have positive : 0 < word.val * 10 ^ removed.val :=
              Nat.mul_pos hword (Nat.pow_pos (by decide))
            omega
          · change q.val < word.val
            omega
        · rw [ite_eq_right multiple, WP.spec_ok]
          exact ⟨within, maxCount, value, zeroCount, fun _ _ => multiple⟩
    · have castNotBelow : ¬ core.convert.num.FromU64U32.from removed < limit := by
        change ¬ (core.convert.num.FromU64U32.from removed).val < limit.val
        rwa [core.convert.num.FromU64U32.from_val_eq]
      rw [ite_eq_right castNotBelow, WP.spec_ok]
      exact ⟨within, maxCount, value, zeroCount, fun _ h => (below h).elim⟩
  · exact ⟨Nat.zero_le _, by change c.val = c.val * 10 ^ 0; simp, fun _ => rfl⟩

open private last_digits below_top_correct split_places_val from DecimalQuantizationDiscard

private theorem quotient_remainder {ty : UScalarTy} (c d : UScalar ty) (hd : 0 < d.val) :
    ∃ q rem, (Std.bind (c / d) (fun q =>
        Std.bind (q * d) (fun product =>
          Std.bind (c - product) (fun rem => Result.ok (q, rem))))) = .ok (q, rem) ∧
      q.val = c.val / d.val ∧ rem.val = c.val % d.val := by
  obtain ⟨q, qRun, qVal⟩ := UScalar.div_spec c hd.ne'
  have hProduct : q.val * d.val ≤ c.val := by
    rw [qVal]
    exact Nat.div_mul_le_self ..
  obtain ⟨prod, prodRun, prodVal⟩ := result_witness
    (UScalar.mul_spec (x := q) (y := d) (by
      rw [UScalar.max_def]
      have := c.hBounds
      omega))
  obtain ⟨rem, remRun, remVal, _⟩ := result_witness
    (UScalar.sub_spec (x := c) (y := prod) (by
      rw [prodVal]
      exact hProduct))
  refine ⟨q, rem, by simp only [qRun, prodRun, remRun, Std.bind_ok], qVal, ?_⟩
  change rem.val = c.val - prod.val at remVal
  rw [remVal, prodVal, qVal]
  exact (Nat.mod_eq_sub_div_mul ..).symm

private theorem summary_of_last_digits (c q rem p : Nat) (hp : 1 ≤ p)
    (h : c = q * 10 ^ p + rem) (hrem : rem < 10 ^ p) :
    let split := 10 ^ (p - 2)
    let packed := rem / split * (if p = 1 then 10 else 1)
    DiscardSummary c p q (packed / 10)
      (decide (rem % split ≠ 0) || decide (packed % 10 ≠ 0)) := by
  obtain ⟨hPacked, low, hLow, hBound, hSticky⟩ := last_digits p rem hp hrem
  have hPow : (10 : Nat) ^ p = 10 ^ (p - 1) * 10 := by
    rw [← pow_succ, show p - 1 + 1 = p by omega]
  refine ⟨low, ?_, by omega, hBound, ?_⟩
  · rw [h, hPow]
    conv_lhs => rw [hLow]
    ring
  · rw [← Bool.decide_or]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hSticky)

private theorem scalar_discard_finish {ty : UScalarTy} (rem split : UScalar ty)
    (narrow : UScalar ty → U64)
    (narrowVal : ∀ v, v.val < 100 → (narrow v).val = v.val)
    (p : Nat) (factor : U64) (hf : factor.val = if p = 1 then 10 else 1)
    (hp : 1 ≤ p) (hs : split.val = 10 ^ (p - 2)) (hr : rem.val < 10 ^ p) :
    ∃ (lead : UScalar ty) (packed : U64) (covered : UScalar ty),
      (rem / split : Result _) = .ok lead ∧
      (narrow lead * factor : Result _) = .ok packed ∧
      (lead * split : Result _) = .ok covered ∧
      packed.val = rem.val / 10 ^ (p - 2) * (if p = 1 then 10 else 1) ∧
      (rem != covered) = decide (rem.val % 10 ^ (p - 2) ≠ 0) := by
  have pos : 0 < split.val := hs ▸ Nat.pow_pos (by decide)
  obtain ⟨lead, leadRun, leadVal⟩ := UScalar.div_spec rem pos.ne'
  have leadFits : lead.val * (if p = 1 then 10 else 1) < 100 := by
    rw [leadVal, hs]
    exact (last_digits p rem.val hp hr).1
  have castVal : (narrow lead).val = lead.val := by
    apply narrowVal
    have : lead.val ≤ lead.val * (if p = 1 then 10 else 1) := by
      split <;> omega
    omega
  obtain ⟨packed, packedRun, packedVal⟩ := result_witness
    (UScalar.mul_spec (x := narrow lead) (y := factor) (by
      rw [castVal, hf, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      omega))
  have hCovered : lead.val * split.val ≤ rem.val := by
    rw [leadVal]
    exact Nat.div_mul_le_self ..
  obtain ⟨covered, coveredRun, coveredVal⟩ := result_witness
    (UScalar.mul_spec (x := lead) (y := split) (by
      rw [UScalar.max_def]
      have := rem.hBounds
      omega))
  refine ⟨lead, packed, covered, leadRun, packedRun, coveredRun, ?_, ?_⟩
  · rw [packedVal, castVal, leadVal, hs, hf]
  · have euclid := Nat.mod_add_div rem.val split.val
    have eq : (rem != covered) = decide (rem.val ≠ covered.val) := by
      apply Bool.eq_iff_iff.mpr
      simp [UScalar.eq_equiv]
    rw [eq, coveredVal, leadVal, ← hs, Nat.mul_comm (rem.val / split.val)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private def discardScalar {ty : UScalarTy} (zero : UScalar ty) (maxDigits : U128) (bits : U32)
    (leadingZeros : UScalar ty → U32) (narrow : UScalar ty → U64)
    (power : U32 → Result (UScalar ty)) (c : UScalar ty) (p : U128) :
    Result (UScalar ty × decimal_discard.Discard) := do
  let maxPlaces ← maxDigits + 2#u128
  if p > maxPlaces then
    ok (zero, {used := 0#usize, leading_two := 0#u64, sticky := c != zero})
  else
    let (q, rem) ← if p ≤ maxDigits then do
      let divisor ← power (UScalar.cast .U32 p)
      let q ← c / divisor
      let product ← q * divisor
      let rem ← c - product
      ok (q, rem)
    else ok (zero, c)
    let split ← power (core.num.U32.saturating_sub (UScalar.cast .U32 p) 2#u32)
    let lead ← rem / split
    let bits ← bits + 63#u32
    let width ← bits - leadingZeros q
    let used ← width >>> 6#i32
    let factor ← if p = 1#u128 then ok 10#u64 else ok 1#u64
    let packed ← narrow lead * factor
    let covered ← lead * split
    ok (q, {used := UScalar.cast .Usize used, leading_two := packed, sticky := rem != covered})

private theorem discardScalar_correct {ty : UScalarTy} (zero : UScalar ty) (maxDigits : U128) (bits : U32)
    (leadingZeros : UScalar ty → U32) (narrow : UScalar ty → U64)
    (power : U32 → Result (UScalar ty))
    (zeroVal : zero.val = 0)
    (maxDigitBound : maxDigits.val ≤ 38)
    (capacity : 2 ^ ty.numBits ≤ 10 ^ (maxDigits.val + 1))
    (bitsBound : bits.val ≤ 128)
    (zerosBound : ∀ q, (leadingZeros q).val ≤ bits.val)
    (narrowVal : ∀ v, v.val < 100 → (narrow v).val = v.val)
    (powerVal : ∀ p, p.val ≤ maxDigits.val → ∃ d, power p = .ok d ∧ d.val = 10 ^ p.val) :
    DiscardPremise (fun c : UScalar ty => c.val) (discardScalar zero maxDigits bits leadingZeros narrow power) := by
  intro c p hp hc
  have hc0 : c ≠ zero := fun h => hc ((congrArg UScalar.val h).trans zeroVal)
  obtain ⟨maxPlaces, addRun, addVal⟩ := result_witness
    (UScalar.add_spec (x := maxDigits) (y := 2#u128) (by
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
      change maxDigits.val + 2 ≤ _
      omega))
  change maxPlaces.val = maxDigits.val + 2 at addVal
  unfold discardScalar
  simp only [addRun, Std.bind_ok]
  have cBound := c.hBounds
  by_cases hfar : maxPlaces < p
  · rw [ite_eq_left hfar]
    refine ⟨zero, _, 0#u64, true, rfl, ?_, ?_, ?_⟩
    · unfold decimal_discard.Discard.top
      obtain ⟨n, run, v⟩ := UScalar.div_spec 0#u64 (y := 10#u64) (by decide)
      rw [run, UScalar.eq_of_val_eq (show n.val = (0#u64).val from v)]
    · simp [decimal_discard.Discard.below_top, hc0]
    · refine ⟨c.val, by simp [zeroVal], by decide, ?_, by simp [hc]⟩
      change maxPlaces.val < p.val at hfar
      exact (cBound.trans_le capacity).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [ite_eq_right hfar]
    have hp21 : p.val ≤ maxDigits.val + 2 := by
      change ¬ maxPlaces.val < p.val at hfar
      omega
    let p32 := UScalar.cast .U32 p
    have p32Val : p32.val = p.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by change p.val < 2^32; omega)]
    have qr :
        ∃ q rem, (if p ≤ maxDigits then
          Std.bind (power p32) (fun divisor =>
            Std.bind (c / divisor) (fun q =>
              Std.bind (q * divisor) (fun product =>
                Std.bind (c - product) (fun rem => Result.ok (q, rem)))))
          else Result.ok (zero, c)) = .ok (q, rem) ∧
          c.val = q.val * 10 ^ p.val + rem.val ∧ rem.val < 10 ^ p.val := by
      split
      next near =>
        change p.val ≤ maxDigits.val at near
        obtain ⟨divisor, run, val⟩ := powerVal p32 (p32Val ▸ near)
        rw [p32Val] at val
        obtain ⟨q, rem, pair, qv, rv⟩ := quotient_remainder c divisor
          (val ▸ Nat.pow_pos (by decide))
        refine ⟨q, rem, ?_, ?_, ?_⟩
        · rw [run, Std.bind_ok]
          exact pair
        · rw [rv, qv, val, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
        · rw [rv, val]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      next far =>
        change ¬ p.val ≤ maxDigits.val at far
        exact ⟨zero, c, rfl, by simp [zeroVal],
          (cBound.trans_le capacity).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega))⟩
    obtain ⟨q, rem, qrRun, splitValue, remBound⟩ := qr
    rw [qrRun, Std.bind_ok, Std.uncurry_apply_pair]
    let s32 := core.num.U32.saturating_sub p32 2#u32
    have s32Val : s32.val = p.val - 2 := (split_places_val p32).trans (by rw [p32Val])
    obtain ⟨divisor, divisorRun, divisorVal⟩ :=
      powerVal s32 (by omega)
    rw [s32Val] at divisorVal
    let factor : U64 := if p.val = 1 then 10#u64 else 1#u64
    have factorVal : factor.val = (if p.val = 1 then 10 else 1) := by
      unfold factor
      split <;> rfl
    obtain ⟨lead, packed, covered, leadRun, packedRun, coveredRun, packedVal, sticky⟩ :=
      scalar_discard_finish rem divisor narrow narrowVal p.val factor factorVal hp divisorVal remBound
    rw [divisorRun, Std.bind_ok, leadRun, Std.bind_ok]
    obtain ⟨sum, bitsRun, bitsVal⟩ := result_witness
      (UScalar.add_spec (x := bits) (y := 63#u32) (by
        rw [UScalar.max_U32_eq]
        change bits.val + 63 ≤ _
        omega))
    change sum.val = bits.val + 63 at bitsVal
    have bound := zerosBound q
    obtain ⟨width, widthRun, _, _⟩ := result_witness
      (UScalar.sub_spec (x := sum) (y := leadingZeros q) (by omega))
    obtain ⟨used, usedRun, _⟩ := result_witness
      (U32.ShiftRight_IScalar_spec width 6#i32 (by decide) (by decide))
    have pOne : p = 1#u128 ↔ p.val = 1 :=
      ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq (show p.val = (1#u128).val from eq)⟩
    have factorRun : (if p = 1#u128 then Result.ok 10#u64 else Result.ok 1#u64) = .ok factor := by
      by_cases h : p.val = 1 <;> simp [factor, pOne, h]
    rw [bitsRun, Std.bind_ok, widthRun, Std.bind_ok, usedRun, Std.bind_ok, factorRun,
      Std.bind_ok, packedRun, Std.bind_ok, coveredRun, Std.bind_ok]
    obtain ⟨top, topRun, topVal⟩ := UScalar.div_spec packed (y := 10#u64) (by decide)
    refine ⟨q, _, top, _, rfl, topRun, below_top_correct _, ?_⟩
    change DiscardSummary c.val p.val q.val top.val ( (rem != covered) || decide (packed.val % 10 ≠ 0))
    change top.val = packed.val / 10 at topVal
    rw [sticky, topVal, packedVal]
    exact summary_of_last_digits c.val q.val rem.val p.val hp splitValue remBound

private theorem four_words (xs : List U64) (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩ := xs
  all_goals simp_all

private theorem power10_u128_correct (places : U32) (bound : places.val ≤ 38) :
    ∃ divisor, decimal_limb.power10_u128 places = .ok divisor ∧ divisor.val = 10 ^ places.val := by
  obtain ⟨table, run, rows⟩ := Feelite.QuantizePowerTable.powers10_correct
  let i := UScalar.cast .Usize places
  have iVal : i.val = places.val := U32.cast_Usize_val_eq places
  obtain ⟨row, read, rowVal⟩ := result_witness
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


private theorem leadingZerosBound {n : Nat} (b : BitVec n) :
    (BitVec.ofNat 32 b.leadingZeros).toNat ≤ n := by
  rw [BitVec.toNat_ofNat]
  unfold BitVec.leadingZeros
  refine (Nat.mod_le _ _).trans ?_
  split
  · exact Nat.le_refl _
  · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

theorem discard64 :
    DiscardPremise (fun c : U64 => c.val)
      U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard := by
  intro c p hp hc
  have hp0 : p ≠ 0#u128 := fun h => by simp [h] at hp
  have hc0 : c ≠ 0#u64 := fun h => hc (congrArg UScalar.val h)
  obtain ⟨q, d, top, below, run, hTop, hBelow, summary⟩ :=
    discardScalar_correct 0#u64 19#u128 core.num.U64.BITS
      core.num.U64.leading_zeros id decimal_limb.small_power10
      rfl (by decide) (by decide) (by decide)
      (fun q => leadingZerosBound q.bv) (fun _ _ => rfl) small_power10_correct c p hp hc
  refine ⟨q, d, top, below, ?_, hTop, hBelow, summary⟩
  unfold discardScalar at run
  have pNe : (p != 0#u128) = true := bne_iff_ne.mpr hp0
  simpa only [U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard,
    hp0, hc0, ite_false, pNe, ite_true, Std.lift, Std.bind_ok, id_eq] using run

theorem discard128 :
    DiscardPremise (fun c : U128 => c.val)
      U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard := by
  intro c p hp hc
  have hp0 : p ≠ 0#u128 := fun h => by simp [h] at hp
  have hc0 : c ≠ 0#u128 := fun h => hc (congrArg UScalar.val h)
  obtain ⟨q, d, top, below, run, hTop, hBelow, summary⟩ :=
    discardScalar_correct 0#u128 38#u128 core.num.U128.BITS
      core.num.U128.leading_zeros (UScalar.cast .U64) decimal_limb.power10_u128
      rfl (by decide) (by decide) (by decide)
      (fun q => leadingZerosBound q.bv) (fun v hv => by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      change v.val < 2^64
      omega) power10_u128_correct c p hp hc
  refine ⟨q, d, top, below, ?_, hTop, hBelow, summary⟩
  unfold discardScalar at run
  have pNe : (p != 0#u128) = true := bne_iff_ne.mpr hp0
  simpa only [U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard,
    hp0, hc0, ite_false, pNe, ite_true, Std.lift, Std.bind_ok, id_eq] using run

theorem divWord :
    DivWordPremise div_word.div_word_in_place := by
  change DivWordPremise WordDivisionInPlace.div_word.div_word_in_place
  exact WordDivisionModel.quantization_of_correspondence WordDivisionTraversal.agrees

structure RemainingPremises : Prop where
  rPosition : RPositionPremise extractedRPosition
  fromU32 : FromU32Premise I64.Insts.CoreConvertFromU32.from
  stripPadding128 : StripPaddingPremise (fun c : U128 => c.val) 38
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  stripPadding256 : StripPaddingPremise (fun c : Uint256 => wordsValue c.val) 77
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding

theorem complete (p : RemainingPremises) : Contracts :=
  DecimalQuantizationMapOrDischarged.complete {
    rPositionHolds := p.rPosition
    divWordHolds := divWord
    fromU32Holds := p.fromU32
    discard64 := discard64
    discard128 := discard128
    addOne64 := addOne64
    addOne128 := addOne128
    addOne256 := addOne256
    stripPadding64 := stripPadding64
    stripPadding128 := p.stripPadding128
    stripPadding256 := p.stripPadding256
  }

theorem quantizeFixed (p : RemainingPremises) : DecimalQuantizationSpec.Target DecimalQuantizationSpec.run :=
  quantizeFixed_holds (complete p)

#print axioms addOne64
#print axioms addOne128
#print axioms addOne256
#print axioms stripPadding64
#print axioms divWord
#print axioms discard64
#print axioms discard128
#print axioms quantizeFixed

end Feelite.QuantizeExtractedWordProof

namespace Feelite.DecimalQuantizationPremises

open Aeneas Aeneas.Std
open QuantizeExtractedWordProof
open feelite_decnum (Uint256)
open private mapOrModel divWordModel divWordModel_satisfies radix_pos encodeWords
  encodeWords_length wordsValue_encode wordsValue_lt from DecimalQuantizationPremises

private noncomputable def paddingCount (n limit : Nat) : Nat :=
  if n = 0 then 0 else Nat.findGreatest (fun k => 10 ^ k ∣ n) limit

private theorem paddingCount_le (n limit : Nat) : paddingCount n limit ≤ limit := by
  classical
  unfold paddingCount
  split
  · exact Nat.zero_le _
  · exact Nat.findGreatest_le _

private noncomputable def paddingModel (value : C → Nat) (encode : Nat → C)
    (maxZeros : Nat) (bound : maxZeros < 2 ^ 32) : StripPaddingFn C := fun c limit =>
  let count := paddingCount (value c) (min limit.val maxZeros)
  .ok (encode (value c / 10 ^ count),
    U32.ofNatCore count ((paddingCount_le ..).trans_lt ((min_le_right ..).trans_lt bound)))

private theorem paddingModel_satisfies (value : C → Nat) (encode : Nat → C)
    (maxZeros : Nat) (bound : maxZeros < 2 ^ 32) (capacity : Nat)
    (fit : ∀ c, value c < capacity)
    (encoded : ∀ n, n < capacity → value (encode n) = n)
    (digits : capacity ≤ 10 ^ (maxZeros + 1)) :
    StripPaddingPremise value maxZeros (paddingModel value encode maxZeros bound) := by
  classical
  intro c limit
  let cap := min limit.val maxZeros
  let count := paddingCount (value c) cap
  have countBound : count ≤ cap := paddingCount_le _ _
  have divides : 10 ^ count ∣ value c := by
    unfold count paddingCount
    split
    · simp
    · exact Nat.findGreatest_spec (P := fun k => 10 ^ k ∣ value c) (Nat.zero_le _) (by simp)
  have reduced : value (encode (value c / 10 ^ count)) = value c / 10 ^ count :=
    encoded _ ((Nat.div_le_self ..).trans_lt (fit c))
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact countBound.trans (min_le_left ..)
  · exact countBound.trans (min_le_right ..)
  · rw [reduced]
    exact (Nat.div_mul_cancel divides).symm
  · intro zero
    change count = 0
    simp [count, paddingCount, zero]
  · intro nonzero below ends
    change count < limit.val at below
    rw [reduced] at ends
    have more : 10 ^ (count + 1) ∣ value c := by
      rw [pow_succ]
      exact Nat.mul_dvd_of_dvd_div divides (Nat.dvd_of_mod_eq_zero ends)
    by_cases inside : count + 1 ≤ cap
    · have greatest := Nat.le_findGreatest (P := fun k => 10 ^ k ∣ value c) inside more
      have same : count = Nat.findGreatest (fun k => 10 ^ k ∣ value c) cap := by
        simp [count, paddingCount, nonzero]
      omega
    · have last : count = maxZeros := by
        dsimp [cap] at *
        omega
      rw [last] at more
      exact (Nat.not_lt_of_ge (digits.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) more))) (fit c)

private def fromU32Model (x : U32) : Result I64 := .ok (UScalar.hcast .I64 x)

private theorem fromU32Model_satisfies : FromU32Premise fromU32Model := by
  intro x
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U32.lt_succ_max x
  change x.val < 2 ^ 32 at h
  change Int.bmod (x.val : Int) (2 ^ 64) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem widen_satisfies {ty : UScalarTy} (bound : ty.numBits ≤ 64) (x : UScalar ty) :
    (UScalar.hcast .I128 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have h := x.hBounds.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) bound)
  change Int.bmod (x.val : Int) (2 ^ 128) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

private def trailingModel (w : U64) : Result U32 :=
  let n := Nat.findGreatest (fun k => 2 ^ k ∣ w.val) 64
  .ok (U32.ofNatCore n ((Nat.findGreatest_le _).trans_lt (by decide)))

private theorem trailingModel_satisfies : TrailingZerosContract trailingModel := by
  intro w
  refine ⟨_, rfl, Nat.findGreatest_le _, ?_⟩
  intro k hk
  exact ⟨Nat.le_findGreatest (P := fun j => 2 ^ j ∣ w.val) hk, fun h => dvd_trans (pow_dvd_pow (2 : Nat) h)
    (Nat.findGreatest_spec (P := fun j => 2 ^ j ∣ w.val) (Nat.zero_le 64) (by simp))⟩

def BitWidth (f : U64 → Result U32) : Prop :=
  ∀ x : U64, ∃ b, f x = .ok b ∧ b.val = if x.val = 0 then 0 else Nat.log 2 x.val + 1

def MulCarryPremise (f : U64 → U64 → U64 → U64 → Result (U64 × U64)) : Prop :=
  ∀ x y c w : U64, ∃ lo hi, f x y c w = .ok (lo, hi) ∧
    lo.val + radix * hi.val = x.val * y.val + c.val + w.val

def FirstMutPremise (f : Slice U64 → Result (Option U64 × (Option U64 → Slice U64))) : Prop :=
  ∀ s, ∃ write, f s = .ok (s.val.head?, write) ∧
    match s.val.head? with
    | none => write none = s
    | some _ => ∀ v, write (some v) = s.setAtNat 0 v

private def bitWidthModel (x : U64) : Result U32 :=
  let width := if x.val = 0 then 0 else Nat.log 2 x.val + 1
  .ok (U32.ofNatCore width (by
    dsimp [width]
    split
    · decide
    · have wordBound : x.val < 2 ^ 64 := U64.lt_succ_max x
      have h := Nat.log_lt_of_lt_pow (b := 2) (x := 64) (by assumption) wordBound
      change Nat.log 2 x.val + 1 < 2 ^ 32
      omega))

private theorem mulBound (x y c w : U64) :
    x.val * y.val + c.val + w.val < radix * radix := by
  have hx : x.val < radix := U64.lt_succ_max x
  have hy : y.val < radix := U64.lt_succ_max y
  have hc : c.val < radix := U64.lt_succ_max c
  have hw : w.val < radix := U64.lt_succ_max w
  have hm : x.val * y.val ≤ (radix - 1) * (radix - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold radix at *
  norm_num at *
  omega

private def mulModel (x y c w : U64) : Result (U64 × U64) :=
  let n := x.val * y.val + c.val + w.val
  .ok (U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos),
    U64.ofNatCore (n / radix) ((Nat.div_lt_iff_lt_mul radix_pos).mpr (mulBound x y c w)))

private def firstMutModel (s : Slice U64) : Result (Option U64 × (Option U64 → Slice U64)) :=
  .ok (s.val.head?, fun change => match change with
    | none => s
    | some x => s.setAtNat 0 x)

def JointSatisfiability : Prop :=
  ∃ ops, ContractsFor ops ∧
    ∃ (u32ToI128 : U32 → Result I128) (u64ToI128 : U64 → Result I128)
      (zeros : U64 → Result U32) (width : U64 → Result U32)
      (mul : U64 → U64 → U64 → U64 → Result (U64 × U64))
      (first : Slice U64 → Result (Option U64 × (Option U64 → Slice U64))),
      U32ToI128Contract u32ToI128 ∧ U64ToI128Contract u64ToI128 ∧
      TrailingZerosContract zeros ∧ BitWidth width ∧ MulCarryPremise mul ∧ FirstMutPremise first

private def encodeWide (n : Nat) : Uint256 :=
  Array.make 4#usize (encodeWords 4 n) (encodeWords_length 4 n)

theorem premisesJointlySatisfiable : JointSatisfiability := by
  have fit (c : Uint256) : wordsValue c.val < radix ^ 4 := by
    have h := wordsValue_lt c.val
    rw [c.property] at h
    exact h
  let scalarEncode := fun n => U128.ofNatCore (n % (2 ^ 128)) (Nat.mod_lt _ (by decide))
  let strip128 := paddingModel (fun c : U128 => c.val) scalarEncode 38 (by decide)
  let strip256 := DecimalPadding.model (fun c : Uint256 => wordsValue c.val) encodeWide
  let ops := { extractedOperations with
    mapOr := mapOrModel
    rPosition := rPositionModel
    divWord := divWordModel
    fromU32 := fromU32Model
    stripPadding128 := strip128
    stripPadding256 := strip256 }
  refine ⟨ops, ⟨⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ rest h => ⟨rest, h⟩,
      divWordModel_satisfies, fromU32Model_satisfies, discard64, discard128,
      addOne64, addOne128, addOne256, stripPadding64, ?_, ?_⟩,
    (fun x => .ok (UScalar.hcast .I128 x)), (fun x => .ok (UScalar.hcast .I128 x)),
    trailingModel, bitWidthModel, mulModel, firstMutModel,
    (fun x => ⟨_, rfl, widen_satisfies (by decide) x⟩),
    (fun x => ⟨_, rfl, widen_satisfies (by decide) x⟩), trailingModel_satisfies,
    (fun _ => ⟨_, rfl, rfl⟩), (fun _ _ _ _ => ⟨_, _, rfl, Nat.mod_add_div ..⟩),
    fun _ => ⟨_, rfl, by split <;> intros <;> rfl⟩⟩
  · refine paddingModel_satisfies _ _ _ (by decide) (2 ^ 128) U128.lt_succ_max ?_ (by decide)
    intro n hn
    exact Nat.mod_eq_of_lt hn
  · exact DecimalPadding.model_removesZeros _ _ fit (wordsValue_encode 4)

#print axioms premisesJointlySatisfiable

end Feelite.DecimalQuantizationPremises
