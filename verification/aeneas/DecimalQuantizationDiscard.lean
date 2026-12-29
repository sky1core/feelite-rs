import DecimalQuantizationDivide
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Feelite.DecimalQuantizationProof

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Feelite.DecimalQuantizationPremises feelite_decnum decimal_discard

private def DiscardState (original gap : Nat) (words : Slice U64) (places : U128)
    (used : Usize) (sticky : Bool) : Prop :=
  words.val.length = 4 ∧ UsedWords words.val used.val ∧ 1 ≤ places.val ∧
    (wordsValue words.val = 0 → 2 ≤ places.val) ∧
    ∃ removed tail, removed + places.val = gap ∧
      original = wordsValue words.val * 10 ^ removed + tail ∧ tail < 10 ^ removed ∧
      sticky = decide (tail ≠ 0)

private theorem discardState_advance {original gap : Nat} {words nextWords : Slice U64}
    {places nextPlaces : U128} {used nextUsed : Usize} {sticky : Bool} {digits remainder : Nat}
    (state : DiscardState original gap words places used sticky)
    (width : nextWords.val.length = 4) (nextUsedCorrect : UsedWords nextWords.val nextUsed.val)
    (placesEq : places.val = digits + nextPlaces.val) (placesLower : 2 ≤ nextPlaces.val)
    (division : wordsValue words.val = wordsValue nextWords.val * 10 ^ digits + remainder)
    (remBound : remainder < 10 ^ digits) :
    DiscardState original gap nextWords nextPlaces nextUsed (sticky || decide (remainder ≠ 0)) := by
  obtain ⟨_, _, _, _, removed, tail, hgap, hvalue, htail, hsticky⟩ := state
  refine ⟨width, nextUsedCorrect, by omega, fun _ => placesLower,
    digits + removed, remainder * 10 ^ removed + tail, by omega, ?_, ?_, ?_⟩
  · rw [hvalue, division, pow_add]
    ring
  · rw [pow_add]
    have hpow : 0 < (10 : Nat) ^ removed := Nat.pow_pos (by decide)
    calc
      _ < remainder * 10 ^ removed + 10 ^ removed := Nat.add_lt_add_left htail _
      _ = (remainder + 1) * 10 ^ removed := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [hsticky, ← Bool.decide_or]
    simp only [ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      Nat.ne_of_gt (Nat.pow_pos (a := 10) (n := removed) (by decide)),
      false_or, not_and_or, or_comm]

private theorem remainder_nonzero (n : U64) : (n != 0#u64) = decide (n.val ≠ 0) := by
  by_cases hz : n.val = 0
  · have he : n = 0#u64 := UScalar.eq_of_val_eq hz
    simp [he]
  · have he : n ≠ 0#u64 := fun h => hz (congrArg UScalar.val h)
    simp [he, hz]

private theorem discard_loop_correct (contracts : Contracts) (original gap : Nat)
    (words : Slice U64) (places : U128) (used : Usize) (sticky : Bool)
    (hState : DiscardState original gap words places used sticky) :
    decimal_discard.discard_loop words places used sticky ⦃ w p u b =>
      DiscardState original gap w p u b ∧ (p.val ≤ 20 ∨ u.val = 0) ⦄ := by
  unfold decimal_discard.discard_loop
  apply loop.spec_decr_nat (fun x : Slice U64 × U128 × Usize × Bool => x.2.1.val)
    (fun x => DiscardState original gap x.1 x.2.1 x.2.2.1 x.2.2.2) _ _ _
    (hInv := hState)
  rintro ⟨w, p, u, b⟩ hs
  change DiscardState original gap w p u b at hs
  simp! only [decimal_discard.discard_loop.body]
  by_cases hp : 20 < p.val
  · have hp' : 20#u128 < p := hp
    rw [ite_eq_left hp']
    by_cases hu : u.val = 0
    · have hu' : u = 0#usize := UScalar.eq_of_val_eq hu
      have hcond : ¬ (u != 0#usize) = true := by simp [hu']
      rw [ite_eq_right hcond]
      exact (WP.spec_ok _).mpr ⟨hs, Or.inr hu⟩
    · have hu' : u ≠ 0#usize := fun h => hu (congrArg UScalar.val h)
      rw [ite_eq_left (by simpa using hu' : (u != 0#usize) = true)]
      obtain ⟨front, back, divisor, remainder, quotient, nextUsed, hm, hd, hv, hi, hUses,
        hwidth, hUsed, hEq, hRem⟩ :=
        divide_used_prefix contracts w u 19#u32 hs.1 hs.2.1 hu (by decide)
      obtain ⟨p', hpSub, hpVal, _⟩ := result_witness
        (UScalar.sub_spec (x := p) (y := 19#u128) (by change 19 ≤ p.val; omega))
      simp! only [hm, hd, hv, hi, hUses, hpSub, Std.bind_ok, WP.spec_ok]
      change p'.val = p.val - 19 at hpVal
      rw [remainder_nonzero]
      refine ⟨discardState_advance (digits := 19) hs hwidth hUsed (by omega) (by omega)
        hEq hRem, ?_⟩
      omega
  · have hp' : ¬ 20#u128 < p := hp
    rw [ite_eq_right hp']
    exact (WP.spec_ok _).mpr ⟨hs, Or.inl (by change p.val ≤ 20; omega)⟩

private theorem last_digits (places remainder : Nat) (hPlaces : 1 ≤ places)
    (hRemainder : remainder < 10 ^ places) :
    let split := 10 ^ (places - 2)
    let packed := (remainder / split) * (if places = 1 then 10 else 1)
    packed < 100 ∧
      ∃ low, remainder = packed / 10 * 10 ^ (places - 1) + low ∧
        low < 10 ^ (places - 1) ∧
        (remainder % split ≠ 0 ∨ packed % 10 ≠ 0 ↔ low ≠ 0) := by
  by_cases hp : places = 1
  · subst places
    change remainder < 10 at hRemainder
    simp [Nat.mod_one, show remainder * 10 < 100 by omega]
  · have hp2 : 2 ≤ places := by omega
    have hpow : (10 : Nat) ^ (places - 1) = 10 ^ (places - 2) * 10 := by
      rw [show places - 1 = (places - 2) + 1 by omega, pow_succ]
    have hpow2 : (10 : Nat) ^ places = 10 ^ (places - 2) * 100 := by
      rw [show places = (places - 2) + 2 by omega, pow_add]
      rfl
    rw [hpow2] at hRemainder
    simp only [hp, ite_false, Nat.mul_one, hpow]
    set split := (10 : Nat) ^ (places - 2) with hsplit
    let packed := remainder / split
    have hSplitPos : 0 < split := Nat.pow_pos (by decide)
    have hPacked : packed < 100 :=
      (Nat.div_lt_iff_lt_mul hSplitPos).2 (by simpa [Nat.mul_comm] using hRemainder)
    have hLow := Nat.mod_lt remainder hSplitPos
    have hOnes := Nat.mod_lt packed (by decide : 0 < 10)
    refine ⟨hPacked, packed % 10 * split + remainder % split, ?_, ?_, ?_⟩
    · have h1 := Nat.mod_add_div remainder split
      have h2 := Nat.mod_add_div packed 10
      change remainder % split + split * packed = remainder at h1
      calc
        remainder = (packed % 10 + 10 * (packed / 10)) * split + remainder % split := by
          rw [h2, Nat.mul_comm packed split, Nat.add_comm, h1]
        _ = _ := by ring
    · calc
        _ < packed % 10 * split + split := Nat.add_lt_add_left hLow _
        _ = (packed % 10 + 1) * split := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := by rw [Nat.mul_comm split 10]; exact Nat.mul_le_mul_right _ (by omega)
    · simp only [ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
        Nat.ne_of_gt hSplitPos, false_or, not_and_or, or_comm, packed]

private theorem summary_zero_words {original gap : Nat} {w : Slice U64} {p : U128}
    {u : Usize} {b : Bool} (hstate : DiscardState original gap w p u b) (hu : u.val = 0) :
    DiscardSummary original gap (wordsValue w.val) 0 b := by
  obtain ⟨_, hused, _, hp2, removed, tail, hgap, hvalue, htail, hsticky⟩ := hstate
  have hzero := hused.2.2.mp hu
  have hp := hp2 hzero
  refine ⟨tail, ?_, by decide, ?_, hsticky⟩
  · simpa [hzero] using hvalue
  · exact Nat.lt_of_lt_of_le htail
      (Nat.pow_le_pow_right (by decide) (by omega))

private theorem summary_last_digits {original gap : Nat} {w quotient : Slice U64} {p : U128}
    {u : Usize} {b : Bool} {remainder : Nat}
    (hstate : DiscardState original gap w p u b)
    (hdivision : wordsValue w.val = wordsValue quotient.val * 10 ^ p.val + remainder)
    (hrem : remainder < 10 ^ p.val) :
    let split := 10 ^ (p.val - 2)
    let packed := (remainder / split) * (if p.val = 1 then 10 else 1)
    DiscardSummary original gap (wordsValue quotient.val) (packed / 10)
      (b || decide (remainder % split ≠ 0) || decide (packed % 10 ≠ 0)) := by
  obtain ⟨_, _, hp, _, removed, tail, hgap, hvalue, htail, hsticky⟩ := hstate
  obtain ⟨hPacked, rest, hr, hRest, hRestNonzero⟩ := last_digits p.val remainder hp hrem
  have hExp : (10 : Nat) ^ (gap - 1) = 10 ^ (p.val - 1) * 10 ^ removed := by
    rw [show gap - 1 = (p.val - 1) + removed by omega, pow_add]
  have hChunk : (10 : Nat) ^ p.val = 10 ^ (p.val - 1) * 10 := by
    rw [← pow_succ, show p.val - 1 + 1 = p.val by omega]
  refine ⟨rest * 10 ^ removed + tail, ?_, by omega, ?_, ?_⟩
  · rw [hvalue, hdivision, hExp, hChunk]
    conv_lhs => rw [hr]
    ring
  · rw [hExp]
    calc
      _ < rest * 10 ^ removed + 10 ^ removed := Nat.add_lt_add_left htail _
      _ = (rest + 1) * 10 ^ removed := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [hsticky, Bool.or_assoc, ← Bool.decide_or]
    simp only [hRestNonzero, ← Bool.decide_or, ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      Nat.ne_of_gt (Nat.pow_pos (a := 10) (n := removed) (by decide)), false_or,
      not_and_or, or_comm]

private theorem below_top_correct (out : Discard) :
    out.below_top = .ok (out.sticky || decide (out.leading_two.val % 10 ≠ 0)) := by
  cases h : out.sticky <;>
    simp [Discard.below_top, h, core.num.U64.is_multiple_of, UScalar.is_multiple_of,
      Std.bind_ok, Bool.not_eq_true, Bool.beq_eq_decide_eq]

private theorem split_places_val (p : U32) :
    (core.num.U32.saturating_sub p 2#u32).val = p.val - 2 := by
  change (max 0 (p.val - 2)) % 2^UScalarTy.U32.numBits = p.val - 2
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (U32.lt_succ_max p)

theorem discard_correct (contracts : Contracts) (words : Slice U64) (places : U128)
    (hw : words.val.length = 4) (hp : 1 ≤ places.val) (hn : wordsValue words.val ≠ 0) :
    decimal_discard.discard words places ⦃ out quotient =>
      quotient.val.length = 4 ∧
      ∃ top below, out.top = .ok top ∧ out.below_top = .ok below ∧
        DiscardSummary (wordsValue words.val) places.val
          (wordsValue quotient.val) top.val below ⦄ := by
  let orig := wordsValue words.val
  let gap := places.val
  obtain ⟨u, hInteger, hUsed⟩ := integer_words_correct contracts words (by omega) (by omega)
  have hStart : DiscardState orig gap words places u false := by
    refine ⟨hw, hUsed, hp, fun hz => (hn hz).elim, 0, 0, ?_, ?_, by decide, by decide⟩
    · simp [gap]
    · simp [orig]
  obtain ⟨⟨w, p, i, b⟩, hLoop, hLoopState, hLoopExit⟩ := result_witness
    (discard_loop_correct contracts orig gap words places u false hStart)
  unfold decimal_discard.discard
  simp! only [hInteger, hLoop, Std.bind_ok]
  refine WP.spec_bind
    (Pₘ := fun (r : Slice U64 × U128 × Usize × Bool) =>
      DiscardState orig gap r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ (r.2.1.val ≤ 19 ∨ r.2.2.1.val = 0))
    ?_ ?_
  · by_cases he : p = 20#u128
    · rw [ite_eq_left he]
      by_cases hi : i.val = 0
      · have hi' : i = 0#usize := UScalar.eq_of_val_eq hi
        simp! only [hi', bne_self_eq_false, Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨by simpa only [hi'] using hLoopState, Or.inr rfl⟩
      · have hi' : i ≠ 0#usize := fun h => hi (congrArg UScalar.val h)
        rw [ite_eq_left (by simpa using hi' : (i != 0#usize) = true)]
        obtain ⟨front, back, divisor, remainder, quotient, nextUsed, hm, hd, hv, hs, hNext,
          hW, hU, hEq, hRem⟩ :=
          divide_used_prefix contracts w i 18#u32 hLoopState.1 hLoopState.2.1 hi (by decide)
        simp! only [hm, hd, hv, hs, hNext, Std.bind_ok, WP.spec_ok, remainder_nonzero]
        exact ⟨discardState_advance hLoopState hW hU
          (by rw [he]; rfl) (by decide) hEq hRem, Or.inl (by decide)⟩
    · rw [ite_eq_right he]
      apply (WP.spec_ok _).mpr
      refine ⟨hLoopState, ?_⟩
      change p.val ≤ 19 ∨ i.val = 0
      change p.val ≤ 20 ∨ i.val = 0 at hLoopExit
      have hv : p.val ≠ 20 := fun h => he (UScalar.eq_of_val_eq h)
      rcases hLoopExit with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
  · rintro ⟨w, p, i, b⟩ ⟨hState, hExit⟩
    change DiscardState orig gap w p i b at hState
    change p.val ≤ 19 ∨ i.val = 0 at hExit
    simp! only []
    by_cases hi : i.val = 0
    · have hi' : i = 0#usize := UScalar.eq_of_val_eq hi
      rw [ite_eq_right (by simp [hi'] : ¬ (i != 0#usize) = true)]
      apply (WP.spec_ok _).mpr
      refine ⟨hState.1, 0#u64, b, ?_, ?_, summary_zero_words hState hi⟩
      · simp only [Discard.top]
        obtain ⟨r, hr, hv⟩ := UScalar.div_spec (0#u64) (y := 10#u64) (by decide)
        rw [hr, UScalar.eq_of_val_eq (show r.val = (0#u64).val from hv)]
      · simpa using below_top_correct { used := i, leading_two := 0#u64, sticky := b }
    · have hi' : i ≠ 0#usize := fun h => hi (congrArg UScalar.val h)
      have hp' : 1 ≤ p.val := hState.2.2.1
      have hp19 : p.val ≤ 19 := hExit.resolve_right hi
      have hpn : p ≠ 0#u128 := fun h => by rw [h] at hp'; exact (by decide : ¬ 1 ≤ (0#u128).val) hp'
      rw [ite_eq_left (by simpa using hi' : (i != 0#usize) = true),
        ite_eq_left (by simpa using hpn : (p != 0#u128) = true)]
      obtain ⟨p32, hCast, hP32⟩ := result_witness
        (UScalar.cast_inBounds_spec .U32 p (by scalar_tac))
      change p32.val = p.val at hP32
      let pSplit := core.num.U32.saturating_sub p32 2#u32
      have hPSplit : pSplit.val = p.val - 2 := (split_places_val p32).trans (by rw [hP32])
      obtain ⟨split, hSplit, hSplitValue⟩ := small_power10_correct pSplit (by omega)
      rw [hPSplit] at hSplitValue
      obtain ⟨front, back, divisor, remainder, quotient, nextUsed, hMut, hPower, hDiv,
        hIndex, hInteger, hW, _, hEq, hRem⟩ :=
        divide_used_prefix contracts w i p32 hState.1 hState.2.1 hi (by omega)
      rw [hP32] at hEq hRem
      have hSplitPos : 0 < split.val := hSplitValue ▸ Nat.pow_pos (by decide)
      obtain ⟨two, hTwo, hTwoVal⟩ := UScalar.div_spec remainder (y := split) (by omega)
      let factor : U64 := if p.val = 1 then 10#u64 else 1#u64
      have hFactor : (if p32 = 1#u32 then Result.ok 10#u64 else Result.ok 1#u64) = .ok factor := by
        have heq : p32 = 1#u32 ↔ p.val = 1 := by
          constructor
          · intro he
            rw [← hP32, he]
            rfl
          · intro he
            apply UScalar.eq_of_val_eq
            exact hP32.trans he
        by_cases he : p.val = 1 <;> simp [factor, heq, he]
      have hFactorVal : factor.val = (if p.val = 1 then 10 else 1) := by
        unfold factor
        split <;> rfl
      have hPacked : two.val * factor.val < 100 := by
        rw [hTwoVal, hSplitValue, hFactorVal]
        exact (last_digits p.val remainder.val hp' hRem).1
      obtain ⟨packed, hPackedOp, hPackedVal⟩ := result_witness
        (UScalar.mul_spec (x := two) (y := factor)
          (by rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; omega))
      change packed.val = two.val * factor.val at hPackedVal
      rw [hTwoVal, hSplitValue, hFactorVal] at hPackedVal
      obtain ⟨top, hTop, hTopVal⟩ := UScalar.div_spec packed (y := 10#u64) (by decide)
      simp! only [hCast, hMut, hPower, hDiv, Std.bind_ok]
      change decimal_limb.small_power10 (core.num.U32.saturating_sub p32 2#u32) = _ at hSplit
      simp! only [lift, Std.bind_ok, hSplit, hIndex, hInteger, hTwo, hFactor, hPackedOp,
        core.num.U64.is_multiple_of, UScalar.is_multiple_of, WP.spec_ok]
      refine ⟨hW, top, _, hTop, below_top_correct _, ?_⟩
      have hMod : (!(remainder.val % split.val == 0)) = decide (remainder.val % split.val ≠ 0) := by
        simp [Bool.beq_eq_decide_eq]
      change DiscardSummary orig gap (wordsValue (back quotient).val) top.val
        (b || !(remainder.val % split.val == 0) || decide (packed.val % 10 ≠ 0))
      change top.val = packed.val / 10 at hTopVal
      rw [hMod, hTopVal, hPackedVal, hSplitValue]
      exact summary_last_digits hState hEq hRem

end Feelite.DecimalQuantizationProof
