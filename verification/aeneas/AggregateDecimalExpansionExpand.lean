import AggregateDecimalExpansionSpec
import AggregateDigitStreamAppend
import AggregateDigitStreamDigit

namespace Feelite.AggregateDecimalExpansion

open AggregateDecimalExpansionSpec
open Aeneas.Std
open DivisionCorePremises (radix wordsValue wordsValue_lt)
open AggregateDigitStreamSpec (AppendFn DigitFn Steps Words)

private theorem steps_append {digit : DigitFn} {append : AppendFn} {d i w r v t}
    (steps : Steps digit append d i w r v t) {x s : U64} {u : Words} :
    digit t d = .ok (x, s) → append v x = .ok u →
    Steps digit append d (i + 1) w r u s := by
  induction steps with
  | zero =>
    intro digitOk appendOk
    exact .succ digitOk appendOk (.zero u s)
  | succ firstDigit firstAppend _ ih =>
    intro digitOk appendOk
    exact .succ firstDigit firstAppend (ih digitOk appendOk)

private theorem scaled_numerator_lt (w : Words) (r d : U64) (i : Nat)
    (remainderLt : r.val < d.val) :
    numerator w r d * 10 ^ i < radix ^ (w.val.length + blocks i) * d.val := by
  have initial : numerator w r d < radix ^ w.val.length * d.val := by
    calc
      numerator w r d < wordsValue w.val * d.val + d.val :=
        Nat.add_lt_add_left remainderLt _
      _ = (wordsValue w.val + 1) * d.val := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ radix ^ w.val.length * d.val := Nat.mul_le_mul_right _ (wordsValue_lt w.val)
  have places : i ≤ 19 * blocks i := by unfold blocks; omega
  have scale : (10 : Nat) ^ i ≤ radix ^ blocks i := by
    calc
      (10 : Nat) ^ i ≤ 10 ^ (19 * blocks i) := Nat.pow_le_pow_right (by decide) places
      _ = (10 ^ 19) ^ blocks i := by rw [pow_mul]
      _ ≤ radix ^ blocks i := Nat.pow_le_pow_left (by decide) _
  calc
    numerator w r d * 10 ^ i < (radix ^ w.val.length * d.val) * 10 ^ i :=
      Nat.mul_lt_mul_of_pos_right initial (Nat.pow_pos (by decide))
    _ = (radix ^ w.val.length * 10 ^ i) * d.val := Nat.mul_right_comm ..
    _ ≤ (radix ^ w.val.length * radix ^ blocks i) * d.val :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale)
    _ = radix ^ (w.val.length + blocks i) * d.val := by rw [pow_add]

theorem expand : ExpansionStatement := by
  intro mul w r d i remainderLt
  induction i with
  | zero =>
    intro _
    exact ⟨w, r, .zero w r, remainderLt, by simp, by simp [blocks]⟩
  | succ i ih =>
    intro room
    have blocksStep : blocks i ≤ blocks (i + 1) := by unfold blocks; omega
    have limit : w.val.length + blocks (i + 1) < Usize.max := room (Nat.succ_ne_zero i)
    have previousLimit : w.val.length + blocks i < Usize.max :=
      (Nat.add_le_add_left blocksStep _).trans_lt limit
    obtain ⟨v, t, previous⟩ := ih fun _ => previousLimit
    have divisorPos : 0 < d.val := Nat.zero_lt_of_lt remainderLt
    let wide := core.convert.num.FromU128U64.from d
    have wideValue : wide.val = d.val := core.convert.num.FromU128U64.from_val_eq d
    have wideBound : wide.val < radix := by rw [wideValue]; exact U64.lt_succ_max d
    obtain ⟨x, s, digitOk, digitBound, nextRemainder, digitValue⟩ :=
      AggregateDigitStream.digit_correct t wide (by rw [wideValue]; exact previous.bound) wideBound
    rw [wideValue] at nextRemainder digitValue
    have nextValue : numerator w r d * 10 ^ (i + 1) =
        (10 * wordsValue v.val + x.val) * d.val + s.val := by
      rw [pow_succ, ← Nat.mul_assoc, previous.value]
      unfold numerator
      calc
        _ = 10 * wordsValue v.val * d.val + 10 * t.val := by ring
        _ = _ := by rw [digitValue]; ring
    have nextFits : 10 * wordsValue v.val + x.val < radix ^ (w.val.length + blocks (i + 1)) := by
      calc
        10 * wordsValue v.val + x.val ≤ numerator w r d * 10 ^ (i + 1) / d.val :=
          (Nat.le_div_iff_mul_le divisorPos).2 (by rw [nextValue]; exact Nat.le_add_right _ _)
        _ < _ := (Nat.div_lt_iff_lt_mul divisorPos).2
          (scaled_numerator_lt w r d (i + 1) remainderLt)
    obtain ⟨u, appendOk, appendValue, appendLength⟩ :=
      AggregateDigitStream.append_correct mul v x (previous.length.trans_lt previousLimit) digitBound
    refine ⟨u, s, steps_append previous.steps digitOk appendOk, nextRemainder, ?_, ?_⟩
    · simpa only [numerator, appendValue] using nextValue
    · rw [appendLength]
      split
      · exact previous.length.trans (Nat.add_le_add_left blocksStep _)
      · rename_i grows
        have shorter : v.val.length < w.val.length + blocks (i + 1) :=
          lt_of_not_ge fun longer => grows (nextFits.trans_le (Nat.pow_le_pow_right (by decide) longer))
        exact shorter

end Feelite.AggregateDecimalExpansion
