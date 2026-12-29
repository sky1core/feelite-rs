import ExactCombineBody

namespace Feelite.RadixCombineChecked
open Aeneas Aeneas.Std Result
open feelite_decnum

theorem wordsBound (l : List U64) : wordsValue l < radix ^ l.length := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    rw [List.length_cons, pow_succ, Nat.mul_comm (radix ^ xs.length)]
    change x.val + radix * wordsValue xs < radix * radix ^ xs.length
    have wordFits : x.val < radix := U64.lt_succ_max x
    calc
      _ < radix + radix * wordsValue xs := Nat.add_lt_add_right wordFits _
      _ = radix * (wordsValue xs + 1) := by rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ _ := Nat.mul_le_mul_left radix ih

private theorem repaired_modular_for_mode
    (a b : Slice U64) (hlen : a.val.length = b.val.length) (sub : Bool)
    (word : WordArithmeticForMode radix_carry.combine_word sub) :
    let n : Int := if sub then (wordsValue a.val : Int) - wordsValue b.val
                  else (wordsValue a.val : Int) + wordsValue b.val
    let cap : Int := (radix ^ a.val.length : Nat)
    ∃ last r, radix_carry.combine_equal_width a b sub = .ok (last, r) ∧ r.val.length = a.val.length ∧
      wordsValue r.val = (n % cap).toNat ∧
      (last = false ↔ 0 ≤ n ∧ n < cap) := by
  obtain ⟨last, r, hr, hl, hv⟩ := repaired_correct_for_mode a b hlen sub word
  have hlow := wordsBound r.val
  have ha := wordsBound a.val
  have hb := wordsBound b.val
  rw [hl] at hlow
  rw [← hlen] at hb
  refine ⟨last, r, hr, hl, ?_, ?_⟩
  · cases sub <;> cases last <;> simp only [Bool.false_eq_true, ↓reduceIte, bit, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hv ⊢
    · have h : (↑(wordsValue a.val) + ↑(wordsValue b.val) : Int) = ↑(wordsValue r.val) := by omega
      rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · have h : (↑(wordsValue a.val) + ↑(wordsValue b.val) : Int) =
          ↑(wordsValue r.val) + ↑(radix ^ a.val.length) := by omega
      rw [h, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · have h : (↑(wordsValue a.val) - ↑(wordsValue b.val) : Int) = ↑(wordsValue r.val) := by omega
      rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · have h : (↑(wordsValue a.val) - ↑(wordsValue b.val) : Int) =
          ↑(wordsValue r.val) - ↑(radix ^ a.val.length) := by omega
      rw [h, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
  · cases sub <;> cases last <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, bit, Nat.mul_one, Nat.mul_zero, Nat.add_zero, true_iff, false_iff] at hv ⊢ <;> omega

theorem repaired_modular (word : WordArithmetic radix_carry.combine_word)
    (a b : Slice U64) (hlen : a.val.length = b.val.length) (sub : Bool) :
    let n : Int := if sub then (wordsValue a.val : Int) - wordsValue b.val
                  else (wordsValue a.val : Int) + wordsValue b.val
    let cap : Int := (radix ^ a.val.length : Nat)
    ∃ last r, radix_carry.combine_equal_width a b sub = .ok (last, r) ∧ r.val.length = a.val.length ∧
      wordsValue r.val = (n % cap).toNat ∧
      (last = false ↔ 0 ≤ n ∧ n < cap) :=
  repaired_modular_for_mode a b hlen sub (fun x y c => word x y c sub)

theorem addWords (add : CarryWord core.num.U64.carrying_add)
    (sub : BorrowWord core.num.U64.borrowing_sub)
    {n : Nat} (a b : Slice U64) (ha : a.val.length = n) (hb : b.val.length = n) :
    let total := wordsValue a.val + wordsValue b.val
    ∃ carry low, radix_carry.combine_equal_width a b false = .ok (carry, low) ∧
      low.val.length = n ∧ wordsValue low.val = total % radix ^ n ∧
      carry = decide (radix ^ n ≤ total) := by
  obtain ⟨carry, low, run, width, value, sign⟩ :=
    repaired_modular (extractedWord_arithmetic add sub) a b (ha.trans hb.symm) false
  change wordsValue low.val = (((wordsValue a.val : Int) + wordsValue b.val) %
    (radix ^ a.val.length : Nat)).toNat at value
  change carry = false ↔ 0 ≤ (wordsValue a.val : Int) + wordsValue b.val ∧
    (wordsValue a.val : Int) + wordsValue b.val < (radix ^ a.val.length : Nat) at sign
  rw [ha] at value sign
  refine ⟨carry, low, run, width.trans ha, ?_, ?_⟩
  · rw [← Nat.cast_add, ← Int.natCast_emod, Int.toNat_natCast] at value
    exact value
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    cases carry <;> simp only [Bool.false_eq_true, false_iff, true_iff,
      Bool.true_eq_false, not_and] at sign ⊢ <;> omega

private theorem repaired_subtract
    (word : WordArithmeticForMode radix_carry.combine_word true)
    (a b : Slice U64) (same : a.val.length = b.val.length) :
    ∃ borrow r, radix_carry.combine_equal_width a b true = .ok (borrow, r) ∧
      r.val.length = a.val.length ∧
      wordsValue r.val = (((wordsValue a.val : Int) - wordsValue b.val) %
        (radix ^ a.val.length : Nat)).toNat ∧
      borrow = decide (wordsValue a.val < wordsValue b.val) := by
  obtain ⟨carry, out, run, width, value, finish⟩ :=
    repaired_modular_for_mode a b same true word
  change wordsValue out.val = (((wordsValue a.val : Int) - wordsValue b.val) %
    (radix ^ a.val.length : Nat)).toNat at value
  change carry = false ↔ 0 ≤ (wordsValue a.val : Int) - wordsValue b.val ∧
    (wordsValue a.val : Int) - wordsValue b.val < (radix ^ a.val.length : Nat) at finish
  have bound := wordsBound a.val
  have hfalse : carry = false ↔ wordsValue b.val ≤ wordsValue a.val := by
    rw [finish]
    omega
  have sign : carry = decide (wordsValue a.val < wordsValue b.val) := by
    by_cases h : wordsValue a.val < wordsValue b.val
    · have hnot : carry ≠ false := fun z => (Nat.not_le_of_gt h) (hfalse.mp z)
      have htrue : carry = true := by
        cases carry with
        | false => exact False.elim (hnot rfl)
        | true => rfl
      rw [htrue, decide_eq_true h]
    · exact (hfalse.mpr (by omega)).trans (decide_eq_false h).symm
  exact ⟨carry, out, run, width, value, sign⟩

private theorem subtractionOfWords
    (word : WordArithmeticForMode radix_carry.combine_word true) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    let x := wordsValue a.val
    let y := wordsValue b.val
    ∃ borrow low, radix_carry.combine_equal_width a b true = .ok (borrow, low) ∧
      low.val.length = 4 ∧
      wordsValue low.val = (((x : Int) - y) % (radix ^ 4 : Nat)).toNat ∧
      borrow = decide (x < y) := by
  obtain ⟨br, low, run, width, numeric, flag⟩ :=
    repaired_subtract word a b (ha.trans hb.symm)
  refine ⟨br, low, run, width.trans ha, ?_, flag⟩
  rw [ha] at numeric
  exact numeric

theorem combineDerived (add : CarryWord core.num.U64.carrying_add)
    (sub : BorrowWord core.num.U64.borrowing_sub) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    let x := wordsValue a.val
    let y := wordsValue b.val
    ∃ borrow low, radix_carry.combine_equal_width a b true = .ok (borrow, low) ∧
      low.val.length = 4 ∧
      wordsValue low.val = (((x : Int) - y) % (radix ^ 4 : Nat)).toNat ∧
      borrow = decide (x < y) :=
  subtractionOfWords (fun x y c => extractedWord_arithmetic add sub x y c true) a b ha hb

theorem subtractDerived (sub : BorrowWord core.num.U64.borrowing_sub) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    let x := wordsValue a.val
    let y := wordsValue b.val
    ∃ borrow low, radix_carry.combine_equal_width a b true = .ok (borrow, low) ∧
      low.val.length = 4 ∧
      wordsValue low.val = (((x : Int) - y) % (radix ^ 4 : Nat)).toNat ∧
      borrow = decide (x < y) :=
  subtractionOfWords (fun x y c => sub x y c) a b ha hb

end Feelite.RadixCombineChecked
