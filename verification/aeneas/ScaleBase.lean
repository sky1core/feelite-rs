import NumberMultiply
import NumberCompareTarget
import PremiseModels

namespace Feelite.NumberScale
open Aeneas Aeneas.Std Result ControlFlow Error
open feelite.feelite_decnum

abbrev V := Feelite.NumberCompareTarget.coefficientValue
abbrev cap : Nat := 2^256
open ExactComparisonPremiseModels (FirstMutPremise)

theorem first_mut_empty (h : FirstMutContract) (s : Slice U64) (hs : s.val = []) :
    ∃ write, feelite.core.slice.Slice.first_mut s = .ok (none, write) ∧ write none = s := by
  obtain ⟨write, run, written⟩ := h s
  simp only [hs, List.head?_nil] at run written
  exact ⟨write, run, written⟩

theorem four_as_list (xs : List U64) (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩ := xs
  all_goals simp_all

theorem four_value_agrees (xs : List U64) (h : xs.length = 4) :
    NumberMultiply.value xs = V xs := by
  obtain ⟨a,b,c,d,rfl⟩ := four_as_list xs h
  simp [NumberMultiply.value, NumberMultiply.prefixValue, NumberMultiply.radix, V,
    NumberCompareTarget.coefficientValue]
  change _ = a.val + 18446744073709551616 * (b.val + 18446744073709551616 *
    (c.val + 18446744073709551616 * d.val))
  ring

theorem V_bound (xs : List U64) (h : xs.length = 4) : V xs < cap := by
  obtain ⟨a,b,c,d,rfl⟩ := four_as_list xs h
  have ha := U64.le_max a
  have hb := U64.le_max b
  have hc := U64.le_max c
  have hd := U64.le_max d
  change a.val + 18446744073709551616 * (b.val + 18446744073709551616 *
    (c.val + 18446744073709551616 * d.val)) < 2^256
  omega

theorem V_four_zero (a b c d : U64) :
    V [a,b,c,d] = 0 ↔ a = 0#u64 ∧ b = 0#u64 ∧ c = 0#u64 ∧ d = 0#u64 := by
  change a.val + 18446744073709551616 * (b.val + 18446744073709551616 *
    (c.val + 18446744073709551616 * d.val)) = 0 ↔ _
  constructor
  · intro h
    exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem small_power10_exact (n : U32) (hn : n.val ≤ 19) :
    ∃ out : U64, decimal_limb.small_power10 n = .ok out ∧ out.val = 10 ^ n.val := by
  unfold decimal_limb.small_power10 decimal_limb.WORD_POWERS10
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hi : (UScalar.cast .Usize n).val < (20#usize).val := by
    rw [U32.cast_Usize_val_eq]
    exact Nat.lt_succ_of_le hn
  rw [Array.index_usize]
  simp only [Array.getElem?_Usize_eq, U32.cast_Usize_val_eq, Array.make_val]
  have hcases : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 6 ∨ n.val = 7 ∨ n.val = 8 ∨ n.val = 9 ∨ n.val = 10 ∨ n.val = 11 ∨ n.val = 12 ∨ n.val = 13 ∨ n.val = 14 ∨ n.val = 15 ∨ n.val = 16 ∨ n.val = 17 ∨ n.val = 18 ∨ n.val = 19 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> exact ⟨_, rfl, rfl⟩

#print axioms first_mut_empty
#print axioms four_as_list
#print axioms four_value_agrees
#print axioms V_bound
#print axioms V_four_zero
#print axioms small_power10_exact

end Feelite.NumberScale
