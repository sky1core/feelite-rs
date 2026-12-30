import PowerPrefixMultiplySpec
import RoundedPowerArithmetic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Indexes
import Mathlib.Algebra.BigOperators.Fin

namespace Feelite.RoundedPowerDecimalDigits

open Aeneas Aeneas.Std
open Feelite.RoundedPowerArithmetic (endpointValue endpointValue_shift)

theorem value_eq_ofDigits (digits : Slice U8) :
    PowerPrefixMultiplySpec.value digits = Nat.ofDigits 10 (digits.val.map (·.val)) := by
  unfold PowerPrefixMultiplySpec.value
  rw [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn]
  rw [Finset.sum_range]
  simp only [List.get_eq_getElem, List.getElem_map]
  have hlen : digits.val.length = (digits.val.map (fun b : U8 => b.val)).length := by simp
  refine Finset.sum_equiv (finCongr hlen) (by simp) ?_
  intro i _
  simp [PowerPrefixMultiplySpec.digit, i.isLt]

theorem split_before_nonzero {digits : List Nat} (positive : 0 < Nat.ofDigits 10 digits) :
    ∃ zeros head tail, 0 < head ∧ digits = List.replicate zeros 0 ++ (head :: tail) ∧
      zeros = (digits.takeWhile (· == 0)).length := by
  induction digits with
  | nil => simp at positive
  | cons x xs ih =>
    by_cases h : x = 0
    · subst x
      have nz : 0 < Nat.ofDigits 10 xs := by
        rw [Nat.ofDigits_cons, Nat.zero_add] at positive
        omega
      obtain ⟨n, d, ds, hp, hs, hn⟩ := ih nz
      refine ⟨n + 1, d, ds, hp, ?_, ?_⟩
      · simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons 0) hs
      · simpa only [List.takeWhile_cons, beq_self_eq_true, ite_true, List.length_cons] using
          congrArg (· + 1) hn
    · exact ⟨0, x, xs, Nat.pos_of_ne_zero h, rfl, by simp [h]⟩

theorem value_keep {n zeros head : Nat} {tail : List Nat}
    (cut : Nat.digits 10 n = List.replicate zeros 0 ++ (head :: tail))
    (headPositive : 0 < head) (exponent : Int) :
    let coefficient := Nat.ofDigits 10 (head :: tail)
    coefficient ≤ n ∧
      endpointValue coefficient (exponent + (zeros : Int)) = endpointValue n exponent ∧
      ¬ 10 ∣ coefficient := by
  dsimp
  have factor : n = 10 ^ zeros * Nat.ofDigits 10 (head :: tail) := by
    rw [← Nat.ofDigits_digits 10 n,cut, Nat.ofDigits_append, Nat.ofDigits_replicate_zero]
    simp
  have positive : 0 < 10 ^ zeros := by positivity
  have range : head < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10) (cut ▸ List.mem_append_right _ (List.mem_cons_self ..))
  refine ⟨?_, ?_, ?_⟩
  · calc
      Nat.ofDigits 10 (head :: tail) = 1 * Nat.ofDigits 10 (head :: tail) := by simp
      _ ≤ 10 ^ zeros * Nat.ofDigits 10 (head :: tail) :=
        Nat.mul_le_mul_right _ positive
      _ = n := factor.symm
  · rw [endpointValue_shift, Nat.mul_comm (Nat.ofDigits 10 (head :: tail)), ← factor]
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.ofDigits_mod_eq_head!]
    simpa [Nat.mod_eq_of_lt range] using Nat.ne_of_gt headPositive

def CanonicalAscii (bytes : List U8) (n : Nat) : Prop :=
  bytes.map (·.val) = (Nat.digits 10 n).reverse.map (fun d => 48 + d)

theorem decode_ascii_reverse {bytes : List U8} {n : Nat} (ascii : CanonicalAscii bytes n) :
    bytes.reverse.map (fun b => b.val - 48) = Nat.digits 10 n := by
  unfold CanonicalAscii at ascii
  calc
    _ = (bytes.reverse.map (·.val)).map (· - 48) := by simp [List.map_map, Function.comp_def]
    _ = _ := by
      rw [List.map_reverse, ascii, ← List.map_reverse, List.reverse_reverse, List.map_map]
      simp [Function.comp_def]

theorem ascii_digit_bounds {bytes : List U8} {n : Nat} {b : U8}
    (ascii : CanonicalAscii bytes n) (h : b ∈ bytes) :
    48 ≤ b.val ∧ b.val < 58 := by
  unfold CanonicalAscii at ascii
  have member := List.mem_map_of_mem (f := fun b : U8 => b.val) h
  rw [ascii] at member
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp member
  have decimal : d < 10 := Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hd)
  omega

theorem positive_of_kept {n zeros : Nat} (digits : Slice U8) (pos : 0 < n)
    (cut : Nat.digits 10 n = List.replicate zeros 0 ++ (digits.val.map (·.val))) :
    PowerPrefixMultiplySpec.Positive digits := by
  have nonempty : digits.val ≠ [] := by
    intro nil
    have zero := Nat.ofDigits_digits 10 n
    rw [cut, nil, List.map_nil, List.append_nil, Nat.ofDigits_replicate_zero] at zero
    omega
  have count := List.length_pos_iff.mpr nonempty
  refine ⟨count, ?_, ?_⟩
  · intro i
    unfold PowerPrefixMultiplySpec.digit
    split
    · rename_i hi
      apply Nat.digits_lt_base (by decide : 1 < 10)
      rw [cut]
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun b : U8 => b.val) (List.getElem_mem hi))
    · decide
  · have ri : digits.val.length - 1 < digits.val.length := by omega
    unfold PowerPrefixMultiplySpec.digit
    rw [dite_eq_left ri]
    have last := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt pos)
    have original : (Nat.digits 10 n).getLast? ≠ some 0 := by
      rw [List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt pos))]
      exact fun e => last (Option.some.inj e)
    rw [cut, List.getLast?_append, List.getLast?_map, List.getLast?_eq_some_getLast nonempty,
      Option.map_some, Option.some_or, List.getLast_eq_getElem] at original
    exact Nat.pos_of_ne_zero (fun e => original (congrArg some e))

theorem ascii_trim_count (bytes : List U8) (all : ∀ b ∈ bytes, 48 ≤ b.val) :
    (bytes.takeWhile (· == 48#u8)).length =
      ((bytes.map (fun b => b.val - 48)).takeWhile (· == 0)).length := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    have bound := all b (by simp)
    have rest := ih (fun v hv => all v (by simp [hv]))
    by_cases z : b = 48#u8
    · subst b
      simpa using rest
    · have nz : b.val - 48 ≠ 0 := by
        intro zero
        apply z
        exact UScalar.eq_of_val_eq (by change b.val = 48; omega)
      simp [z, nz]

theorem ascii_kept_digits {n : Nat} {bytes : List U8} (positive : 0 < n)
    (ascii : CanonicalAscii bytes n) :
    let zeros := (bytes.reverse.takeWhile (· == 48#u8)).length
    let kept := (bytes.take (bytes.length - zeros)).reverse.map (fun b => b.val - 48)
    ∃ head tail, 0 < head ∧ kept = head :: tail ∧
      Nat.digits 10 n = List.replicate zeros 0 ++ kept := by
  dsimp only
  let zeros := (bytes.reverse.takeWhile (· == 48#u8)).length
  let kept := (bytes.take (bytes.length - zeros)).reverse.map (fun b => b.val - 48)
  change ∃ head tail, 0 < head ∧ kept = head :: tail ∧
      Nat.digits 10 n = List.replicate zeros 0 ++ kept
  have count : zeros = ((Nat.digits 10 n).takeWhile (· == 0)).length := by
    unfold zeros
    rw [ascii_trim_count _ (fun b h => (ascii_digit_bounds ascii (List.mem_reverse.mp h)).1)]
    rw [decode_ascii_reverse ascii]
  have limit : zeros ≤ bytes.length := by
    simpa [zeros] using (List.takeWhile_sublist (l := bytes.reverse) (· == 48#u8)).length_le
  obtain ⟨k, head, tail, hpos, split, hk⟩ :=
    split_before_nonzero (digits := Nat.digits 10 n) (by simpa only [Nat.ofDigits_digits] using positive)
  have hkz : k = zeros := hk.trans count.symm
  rw [hkz] at split
  have shape : kept = (Nat.digits 10 n).drop zeros := by
    unfold kept
    rw [List.reverse_take, show bytes.length - (bytes.length - zeros) = zeros by omega,
      List.map_drop]
    rw [decode_ascii_reverse ascii]
  rw [split, List.drop_append, List.length_replicate, List.drop_replicate,
    Nat.sub_self, List.drop_zero, List.replicate_zero, List.nil_append] at shape
  exact ⟨head, tail, hpos, shape, by rwa [shape]⟩

#print axioms value_eq_ofDigits
#print axioms split_before_nonzero
#print axioms value_keep
#print axioms ascii_kept_digits
#print axioms positive_of_kept

end Feelite.RoundedPowerDecimalDigits
