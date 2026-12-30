import DivisionQuantumControl
import Mathlib.Tactic.Ring

namespace Feelite.QuantumModelArithmetic
open Feelite.DivisionCorePremises

theorem chunk_divmod (n d i k digits rem : Nat) (hd : 0 < d) (hr : rem < d)
    (hchunk : quotientRemainder n d i * 10^k = digits * d + rem) :
    quotientPrefix n d (i+k) = quotientPrefix n d i * 10^k + digits ∧
    quotientRemainder n d (i+k) = rem := by
  have hv := Nat.div_add_mod (n * 10^i) d
  have eq : n * 10^(i+k) = d * (quotientPrefix n d i * 10^k + digits) + rem := by
    calc
      _ = (n * 10^i) * 10^k := by rw [pow_add, Nat.mul_assoc]
      _ = (d * quotientPrefix n d i + quotientRemainder n d i) * 10^k := by simpa only [quotientPrefix, quotientRemainder] using congrArg (· * 10^k) hv.symm
      _ = d * (quotientPrefix n d i * 10^k) + quotientRemainder n d i * 10^k := by ring
      _ = _ := by rw [hchunk]; ring
  constructor
  · simp only [quotientPrefix, eq, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  · simp only [quotientRemainder, eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

theorem exact_chunk_stays_exact {n d i j : Nat} (hij : i ≤ j)
    (h : quotientRemainder n d i = 0) :
    quotientRemainder n d j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have dvd : d ∣ n * 10^i := Nat.dvd_of_mod_eq_zero h
  unfold quotientRemainder
  rw [pow_add, ← Nat.mul_assoc]
  exact Nat.mod_eq_zero_of_dvd (dvd.mul_right _)

theorem prefix_mono (n d : Nat) : Monotone (quotientPrefix n d) := by
  intro i j h
  unfold quotientPrefix
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

theorem nonzero_before_chunk_end {n d i k digits rem : Nat} (hd : 0 < d) (hk : 0 < k)
    (hr : rem < d)
    (hchunk : quotientRemainder n d i * 10^k = digits * d + rem)
    (last : rem ≠ 0 ∨ digits % 10 ≠ 0) :
    ∀ j < i+k, quotientRemainder n d j ≠ 0 := by
  obtain ⟨hquo, hrem⟩ := chunk_divmod n d i k digits rem hd hr hchunk
  intro j hj zero
  rcases last with hn | hn
  · exact hn (hrem ▸ exact_chunk_stays_exact hj.le zero)
  · have hz := exact_chunk_stays_exact (show j ≤ i+(k-1) by omega) zero
    have e : i+k = i+(k-1)+1 := by omega
    have prior := chunk_divmod n d (i+(k-1)) 1 0 0 hd hd (by simp [hz])
    have same : quotientPrefix n d i * 10^k + digits =
        quotientPrefix n d (i+(k-1)) * 10 := by
      rw [← hquo, e, prior.1]
      simp
    have hpow : 10 ∣ 10^k := dvd_pow_self _ (by omega)
    have lhs : 10 ∣ quotientPrefix n d i * 10^k := hpow.mul_left _
    have rhs : 10 ∣ quotientPrefix n d i * 10^k + digits := by
      rw [same]
      exact dvd_mul_left _ _
    exact hn (Nat.mod_eq_zero_of_dvd (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub rhs lhs))

private theorem stopWitness (n d steps : Nat) :
    ∃ j, j = steps ∨ quotientRemainder n d j = 0 := ⟨steps, Or.inl rfl⟩

theorem first_stop_exact (n d steps i : Nat) (hle : i ≤ steps)
    (hstop : i = steps ∨ quotientRemainder n d i = 0)
    (hprefix : ∀ j < i, quotientRemainder n d j ≠ 0) :
    ∀ h : ∃ j, j = steps ∨ quotientRemainder n d j = 0, Nat.find h = i := by
  intro h
  apply Nat.le_antisymm (Nat.find_min' h hstop)
  by_contra hn
  have hi : Nat.find h < i := Nat.lt_of_not_ge hn
  rcases Nat.find_spec h with ht | hz
  · omega
  · exact hprefix _ hi hz

theorem fields_at_fitting_stop (n d i : Nat) {delta quantum : Int}
    (hq : quantum ≤ delta) (hi : i ≤ (delta - quantum).toNat)
    (hs : i = (delta - quantum).toNat ∨ quotientRemainder n d i = 0)
    (hp : ∀ j < i, quotientRemainder n d j ≠ 0)
    (fit : quotientPrefix n d i < capacity) :
    quantumFields n d delta quantum =
      some ⟨quotientPrefix n d i, delta - (i : Int),
         compare (2 * quotientRemainder n d i) d, quotientRemainder n d i != 0⟩ := by
  have stop := first_stop_exact n d _ i hi hs hp (stopWitness n d _)
  unfold quantumFields
  rw [ite_eq_right (not_lt.mpr hq)]
  change (if quotientPrefix n d (Nat.find (stopWitness n d _)) < capacity then _ else _) = _
  rw [stop]
  exact ite_eq_left fit

theorem fields_reject_chunk_overflow (n d i : Nat) {delta quantum : Int}
    (hq : quantum ≤ delta) (hi : i ≤ (delta - quantum).toNat)
    (hp : ∀ j < i, quotientRemainder n d j ≠ 0)
    (wide : capacity ≤ quotientPrefix n d i) :
    quantumFields n d delta quantum = none := by
  let steps := (delta - quantum).toNat
  let witness := stopWitness n d steps
  have later : i ≤ Nat.find witness := by
    by_contra! h
    rcases Nat.find_spec witness with hend | hz
    · omega
    · exact hp _ h hz
  have hw := wide.trans (prefix_mono n d later)
  unfold quantumFields
  rw [ite_eq_right (not_lt.mpr hq)]
  change (if quotientPrefix n d (Nat.find witness) < capacity then _ else _) = _
  exact ite_eq_right (not_lt.mpr hw)

#print axioms fields_at_fitting_stop
#print axioms fields_reject_chunk_overflow
end Feelite.QuantumModelArithmetic
