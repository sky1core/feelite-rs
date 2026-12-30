import TranscendentalIntervalKernelCore

/-!
The chain of mathematical facts between the scaled input of `decimal_exp` and its rounded
result, for an input of magnitude below 100. The assembly over the extracted functions
instantiates the hypotheses and reads off the preconditions of each step.
-/

namespace Feelite.TranscendentalIntervalKernelPipe

open DivisionCorePremises (capacity)
open TranscendentalIntervalKernelMath
open TranscendentalIntervalKernelSpec (V cap halfEven)
open TranscendentalIntervalKernelCore
open feelite_decnum.fixed_exp_log (LN10)

/-- Preconditions of the reduction loop. -/
theorem reduce_ready {c : ℕ} {e : ℤ} {x L : NI} (hx : Scaled c e x) (hm : mag c e < 100)
    (hL : Ln10 L) : 0 < L.hi ∧ L.lo ≤ L.hi ∧ x.lo ≤ x.hi ∧ x.lo < 1000 * L.hi := by
  obtain ⟨_, hxo, _, hxb⟩ := scaled_facts hx hm
  have hn := ln10_numeric
  have hUp := U_pos
  have h1 := hL.lo
  have h2 := hL.hi
  refine ⟨by omega, by omega, hxo, by omega⟩

theorem exp_neg_split (r : ℝ) (k : ℕ) :
    Real.exp (-r) * 10 ^ k = Real.exp (-(r - k * Real.log 10)) := by
  have h := exp_split r k
  have hp : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  rw [Real.exp_neg, Real.exp_neg, h, mul_inv, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]

theorem two_mul_le_halfEven (n t : ℕ) (ht : 0 < t) : 2 * n ≤ 2 * halfEven n t * t + t := by
  have hdm := Nat.div_add_mod n t
  have hlt := Nat.mod_lt n ht
  unfold halfEven AggregateDecimalDownshiftSpec.rounded
  split_ifs with h
  · have e : 2 * (n / t + 1) * t = 2 * (t * (n / t)) + 2 * t := by ring
    rw [e]; omega
  · unfold AggregateDecimalDownshiftSpec.up at h
    simp only [decide_eq_true_eq, not_or] at h
    have e : 2 * (n / t) * t = 2 * (t * (n / t)) := by ring
    rw [e]; omega

/-- Without the overflow branch the exact result exceeds the limit by at most the width of
the enclosure. -/
theorem not_overflow_bound {m : NI} {ξ τ : ℝ} {k s : ℕ} (henc : Encl m (Real.exp ξ))
    (hk : k ≤ 37) (hs : s ≤ 38) (hw : m.hi ≤ m.lo + 69138)
    (hτ : τ = Real.exp ξ * 10 ^ k * 10 ^ s)
    (h : ¬ 10 ^ (38 + s) ≤ halfEven m.lo (10 ^ (100 - k - s))) :
    τ ≤ (10 : ℝ) ^ (38 + s) - 1 / 2 + 69138 / 10 ^ (63 - s) := by
  set t := 10 ^ (100 - k - s) with ht
  have htpos : 0 < t := by positivity
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  have hprod : (10 : ℝ) ^ k * 10 ^ s * ((t : ℕ) : ℝ) = U := by
    rw [ht, U_cast]; push_cast
    rw [← pow_add, ← pow_add, ← zpow_natCast]
    congr 1
    push_cast
    omega
  have hτt : τ * t = Real.exp ξ * U := by rw [hτ, ← hprod]; ring
  have hhi : τ * t ≤ (m.hi : ℝ) := by rw [hτt]; exact henc.2
  have hwR : (m.hi : ℝ) ≤ (m.lo : ℝ) + 69138 := by exact_mod_cast hw
  have hH : halfEven m.lo t + 1 ≤ 10 ^ (38 + s) := by omega
  have hHR : ((halfEven m.lo t : ℕ) : ℝ) + 1 ≤ (10 : ℝ) ^ (38 + s) := by exact_mod_cast hH
  have h2 : (2 : ℝ) * m.lo ≤ 2 * (halfEven m.lo t : ℝ) * t + t := by
    exact_mod_cast two_mul_le_halfEven m.lo t htpos
  have hmain : τ * t ≤ ((10 : ℝ) ^ (38 + s) - 1 / 2) * t + 69138 := by nlinarith
  have h63 : (10 : ℝ) ^ (63 - s) ≤ (t : ℝ) := by
    rw [ht]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h63pos : (0 : ℝ) < (10 : ℝ) ^ (63 - s) := by positivity
  have hdiv : (69138 : ℝ) / t ≤ 69138 / 10 ^ (63 - s) :=
    div_le_div_of_nonneg_left (by norm_num) h63pos h63
  have hτle : τ ≤ (10 : ℝ) ^ (38 + s) - 1 / 2 + 69138 / t := by
    rw [← sub_le_iff_le_add', le_div_iff₀ htR]
    linarith
  linarith

/-- All facts needed after the reduction loop. `τ₊` and `τ₋` are the exact results for a
positive and a negative input in units of `10^-s`. -/
theorem after_reduction {c : ℕ} {e : ℤ} {x L : NI} {k a b s : ℕ}
    (hx : Scaled c e x) (hm : mag c e < 100) (hL : Ln10 L) (hr : Reduced x L k a b)
    (hs : s ≤ 38) :
    k ≤ 43 ∧ a ≤ b ∧ b ≤ 3 * U ∧
    (38 ≤ k → (10 : ℝ) ^ (38 + s) - 1 / 2 ≤ Real.exp (mag c e) * 10 ^ s) ∧
    (k ≤ 37 →
      (10 ^ (38 + s) ≤ halfEven (expReduced ⟨a, b⟩ 128).lo (10 ^ (100 - k - s)) →
        (10 : ℝ) ^ (38 + s) - 1 / 2 ≤ Real.exp (mag c e) * 10 ^ s) ∧
      (¬ 10 ^ (38 + s) ≤ halfEven (expReduced ⟨a, b⟩ 128).lo (10 ^ (100 - k - s)) →
        up (expReduced ⟨a, b⟩ 128).hi (10 ^ (100 - k - s)) - 2 ≤
          halfEven (expReduced ⟨a, b⟩ 128).lo (10 ^ (100 - k - s)) ∧
        (expReduced ⟨a, b⟩ 128).lo / 10 ^ (100 - k - s) + 2 < capacity ∧
        (∀ j : ℕ, up (expReduced ⟨a, b⟩ 128).hi (10 ^ (100 - k - s)) - 2 ≤ j →
          j ≤ (expReduced ⟨a, b⟩ 128).lo / 10 ^ (100 - k - s) + 2 →
          |(j : ℝ) - Real.exp (mag c e) * 10 ^ s| ≤ 2) ∧
        Real.exp (mag c e) * 10 ^ s ≤ (10 : ℝ) ^ (38 + s) - 1 / 2 + 69138 / 10 ^ (63 - s))) ∧
    (0 < (expReduced ⟨a, b⟩ 128).lo ∧ 0 < (expReduced ⟨a, b⟩ 128).hi ∧
      (divBy ⟨U, U⟩ (expReduced ⟨a, b⟩ 128)).lo < cap ∧
      (divBy ⟨U, U⟩ (expReduced ⟨a, b⟩ 128)).hi < cap ∧
      up (divBy ⟨U, U⟩ (expReduced ⟨a, b⟩ 128)).hi (10 ^ (100 + k - s)) - 2 ≤
        halfEven (divBy ⟨U, U⟩ (expReduced ⟨a, b⟩ 128)).lo (10 ^ (100 + k - s)) ∧
      (divBy ⟨U, U⟩ (expReduced ⟨a, b⟩ 128)).lo / 10 ^ (100 + k - s) + 2 < capacity ∧
      ∀ j : ℕ, up (divBy ⟨U, U⟩ (expReduced ⟨a, b⟩ 128)).hi (10 ^ (100 + k - s)) - 2 ≤ j →
        j ≤ (divBy ⟨U, U⟩ (expReduced ⟨a, b⟩ 128)).lo / 10 ^ (100 + k - s) + 2 →
        |(j : ℝ) - Real.exp (-mag c e) * 10 ^ s| ≤ 2) := by
  obtain ⟨henc, hxo, hxw, hxb⟩ := scaled_facts hx hm
  obtain ⟨hk, hencξ, h0, h3, hle, hb, hw⟩ := reduced_facts hL hr henc hxo hxw hxb
  obtain ⟨hmenc, hmlo, hmo, _, hmw⟩ := series_facts hencξ h0 h3 hle hb hw
  have hsplit := exp_split (mag c e) k
  refine ⟨hk, hle, hb, ?_, ?_, ?_⟩
  · intro h38
    rw [hsplit]
    exact many_decades h0 h38 s
  · intro h37
    obtain ⟨hov, hval⟩ := positive_round (τ := Real.exp (mag c e) * 10 ^ s) hmenc h37 hs hmw
      (by rw [hsplit])
    refine ⟨hov, fun hno => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hval hno
    exact ⟨h1, h2, h3, not_overflow_bound hmenc h37 hs hmw (by rw [hsplit]) hno⟩
  · have hτ : Real.exp (-mag c e) * 10 ^ s * 10 ^ k =
        Real.exp (-(mag c e - k * Real.log 10)) * 10 ^ s := by
      rw [← exp_neg_split (mag c e) k]; ring
    exact negative_round hmenc hmlo hmo hmw hk hs hτ

/-- A magnitude of at least 100. -/
theorem large {r : ℝ} (h : 100 ≤ r) {s : ℕ} (hs : s ≤ 38) :
    (10 : ℝ) ^ (38 + s) - 1 / 2 ≤ Real.exp r * 10 ^ s ∧
      |((0 : ℕ) : ℝ) - Real.exp (-r) * 10 ^ s| ≤ 2 :=
  ⟨big_positive h s, big_negative h hs⟩

#print axioms after_reduction
#print axioms large

end Feelite.TranscendentalIntervalKernelPipe
