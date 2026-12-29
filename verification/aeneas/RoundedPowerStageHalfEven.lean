import RoundedPowerExtractedSpec

namespace Feelite.RoundedPowerStageHalfEven

open Aeneas.Std
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (RoundedPower)
open RoundedPowerExtracted (limbs)
open DivisionSpec (roundHalfEven)

def HalfEvenNearest (x : ℚ) (n : ℤ) : Prop := |x - n| < 1 / 2 ∨ (|x - n| = 1 / 2 ∧ Even n)

def Rounded (s : ℕ) (q r : ℚ) : Prop := ∃ n : ℤ, HalfEvenNearest (q * (10 : ℚ) ^ s) n ∧ r = (n : ℚ) / (10 : ℚ) ^ s

def Overflows (s : ℕ) (q : ℚ) : Prop := (10 : ℚ) ^ 38 ≤ |q| ∨ ∃ r, Rounded s q r ∧ (10 : ℚ) ^ 38 ≤ |r|

def Meets (s : ℕ) (q : ℚ) : RoundedPower → Prop
  | .Value c x => ¬ Overflows s q ∧ Rounded s q ((limbs c.val : ℚ) * (10 : ℚ) ^ x.val)
  | .Overflow => Overflows s q
  | .NeedsMorePrecision => True

private theorem nearest_iff (x : ℚ) (n : ℤ) : HalfEvenNearest x n ↔ n = roundHalfEven x := by
  let l := x.floor
  let d := x - (l : ℚ)
  let chooseLower : Prop := d < 1 / 2 ∨ (d = 1 / 2 ∧ l % 2 = 0)
  have flo : (l : ℚ) ≤ x := Int.floor_le x
  have fhi : x < (l : ℚ) + 1 := Int.lt_floor_add_one x
  have dl : 0 ≤ d := sub_nonneg.mpr flo
  have dh : d < 1 := by dsimp [d]; linarith
  have lower : HalfEvenNearest x l ↔ chooseLower := by
    unfold HalfEvenNearest chooseLower d
    rw [abs_of_nonneg dl, Int.even_iff]
  have odd : Even (l + 1) ↔ l % 2 ≠ 0 := by rw [Int.even_iff]; omega
  have upper : HalfEvenNearest x (l + 1) ↔ ¬ chooseLower := by
    unfold HalfEvenNearest
    rw [odd, Int.cast_add, Int.cast_one, show x - ((l : ℚ) + 1) = d - 1 by dsimp [d]; ring,
      abs_of_neg (sub_neg.mpr dh)]
    unfold chooseLower
    constructor
    · rintro (h | ⟨h, hp⟩)
      · rintro (h' | ⟨h', _⟩) <;> linarith
      · rintro (h' | ⟨_, h'⟩)
        · linarith
        · exact hp h'
    · intro h
      have hge : 1 / 2 ≤ d := le_of_not_gt fun h' => h (Or.inl h')
      rcases lt_or_eq_of_le hge with gt | eq
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, fun hp => h (Or.inr ⟨eq.symm, hp⟩)⟩
  change HalfEvenNearest x n ↔ n = (if chooseLower then l else l + 1)
  by_cases hn : n = l
  · subst n
    rw [lower]
    by_cases h : chooseLower
    · simp [h]
    · simp [h]
  · by_cases hn' : n = l + 1
    · subst n
      rw [upper]
      by_cases h : chooseLower
      · simp [h]
      · simp [h]
    · have hnlo : n < l ∨ l + 1 < n := by omega
      have none : ¬ HalfEvenNearest x n := by
        intro h
        have ha : |x - (n : ℚ)| ≤ 1 / 2 :=
          h.elim (fun h' => h'.le) (fun h' => h'.1.le)
        obtain ⟨a, b⟩ := abs_le.mp ha
        rcases hnlo with small | large
        · have z : n + 1 ≤ l := by omega
          have q : (n : ℚ) + 1 ≤ (l : ℚ) := by exact_mod_cast z
          linarith
        · have z : l + 2 ≤ n := by omega
          have q : (l : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast z
          linarith
      by_cases h : chooseLower <;> simp [h, none, hn, hn']

theorem rounded_iff (s : ℕ) (q r : ℚ) : Rounded s q r ↔ r = RoundedPowerSpec.rounded s q := by
  unfold Rounded RoundedPowerSpec.rounded RoundedPowerSpec.roundedUnits
  simp only [nearest_iff, exists_eq_left]

private theorem overflow_iff (s : ℕ) (q : ℚ) : Overflows s q ↔ RoundedPowerSpec.Overflows s q := by
  unfold Overflows RoundedPowerSpec.Overflows
  simp only [rounded_iff, exists_eq_left]

theorem meets_iff (s : ℕ) (q : ℚ) (rp : RoundedPower) :
    RoundedPowerExtracted.Meets s q rp ↔ Meets s q rp := by
  cases rp <;>
    simp only [RoundedPowerExtracted.Meets, Meets, overflow_iff, rounded_iff,
      RoundedPowerExtracted.fixedValue, RoundedPowerArithmetic.endpointValue]

theorem exact_power
    (base : fixed_exact.normalized.FixedExactDecimal) (power : U32) (inverse : Bool) :
    RoundedPowerExtracted.exactPower base.coefficient base.exponent power inverse =
      if inverse = true then (((limbs base.coefficient.val : ℚ) *
        (10 : ℚ) ^ base.exponent.val) ^ power.val)⁻¹
      else ((limbs base.coefficient.val : ℚ) * (10 : ℚ) ^ base.exponent.val) ^ power.val :=
  rfl

#print axioms meets_iff
#print axioms exact_power

end Feelite.RoundedPowerStageHalfEven
