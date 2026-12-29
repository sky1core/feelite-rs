import DecimalStorage

namespace Feelite.DecimalStorage

theorem endpoints :
    Fits 76 ((10 : ℚ) ^ 76 - 1) ∧ Fits 76 ((10 : ℚ) ^ (-76 : ℤ)) ∧
    Fits 76 ((10 : ℚ) ^ 38 - 1 + (10 : ℚ) ^ (-38 : ℤ)) :=
  ⟨⟨10 ^ 76 - 1, 0, by decide, by decide, by norm_num⟩,
   ⟨1, 76, by decide, by decide, by norm_num⟩,
   ⟨10 ^ 76 - 10 ^ 38 + 1, 38, by decide, by decide, by norm_num⟩⟩

theorem outside :
    ¬ Fits 76 ((10 : ℚ) ^ 76) ∧ ¬ Fits 76 ((10 : ℚ) ^ (-77 : ℤ)) ∧
    ¬ Fits 76 ((10 : ℚ) ^ 38 + (10 : ℚ) ^ (-38 : ℤ)) := by
  refine ⟨fun h => (magnitude_lt h).not_ge (le_abs_self _), ?_, ?_⟩
  · intro h
    have p := ((normalized (m := 1) (t := -77) (by decide) 76).mp
      (by simpa using h)).2.1
    omega
  · intro h
    have eq : (10 : ℚ) ^ 38 + (10 : ℚ) ^ (-38 : ℤ) =
        ((10 ^ 76 + 1 : ℤ) : ℚ) * 10 ^ (-38 : ℤ) := by norm_num
    rw [eq] at h
    exact (by decide : ¬ (10 ^ 76 + 1 : ℤ).natAbs < 10 ^ 76)
      (((normalized (by decide : ¬ (10 : ℤ) ∣ 10 ^ 76 + 1) 76).mp h).1)

#print axioms endpoints
#print axioms outside

end Feelite.DecimalStorage
