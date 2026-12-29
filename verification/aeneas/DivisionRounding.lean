import BoundarySpec

namespace Feelite.DivisionPrecision

open BoundarySpec

private theorem nearest (z : ℚ) : ∃ n, HalfEvenNearest z n := by
  let m := ⌊z⌋
  have lo : (m : ℚ) ≤ z := Int.floor_le _
  have hi : z < (m : ℚ) + 1 := Int.lt_floor_add_one _
  rcases lt_trichotomy (z - m) (1 / 2 : ℚ) with h | h | h
  · exact ⟨m, Or.inl (abs_lt.mpr ⟨by linarith, h⟩)⟩
  · by_cases even : Even m
    · exact ⟨m, Or.inr ⟨by rw [h, abs_of_pos (by norm_num)], even⟩⟩
    · refine ⟨m + 1, Or.inr ⟨?_, ?_⟩⟩
      · rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith)]
        linarith
      · rw [Int.even_iff] at even ⊢
        omega
  · refine ⟨m + 1, Or.inl ?_⟩
    rw [Int.cast_add, Int.cast_one, abs_lt]
    constructor <;> linarith

theorem quotient_exists (kind : DivisionKind) (q : ℚ) (finite : kind = .Exact → Terminating q) :
    ∃ r, Quotient kind q r := by
  cases kind with
  | Exact => exact ⟨q, finite rfl, rfl⟩
  | Floor => exact ⟨(⌊q⌋ : ℚ), rfl⟩
  | Ceil => exact ⟨(⌈q⌉ : ℚ), rfl⟩
  | HalfEven s =>
    obtain ⟨n, hn⟩ := nearest (q * 10 ^ s.val)
    exact ⟨n / 10 ^ s.val, n, hn, rfl⟩

end Feelite.DivisionPrecision
