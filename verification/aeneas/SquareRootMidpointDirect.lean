import SquareRootMidpointSpec
import Mathlib.Tactic.Ring

namespace Feelite.SquareRootMidpoint

open Aeneas Aeneas.Std
open SquareRootMidpointSpec

private theorem compare_scaled (factor x y : Nat) (h : 0 < factor) :
    compare (factor * x) (factor * y) = compare x y := by
  simp only [Nat.compare_eq_ite_lt, Nat.mul_lt_mul_left h]

private theorem compare_shifted (base x y : Nat) :
    compare (base + x) (base + y) = compare x y := by
  simp only [Nat.compare_eq_ite_lt, Nat.add_lt_add_iff_left]

private theorem compare_with_tail (x y scale tail : Nat) (hTail : tail < scale) :
    (if compare x y = .eq ∧ tail ≠ 0 then .gt else compare x y) =
      compare (x * scale + tail) (y * scale) := by
  cases h : compare x y with
  | lt =>
    have hNext := Nat.mul_le_mul_right scale (Nat.succ_le_of_lt (Nat.compare_eq_lt.mp h))
    rw [Nat.succ_mul] at hNext
    have hOrder : x * scale + tail < y * scale := by omega
    simp [Nat.compare_eq_lt.mpr hOrder]
  | eq =>
    have hEqual := Nat.compare_eq_eq.mp h
    subst y
    by_cases hZero : tail = 0
    · simp [hZero]
    · have hOrder : x * scale < x * scale + tail := by omega
      simp [hZero, Nat.compare_eq_gt.mpr hOrder]
  | gt =>
    have hScaled := Nat.mul_lt_mul_of_pos_right (Nat.compare_eq_gt.mp h)
      (Nat.zero_lt_of_lt hTail)
    have hOrder : y * scale < x * scale + tail := by omega
    simp [Nat.compare_eq_gt.mpr hOrder]

private theorem refine_equal (d r : U128) (b : U64) (k a : Nat) (sticky : Bool)
    (leading : AggregateDecimalDownshiftSpec.Leading k a b.val sticky) :
    refineSide .eq d r b sticky = compare (4 * (r.val * 10 ^ k + a)) (d.val * 10 ^ k) := by
  obtain ⟨tail, hParts, hTail, hSticky⟩ := leading
  let scale : Nat := 10 ^ k
  change 100 * a = b.val * scale + tail at hParts
  have hLeft : 100 * (4 * (r.val * scale + a)) =
      4 * ((100 * r.val + b.val) * scale + tail) := by
    calc
      _ = 4 * (100 * r.val * scale + 100 * a) := by ring
      _ = _ := by rw [hParts]; ring
  have hRight : 100 * (d.val * scale) = 4 * (25 * d.val * scale) := by ring
  calc
    _ = compare ((100 * r.val + b.val) * scale + tail) (25 * d.val * scale) := by
      simp only [refineSide,
        show 400 * r.val + 4 * b.val = 4 * (100 * r.val + b.val) by omega,
        show 100 * d.val = 4 * (25 * d.val) by omega, compare_scaled 4 _ _ (by decide),
        hSticky, decide_eq_true_eq]
      exact compare_with_tail _ _ scale tail hTail
    _ = compare (100 * (4 * (r.val * scale + a))) (100 * (d.val * scale)) := by
      rw [hLeft, hRight, compare_scaled 4 _ _ (by decide)]
    _ = _ := compare_scaled 100 _ _ (by decide)

theorem direct : DirectStatement := by
  intro d r b k a sticky parts u q t hu
  have hr : r.val < 2 ^ 128 := by
    simpa only [UScalarTy.U128_numBits_eq] using r.hBounds
  have hb : b.val < 2 ^ 64 := by
    simpa only [UScalarTy.U64_numBits_eq] using b.hBounds
  have hd : d.val < 2 ^ 128 := by
    simpa only [UScalarTy.U128_numBits_eq] using d.hBounds
  refine ⟨by omega, by omega, ?_⟩
  let scale : Nat := 10 ^ k
  let divisor : Nat := d.val * scale
  have hScale : 0 < scale := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have hDivisor : 0 < divisor :=
    (Nat.mul_pos_iff_of_pos_right hScale).mpr (Nat.zero_lt_of_lt parts.remainder)
  have hFraction : r.val * scale + a < divisor := by
    have hNext := Nat.mul_le_mul_right scale (Nat.succ_le_of_lt parts.remainder)
    rw [Nat.succ_mul] at hNext
    have ha : a < scale := parts.tail
    change r.val * scale + a < d.val * scale
    omega
  have hLeft : 4 * num u d r k a =
      4 * q ^ 2 * divisor + (4 * t * divisor + 4 * (r.val * scale + a)) := by
    rw [num, hu]
    dsimp [divisor, scale]
    ring
  have hRight : den d k * (2 * q + 1) ^ 2 =
      4 * q ^ 2 * divisor + (4 * q * divisor + divisor) := by
    unfold den
    dsimp [divisor, scale]
    ring
  rw [hLeft, hRight, compare_shifted]
  cases h : compare t q with
  | lt =>
    have ht := Nat.compare_eq_lt.mp h
    have hGap := Nat.mul_le_mul_right divisor (show 4 * t + 4 ≤ 4 * q by omega)
    rw [Nat.add_mul] at hGap
    change .lt = compare _ _
    exact (Nat.compare_eq_lt.mpr (by omega)).symm
  | eq =>
    have ht := Nat.compare_eq_eq.mp h
    subst t
    rw [compare_shifted]
    exact refine_equal d r b k a sticky parts.leading
  | gt =>
    have ht := Nat.compare_eq_gt.mp h
    have hGap := Nat.mul_lt_mul_of_pos_right (show 4 * q + 1 < 4 * t by omega) hDivisor
    rw [Nat.add_mul, Nat.one_mul] at hGap
    change .gt = compare _ _
    exact (Nat.compare_eq_gt.mpr (by omega)).symm

end Feelite.SquareRootMidpoint
