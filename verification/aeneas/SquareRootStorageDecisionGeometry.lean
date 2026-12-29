import SquareRootStorageDecisionSpec

namespace Feelite.SquareRootStorageDecision

open SquareRootStorageDecisionSpec
open SquareRootMidpointSpec (Bracket Ready Nearest)

private theorem compare_mul_left {m : Nat} (positive : 0 < m) (x y : Nat) :
    compare (m * x) (m * y) = compare x y := by
  simp only [Nat.compare_eq_ite_lt, Nat.mul_lt_mul_left positive]

private theorem cross_compare {a b n d : Nat} (hb : 0 < b) (hd : 0 < d)
    (cross : n * b = a * d) (k z : Nat) :
    compare (k * n) (d * z) = compare (k * a) (b * z) := by
  have value : b * (k * n) = d * (k * a) := calc
    _ = k * (n * b) := by ac_rfl
    _ = k * (a * d) := congrArg (k * ·) cross
    _ = _ := by ac_rfl
  have square : b * (d * z) = d * (b * z) := by ac_rfl
  calc
    _ = compare (b * (k * n)) (b * (d * z)) := (compare_mul_left hb _ _).symm
    _ = compare (d * (k * a)) (d * (b * z)) := by rw [value, square]
    _ = _ := compare_mul_left hd _ _

private theorem square_le (d : Nat) {x y : Nat} (h : x ≤ y) : d * x ^ 2 ≤ d * y ^ 2 :=
  Nat.mul_le_mul_left d (Nat.pow_le_pow_left h 2)

private theorem square_lt {d x y : Nat} (hd : 0 < d) (h : x < y) :
    d * x ^ 2 < d * y ^ 2 :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide)) hd

theorem square_at_bracket {n d q y : Nat} (hd : 0 < d) (bracket : Bracket n d q)
    (root : n = d * y ^ 2) : y = q := by
  rcases lt_trichotomy y q with below | equal | above
  · exact (((square_lt hd below).trans_le bracket.1).ne root.symm).elim
  · exact equal
  · exact ((bracket.2.trans_le (square_le d (Nat.succ_le_of_lt above))).ne root).elim

private theorem fine_exact {a b n d q : Nat} {e : Bool} (hb : 0 < b) (hd : 0 < d)
    (cross : n * b = a * d) (ready : Ready n d q e) :
    e = true ↔ ∃ y : Nat, a = b * y ^ 2 := by
  have square (y : Nat) : n = d * y ^ 2 ↔ a = b * y ^ 2 := by
    have comparison := cross_compare hb hd cross 1 (y ^ 2)
    simp only [Nat.one_mul] at comparison
    simp only [← Nat.compare_eq_eq, comparison]
  constructor
  · intro exactFlag
    exact ⟨q, (square q).mp (ready.2.mp exactFlag)⟩
  · rintro ⟨y, hy⟩
    have root := (square y).mpr hy
    have equal := square_at_bracket hd ready.1 root
    exact ready.2.mpr (equal ▸ root)

private theorem nearest_of_cross {a b n d y : Nat} (hb : 0 < b) (hd : 0 < d)
    (cross : n * b = a * d) (nearest : Nearest n d y) : Nearest a b y := by
  have comparison := cross_compare hb hd cross 4
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← Nat.compare_ne_gt, comparison] using nearest.1
  · intro positive
    simpa only [← Nat.compare_ne_lt, comparison] using nearest.2.1 positive
  · intro tie
    apply nearest.2.2
    rcases tie with upper | ⟨positive, lower⟩
    · exact Or.inl (by simpa only [← Nat.compare_eq_eq, comparison] using upper)
    · refine Or.inr ⟨positive, ?_⟩
      symm
      simpa only [← Nat.compare_eq_eq, comparison] using lower.symm

private theorem nearest_exact {a b x y : Nat} (hb : 0 < b) (nearest : Nearest a b y)
    (root : a = b * x ^ 2) : y = x := by
  have doubled : 4 * a = b * (2 * x) ^ 2 := by
    rw [root, Nat.mul_pow]
    change 4 * (b * x ^ 2) = b * (4 * x ^ 2)
    ac_rfl
  rcases lt_trichotomy y x with below | equal | above
  · have h : b * (2 * y + 1) ^ 2 < b * (2 * x) ^ 2 := square_lt hb (by omega)
    exact ((doubled.symm ▸ h).not_ge nearest.1).elim
  · exact equal
  · have h : b * (2 * x) ^ 2 < b * (2 * y - 1) ^ 2 := square_lt hb (by omega)
    exact ((doubled.symm ▸ h).not_ge (nearest.2.1 (by omega))).elim

theorem geometry : GeometryStatement := by
  intro a b n d q e scaled ready
  have comparison (z : Nat) : compare n (d * z) = compare a (b * z) := by
    simpa only [Nat.one_mul] using cross_compare scaled.base scaled.fine scaled.value 1 z
  refine ⟨⟨?_, ?_⟩, ?_, fine_exact scaled.base scaled.fine scaled.value ready, ?_⟩
  · simpa only [← Nat.compare_ne_lt, comparison] using ready.1.1
  · simpa only [← Nat.compare_eq_lt, comparison] using ready.1.2
  · intro inexact
    have strict : d * q ^ 2 < n :=
      Nat.lt_of_le_of_ne ready.1.1 (fun eq => Bool.false_ne_true (inexact ▸ ready.2.mpr eq.symm))
    simpa only [← Nat.compare_eq_gt, comparison] using strict
  · intro y nearest
    have coarse := nearest_of_cross scaled.base scaled.fine scaled.value nearest
    exact ⟨coarse, nearest_exact scaled.base coarse⟩

end Feelite.SquareRootStorageDecision
