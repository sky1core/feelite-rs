import SumSpanRejectionSpec
import SumDecimalAlignmentShift

namespace Feelite.SumSpanRejection

open Aeneas Aeneas.Std
open SumSpanRejectionSpec
open feelite_decnum.fixed_exact.normalized
open private gap_returns from SumDecimalAlignmentShift

theorem gap : GapStatement := by
  intro lo hi ordered
  obtain ⟨d, call, difference⟩ := gap_returns hi lo
  have magnitude : (d.val.natAbs : Int) = d.val :=
    Int.natAbs_of_nonneg (by omega)
  have lower : -(2 ^ 63 : Int) ≤ lo.val := lo.hBounds.1
  have upper : hi.val < (2 ^ 63 : Int) := hi.hBounds.2
  have bound : d.val.natAbs < 2 ^ 64 := by omega
  let k := U128.ofNatCore d.val.natAbs (by
    change d.val.natAbs < 2 ^ 128
    omega)
  have hk : k.val = d.val.natAbs := U128.ofNatCore_val_eq _
  refine ⟨k, ⟨⟨d, call, difference, hk⟩, ?_, ?_⟩⟩
  · rw [hk, magnitude, difference]
    omega
  · simpa only [hk] using bound

private theorem padding_threshold (p : U128) (room : p.val + 78 < 2 ^ 128) :
    (core.num.U128.saturating_add p 78#u128).val = p.val + 78 := by
  change min (UScalar.max .U128) (p.val + 78) % (2 ^ 128) = _
  have noSaturation : p.val + 78 ≤ UScalar.max .U128 := by
    rw [UScalar.max_def]
    change p.val + 78 ≤ 2 ^ 128 - 1
    omega
  rw [min_eq_right noSaturation, Nat.mod_eq_of_lt room]

private theorem separated_exact (k m p : U128) (room : p.val + 78 < 2 ^ 128) :
    separated_exact_sum_cannot_fit k m p =
      .ok (decide (m.val ≤ k.val ∧ p.val + 78 ≤ k.val)) := by
  unfold separated_exact_sum_cannot_fit
  by_cases lower : m.val ≤ k.val
  · rw [ite_eq_left (show k ≥ m from lower)]
    simp only [Std.lift, Std.bind_ok]
    change Result.ok (decide ((core.num.U128.saturating_add p 78#u128).val ≤ k.val)) = _
    rw [padding_threshold p room]
    simp only [lower, true_and]
  · rw [ite_eq_right (show ¬ k ≥ m from lower)]
    simp only [lower, false_and, decide_false]

theorem decision : DecisionStatement := by
  constructor
  · intro k
    unfold separated_fixed_sum_cannot_fit
    rw [separated_exact k 78#u128 0#u128 (by decide)]
    change Result.ok (decide (78 ≤ k.val ∧ 78 ≤ k.val)) = _
    simp only [and_self]
  · intro k m p room
    exact ⟨_, separated_exact k m p room, decide_eq_true_iff⟩

end Feelite.SumSpanRejection
