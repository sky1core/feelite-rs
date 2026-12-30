import DivisionValueBridges
import DivisionQuantum

namespace Feelite.DivisionEquiv

open Aeneas.Std (Result)

theorem inDomain_iff_kindValid (k : DivisionSpecIndependent.Kind) :
    DivisionSpec.InDomain k ↔ DivisionSpecIndependent.KindValid k := by
  cases k <;> rfl

theorem allowedResult_iff_allowed (a b : DivisionSpec.FixedExactDecimal)
    (k : DivisionSpecIndependent.Kind) (res : DivisionSpec.DivisionResult) (_hk : DivisionSpec.InDomain k) :
    DivisionSpec.AllowedResult a b k res ↔
      DivisionSpecIndependent.Allowed a b k res := by
  cases res with
  | Ok d =>
    simp [DivisionSpec.AllowedResult, DivisionSpec.HasRequiredValue, DivisionSpecIndependent.Allowed,
      exactValue_eq_value, requiredValue_iff]
  | Err e =>
    cases e with
    | ZeroDivisor =>
      simp [DivisionSpec.AllowedResult, DivisionSpec.AllowedError, DivisionSpecIndependent.Allowed,
        exactValue_eq_value]
    | NonTerminating =>
      cases k <;> simp [DivisionSpec.AllowedResult, DivisionSpec.AllowedError, DivisionSpecIndependent.Allowed,
        exactValue_eq_value, finiteDecimal_iff_isFiniteDecimal]
    | Unrepresentable =>
      simp only [DivisionSpec.AllowedResult, DivisionSpec.AllowedError, DivisionSpecIndependent.Allowed,
        exactValue_eq_value, requiredValue_iff, ← fitsStorage_iff_storable]
      constructor
      · rintro ⟨hb, hfinite, hstorage⟩
        exact ⟨hb, _, ⟨hfinite, rfl⟩, hstorage⟩
      · rintro ⟨hb, _, ⟨hfinite, rfl⟩, hstorage⟩
        exact ⟨hb, hfinite, hstorage⟩

open DivisionSpecIndependent DivisionSpec DivisionProof in
theorem outside_iff (kind : Kind) (x : ℚ) :
    RoundingOutOfRange kind x ↔ outsideRoundingRange kind x := by
  unfold DivisionSpecIndependent.RoundingOutOfRange
  simp only [DivisionEquiv.requiredValue_iff]
  cases kind with
  | Exact => simp [outsideRoundingRange]
  | Floor | Ceil =>
    norm_num [outsideRoundingRange, DivisionSpec.HasRequiredFiniteQuotient, exceedsTicks,
      DivisionCorePremises.capacity]
  | HalfEven s =>
    have capacity : (10 : ℚ) ^ (76 - (s.val : Int)) =
        ((10 ^ 76 : Nat) : ℚ) * 10 ^ (-(s.val : Int)) := by
      rw [sub_eq_add_neg, zpow_add₀ (by decide : (10 : ℚ) ≠ 0),
        Nat.cast_pow, Nat.cast_ofNat]
      rfl
    simp only [outsideRoundingRange, DivisionSpec.HasRequiredFiniteQuotient, true_and,
      exists_eq_left, exceedsTicks, capacity]

theorem divisionWithRoundingRange_iff_targetFor (f : DivisionSpec.Kernel) :
    DivisionProof.divisionWithRoundingRange f ↔ DivisionSpecIndependent.TargetFor f := by
  constructor
  · intro h a b k hk
    have hd := (inDomain_iff_kindValid k).2 hk
    obtain ⟨res, run, big, small⟩ := h a b k hd
    have range : DivisionSpecIndependent.RoundingOutOfRange k
        (DivisionSpecIndependent.value a / DivisionSpecIndependent.value b) ↔
        DivisionProof.outsideRoundingRange k (DivisionSpec.exactValue a / DivisionSpec.exactValue b) := by
      rw [exactValue_eq_value, exactValue_eq_value]
      exact outside_iff k _
    refine ⟨res, run, ?_,
      fun hs => (allowedResult_iff_allowed a b k (DivisionSpec.resultView res) hd).mp
        (small (fun b => hs (range.mpr b)))⟩
    intro hb
    have exceeded := big (range.mp hb)
    cases res with
    | Ok _ => cases exceeded
    | Err err => cases exceeded; rfl
  · intro h a b k hk
    have hd := (inDomain_iff_kindValid k).1 hk
    obtain ⟨res, run, big, small⟩ := h a b k hd
    have range : DivisionSpecIndependent.RoundingOutOfRange k
        (DivisionSpecIndependent.value a / DivisionSpecIndependent.value b) ↔
        DivisionProof.outsideRoundingRange k (DivisionSpec.exactValue a / DivisionSpec.exactValue b) := by
      rw [exactValue_eq_value, exactValue_eq_value]
      exact outside_iff k _
    refine ⟨res, run, ?_,
      fun hs => (allowedResult_iff_allowed a b k (DivisionSpec.resultView res) hk).mpr
        (small (fun b => hs (range.mp b)))⟩
    intro hb
    exact congrArg DivisionSpec.resultView (big (range.mpr hb))

theorem cohortTarget_iff_cohortTargetFor (f : DivisionSpec.Kernel) :
    DivisionSpec.CohortTarget f ↔ DivisionSpecIndependent.CohortTargetFor f := by
  constructor
  · intro h a a' b b' k hk ha hb
    have hd := (inDomain_iff_kindValid k).2 hk
    rw [← exactValue_eq_value, ← exactValue_eq_value] at ha hb
    exact h a a' b b' k hd ha hb
  · intro h a a' b b' k hk ha hb
    have hd := (inDomain_iff_kindValid k).1 hk
    rw [exactValue_eq_value, exactValue_eq_value] at ha hb
    exact h a a' b b' k hd ha hb

end Feelite.DivisionEquiv
