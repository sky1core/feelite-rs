import DivisionExact
import DivisionHalfEven

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum feelite_decnum.fixed_division

private theorem outcome_nonzero (c : Contracts) (a b : FixedExactDecimal)
    (kind : CompactDivisionKind) (dom : InDomain kind)
    (ha : exactValue a ≠ 0) (hb : exactValue b ≠ 0) :
    ∃ r, run a b kind = .ok r ∧ checkedQuotient a b kind (resultView r) ∧
      (∀ stored, r = .Ok stored →
        NormalizationTrace (requiredValue kind (exactValue a / exactValue b)) r) := by
  cases kind with
  | Exact =>
    obtain ⟨r, run, result, norm⟩ := divide_fixed_exact_nonzero c a b ha hb
    exact ⟨r, run, ⟨False.elim, fun _ => result⟩, norm⟩
  | Floor =>
    obtain ⟨r, h, p⟩ := divide_fixed_directed_nonzero c a b true ha hb
    exact ⟨r, h, rounded_nonzero_allowed a b .Floor (Or.inl rfl) hb r p⟩
  | Ceil =>
    obtain ⟨r, h, p⟩ := divide_fixed_directed_nonzero c a b false ha hb
    exact ⟨r, h, rounded_nonzero_allowed a b .Ceil (Or.inr (Or.inl rfl)) hb r p⟩
  | HalfEven scale =>
    obtain ⟨r, h, p⟩ := divide_fixed_half_even_nonzero c a b scale dom ha hb
    exact ⟨r, h, rounded_nonzero_allowed a b (.HalfEven scale) (Or.inr (Or.inr ⟨scale, rfl⟩))
      hb r p⟩

private theorem allowed_preserved_by_value {a a' b b' : FixedExactDecimal} {kind : CompactDivisionKind}
    (ha : exactValue a = exactValue a') (hb : exactValue b = exactValue b')
    {r : DivisionResult} (h : AllowedResult a' b' kind r) : AllowedResult a b kind r := by
  cases r with
  | Ok stored => simpa only [AllowedResult, HasRequiredValue, ha, hb] using h
  | Err error => cases error <;> simpa only [AllowedResult, AllowedError, ha, hb] using h

private theorem ok_conflicts_with_error {a b : FixedExactDecimal} {kind : CompactDivisionKind}
    {stored : FixedExactDecimal} (h : AllowedResult a b kind (.Ok stored))
    {error : CompactDivisionError} (err : AllowedResult a b kind (.Err error)) : False := by
  cases error with
  | ZeroDivisor => exact h.1 err
  | Unrepresentable => exact err.2.2 ((stored_iff_fits _).1 ⟨stored, h.2.2⟩)
  | NonTerminating =>
    cases kind with
    | Exact => exact err.2 h.2.1
    | _ => exact err.2

private theorem allowed_error_unique {a b : FixedExactDecimal} {kind : CompactDivisionKind}
    {error error' : CompactDivisionError}
    (h : AllowedResult a b kind (.Err error)) (h' : AllowedResult a b kind (.Err error')) :
    error = error' := by
  cases kind <;> cases error <;> cases error' <;>
    simp_all [AllowedResult, AllowedError, HasRequiredFiniteQuotient]

private theorem normalizer_unique (c : Contracts) {value : ℚ} {r r' : RawDivisionResult}
    (h : NormalizationTrace value r) (h' : NormalizationTrace value r') : r = r' := by
  obtain ⟨n, e, negative, nd, nv, nr⟩ := h
  obtain ⟨n', e', negative', nd', nv', nr'⟩ := h'
  have same := result_cohort c nd nd' (nv.trans nv'.symm)
  exact Result.ok_injective (nr.symm.trans (same.trans nr'))

theorem cohort_holds (c : Contracts) :
    CohortTarget run := by
  intro a a' b b' kind dom av bv
  by_cases bzero : exactValue b = 0
  · have h := (divide_fixed_by_zero c a b kind bzero).1
    have h' := (divide_fixed_by_zero c a' b' kind (bv.symm.trans bzero)).1
    exact ⟨_, _, h, h', rfl⟩
  have bnonzero' : exactValue b' ≠ 0 := fun h => bzero (bv.trans h)
  by_cases azero : exactValue a = 0
  · have azero' := av.symm.trans azero
    have zero : ∀ x y, exactValue x = 0 → exactValue y ≠ 0 →
        run x y kind = .ok (.Ok fixed_exact.normalized.ExactDecimal.ZERO) := by
      intro x y xzero ynonzero
      obtain ⟨u, hu, _, _, _, trimU, contentsU⟩ := operand_correct c x
      obtain ⟨v, hv, _, _, _, trimV, contentsV⟩ := operand_correct c y
      simp only [run, withOperands, hu, hv, Std.bind_ok, wide.divide_fixed,
        operand_is_zero trimU contentsU, operand_is_zero trimV contentsV, xzero, ynonzero,
        decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    exact ⟨_, _, zero a b azero bzero, zero a' b' azero' bnonzero', rfl⟩
  have anonzero' : exactValue a' ≠ 0 := fun h => azero (av.trans h)
  obtain ⟨r, hr, allowed, norm⟩ := outcome_nonzero c a b kind dom azero bzero
  obtain ⟨r', hr', allowed', norm'⟩ := outcome_nonzero c a' b' kind dom anonzero' bnonzero'
  have raised : outsideRoundingRange kind (exactValue a / exactValue b) ↔
      outsideRoundingRange kind (exactValue a' / exactValue b') := by rw [av, bv]
  by_cases out : outsideRoundingRange kind (exactValue a / exactValue b)
  · exact ⟨r, r', hr, hr', by
      cases r <;> cases r' <;> simp_all [resultView, checkedQuotient]⟩
  have sameAllowed := allowed_preserved_by_value av bv (allowed'.2 (raised.not.mp out))
  have ok := allowed.2 out
  have sameValue : requiredValue kind (exactValue a / exactValue b) =
      requiredValue kind (exactValue a' / exactValue b') := by rw [av, bv]
  refine ⟨r, r', hr, hr', ?_⟩
  cases r with
  | Ok stored =>
    cases r' with
    | Ok stored' =>
      have nr := norm stored rfl
      have nr' := norm' stored' rfl
      rw [← sameValue] at nr'
      exact normalizer_unique c nr nr'
    | Err error' => exact False.elim (ok_conflicts_with_error ok sameAllowed)
  | Err error =>
    cases r' with
    | Ok stored' => exact False.elim (ok_conflicts_with_error sameAllowed ok)
    | Err error' => exact congrArg core.result.Result.Err (allowed_error_unique ok sameAllowed)

theorem checked_all (c : Contracts) : divisionWithRoundingRange run := by
  intro a b kind dom
  by_cases hb : exactValue b = 0
  · obtain ⟨h, p⟩ := divide_fixed_by_zero c a b kind hb
    have small : ¬ outsideRoundingRange kind (exactValue a / exactValue b) := by
      rw [hb, div_zero]
      exact within_zero kind
    exact ⟨_, h, (fun large => False.elim (small large)), fun _ => p⟩
  by_cases ha : exactValue a = 0
  · obtain ⟨_, h, p⟩ := divide_fixed_zero_dividend c a b kind ha hb
    have small : ¬ outsideRoundingRange kind (exactValue a / exactValue b) := by
      rw [ha, zero_div]
      exact within_zero kind
    exact ⟨_, h, (fun large => False.elim (small large)), fun _ => p⟩
  obtain ⟨r, h, p, _⟩ := outcome_nonzero c a b kind dom ha hb
  exact ⟨r, h, p⟩

end Feelite.DivisionProof
