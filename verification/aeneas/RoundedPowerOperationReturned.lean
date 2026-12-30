import PowerOperationSpec
import RoundedPowerDriverValue
import RoundedPowerDriverProof

namespace Feelite.PowerOperation

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (StoredValue stored ValidSlots)
open feelite.number (WideSlots)
open feelite.eval.numeric (PowerDomainError)
open RoundedPowerDriver (Rounded Overflows)

theorem lifted_number {run : RoundedPowerDriver.DriverResult} {n : Number} {left : Usize} {out : WideSlots}
    (returned : lifted run = .ok ((.value (some n), left), out)) :
    run = .ok ((.value n, left), out) := by
  unfold lifted at returned
  change Std.bind run _ = .ok _ at returned
  obtain ⟨⟨⟨e, l⟩, slots⟩, ran, ret⟩ := NumberStorageProof.bind_returned returned
  have same : ((ended e, l), slots) = ((.value (some n), left), out) := Result.ok_injective ret
  cases e <;> simp [ended] at same
  case value x =>
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact ran

private theorem rejection_not_number (span : Span) (err : PowerDomainError)
    (remaining left : Usize) (n : Number) (slots out : WideSlots)
    (returned : (do
      let f ← feelite.eval.numeric.PowerDomainError.failure err span
      .ok ((Ended.failure f, remaining), slots)) = .ok ((Ended.value (some n), left), out)) : False := by
  change Std.bind (feelite.eval.numeric.PowerDomainError.failure err span) _ = .ok _ at returned
  obtain ⟨f, _, ret⟩ := NumberStorageProof.bind_returned returned
  cases Result.ok_injective ret

theorem rounded_exact_integer (s : ℕ) (n : ℤ) : Rounded s (n : ℚ) (n : ℚ) := by
  let k : ℤ := n * (10 : ℤ)^s
  have kc : (k : ℚ) = (n : ℚ) * (10 : ℚ)^s := by push_cast [k]; rfl
  refine ⟨k, Or.inl ?_, ?_⟩
  · rw [kc, sub_self, abs_zero]
    norm_num
  · rw [kc, mul_div_cancel_right₀ _ (by positivity)]

theorem direct_returned_number {run slots span remaining s q out left n}
    (direct : DirectOperation run slots span remaining s q)
    (returned : run = .ok ((.value (some n), left), out)) :
    out = slots ∧ Rounded s q (value (stored n)) ∧ ¬ Overflows s q ∧ holdsNumber n q := by
  rcases direct.2 with ⟨_, rejected⟩ | ⟨within, number, ready, _, _, _, _, _, _, _, holds⟩
  · have impossible := rejected.symm.trans returned
    obtain ⟨_, _, impossible⟩ := NumberStorageProof.bind_returned impossible
    cases Result.ok_injective impossible
  · cases Result.ok_injective (ready.symm.trans returned)
    refine ⟨rfl, ?_, within, holds⟩
    change Rounded s q (numberValue (stored n))
    rw [holds.1]
    exact direct.1

theorem returned_number_with_finish {finish : Finish} (target : OperationTargets finish)
    (validDrive : ∀ {slots stops span operands remaining result out},
      ValidSlots slots → RoundedPowerDriver.driveWith finish slots stops span operands remaining =
        .ok (result, out) → ValidSlots out)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (ret : operateWith finish slots stops span base exponent scale remaining = .ok ((.value (some n), left), out)) :
  ValidSlots out ∧ (∃ nv, RestatementView.stored n = nv ∧ ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧ value ev = (k : ℚ) ∧
      |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧
      Rounded scale.val (value bv ^ k) (value nv) ∧
      ¬ Overflows scale.val (value bv ^ k) ∧ Classified nv) := by
  obtain ⟨null, casesExponent⟩ := target slots stops span base exponent scale remaining hs hr
  cases exponent with
  | none =>
    have same := Result.ok_injective ((null rfl).symm.trans ret)
    cases same
  | some e =>
    obtain ⟨fraction, large, domain⟩ := casesExponent e rfl trivial
    by_cases isInteger : ∃ k : ℤ, value (stored e) = (k : ℚ)
    · obtain ⟨k, integral⟩ := isInteger
      by_cases inRange : |k| ≤ 999999999
      · obtain ⟨nullBase, casesBase⟩ := domain k integral inRange
        cases base with
        | none =>
          have same := Result.ok_injective ((nullBase rfl).symm.trans ret)
          cases same
        | some b =>
          obtain ⟨zerozero, zeroNeg, zeroPos, exponentZero, general⟩ := casesBase b rfl trivial
          by_cases zero : value (stored b) = 0
          · rcases lt_trichotomy k 0 with neg | kzero | pos
            · exact False.elim (rejection_not_number span .ZeroNegative remaining left n slots out
                ((zeroNeg zero neg).symm.trans ret))
            · exact False.elim (rejection_not_number span .ZeroZero remaining left n slots out
                ((zerozero zero kzero).symm.trans ret))
            · obtain ⟨num, run, holds⟩ := zeroPos zero pos
              have same := Result.ok_injective (run.symm.trans ret)
              cases same
              have p : value (stored b) ^ k = 0 := by rw [zero, zero_zpow k (by omega)]
              have rounded : Rounded scale.val 0 0 := by simpa using rounded_exact_integer scale.val 0
              have eq : value (stored n) = 0 := holds.1
              refine ⟨validSlots, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                integral, inRange, Or.inr pos, ?_, ?_, holds.2⟩
              · simpa only [p, eq] using rounded
              · rw [p, RoundedPowerDriver.operation_overflow_iff_of_rounded rounded]
                norm_num
          · by_cases kzero : k = 0
            · obtain ⟨num, run, holds⟩ := exponentZero zero kzero
              have same := Result.ok_injective (run.symm.trans ret)
              cases same
              have p : value (stored b) ^ k = 1 := by rw [kzero, zpow_zero]
              have rounded : Rounded scale.val 1 1 := by simpa using rounded_exact_integer scale.val 1
              have eq : value (stored n) = 1 := holds.1
              refine ⟨validSlots, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                integral, inRange, Or.inl zero, ?_, ?_, holds.2⟩
              · simpa only [p, eq] using rounded
              · rw [p, RoundedPowerDriver.operation_overflow_iff_of_rounded rounded]
                norm_num
            · rcases general zero kzero with ⟨operands, _, run, ends⟩ | ⟨_, direct⟩
              · have driverRun := lifted_number (run.symm.trans ret)
                have observed := ends validSlots
                dsimp only at observed
                rw [driverRun] at observed
                rcases observed with ⟨result, out', eq, observed⟩ | ⟨_, _, _, _, eq⟩
                · cases Result.ok_injective eq
                  obtain ⟨_, r, fits, rounds, holds⟩ := observed
                  have val : value (stored n) = r := holds.1
                  refine ⟨?_, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                    integral, inRange, Or.inl zero, by rwa [val], fits, holds.2⟩
                  exact validDrive validSlots driverRun
                · change .ok _ = Std.bind (feelite.eval.numeric.range_overflow span (toStr "**")) _ at eq
                  obtain ⟨f, _, ret⟩ := NumberStorageProof.bind_returned eq.symm
                  cases Result.ok_injective ret
              · obtain ⟨rfl, rounds, within, holds⟩ := direct_returned_number direct ret
                exact ⟨validSlots, stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                  integral, inRange, Or.inl zero, rounds, within, holds.2⟩
      · exact False.elim (rejection_not_number span .InvalidExponent remaining left n slots out
          ((large k integral (by omega)).symm.trans ret))
    · exact False.elim (rejection_not_number span .InvalidExponent remaining left n slots out
        ((fraction (fun k eq => isInteger ⟨k, eq⟩)).symm.trans ret))

theorem operate_returned_number (target : OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (ret : operate slots stops span base exponent scale remaining = .ok ((.value (some n), left), out)) :
  ValidSlots out ∧ (∃ nv, RestatementView.stored n = nv ∧ ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧ value ev = (k : ℚ) ∧
      |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧
      Rounded scale.val (value bv ^ k) (value nv) ∧
      ¬ Overflows scale.val (value bv ^ k) ∧ Classified nv) :=
  returned_number_with_finish target
    (fun {_ _ _ _ _ _ _} valid run => RoundedPowerDriver.drive_preserves_slots valid run)
    hs hr validSlots ret

#print axioms lifted_number
#print axioms rounded_exact_integer
#print axioms operate_returned_number

end Feelite.PowerOperation
