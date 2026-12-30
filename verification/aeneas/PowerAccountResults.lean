import PowerAccountCaller
import PowerBudgetOperation
import RoundedPowerLinked

namespace Feelite.PowerAccountResults

open Aeneas Aeneas.Std
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetInputs (Charges spent CheckedOption checked_charges power_remaining_bound)
open PowerAccountSpend (Failures OptionResult Checked LimitError positive_forwards)
open PowerAccountCaller (beforeStage before_stage_matches_spend budgetSpan)
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open feelite.number (WideSlots)
open PowerOperation (NullInputs ObservedFailure CutoffInputs Ended DomainRejection lifted lifted_number lifted_failure)
open RestatementView (StoredValue stored ValidSlots IsNarrow WideReads StoreValue)
open feelite.eval.numeric (PowerDomainError)
open Result
open private Feelite.LinkedPower.lifted_not_null from LinkedPowerCalls
open private Feelite.PowerOperation.returned_after_stage Feelite.PowerOperation.returned_narrow_from_fixed from RoundedPowerOperationCoherence
open RoundedPowerDriver (Rounded Overflows)
open DecimalStorage (Fits)
open private bind_result from PowerBudgetInputs

inductive Accounted : DecimalScale → Usize → DecimalScale → Usize → Prop where
  | nil (s : DecimalScale) (left : Usize) : Accounted s left s left
  | cons {s t : Evaluation} {span op cost scale left}
      (run : PowerBudgetExtract.eval.account_data s span op cost = .ok (.Ok (), t))
      (next : Accounted t.automatic_scale t.operations scale left) :
      Accounted s.automatic_scale s.operations scale left

theorem charged (option : CheckedOption) {s t initial remaining}
    (trace : Accounted s initial t remaining) :
    t = s ∧ ∃ units, Charges initial units remaining := by
  induction trace with
  | nil _ u => exact ⟨rfl, [], Charges.nil u⟩
  | @cons a b span op cost scale left run next ih =>
    obtain ⟨eq, costs, steps⟩ := ih
    by_cases zero : cost = 0#usize
    · subst cost
      rw [PowerAccountSpend.zero] at run
      have same : a = b := congrArg Prod.snd (Result.ok_injective run)
      subst b
      exact ⟨eq, costs, steps⟩
    · have call := run
      unfold PowerBudgetExtract.eval.account_data at run
      simp only [ne_eq, zero, not_false_eq_true, bne_iff_ne, ite_true] at run
      obtain ⟨⟨r, u⟩, debit, _⟩ := bind_result run
      have ret := positive_forwards zero debit
      rw [call] at ret
      cases Result.ok_injective ret
      exact ⟨eq.trans (spent option debit).1, cost :: costs, .cons debit steps⟩

theorem inputs
    {start : Evaluation} {input initial ctx s remaining} {slots : WideSlots}
    (option : CheckedOption)
    (selected : PowerScaleInputs.Selected initial)
    (init : Evaluation.with_context input initial ctx slots = .ok start)
    (trace : Accounted start.automatic_scale start.operations s remaining) :
    s = initial ∧ s.val ≤ 38 ∧ remaining.val ≤ 2 ^ 20 := by
  have sameSlots : start.wide_slots = slots := by
    unfold Evaluation.with_context at init
    obtain ⟨_, _, rest⟩ := bind_result init
    obtain ⟨_, _, rest⟩ := bind_result rest
    obtain ⟨_, _, returned⟩ := bind_result rest
    exact (congrArg Evaluation.wide_slots (Result.ok_injective returned)).symm
  have initialized : Evaluation.with_context input initial ctx start.wide_slots = .ok start := by
    rw [sameSlots]
    exact init
  obtain ⟨same, _, debits⟩ := charged option trace
  have eq := same.trans (PowerBudgetInputs.initialized initialized).2
  exact ⟨eq, eq.symm ▸ PowerScaleInputs.selected_bound selected,
    power_remaining_bound initialized (checked_charges option debits)⟩

theorem pass {isStop : PowerBudgetExtract.outcome.RuntimeFailure → Bool}
    {stops : ℕ → Bool} (state : Evaluation) (span : Span)
    (operands : PowerOperands) (index : ℕ) (precision : PowerPrecision)
    {operations blocks units : Usize} {width : U128}
    (bound : feelite.eval.numeric.PowerOperands.stage_bound operands precision =
      .ok (operations, width))
    (wide : feelite.eval.wide_work_units width = .ok blocks)
    (product : feelite.core.num.Usize.saturating_mul operations blocks = .ok units)
    (mapping : Failures isStop) (opt : OptionResult)
    (test : units ≠ 0#usize → Checked state (stops index))
    (diagnostic : units ≠ 0#usize → stops index = false →
      Usize.checked_sub state.operations units = none → LimitError (budgetSpan span) (toStr "**")) :
    LinkedPower.pass stops span operands (index, state.operations, precision, state.wide_slots) =
      beforeStage isStop state (budgetSpan span) (toStr "**") units
        (fun left => LinkedPower.settle span operands index precision left state.wide_slots) := by
  rw [before_stage_matches_spend isStop (stops index) _ _ _ _ _
    (fun nz => PowerAccountSpend.debit mapping opt (test nz) (diagnostic nz))]
  unfold LinkedPower.pass RoundedPowerDriver.passWith
  simp only [bound, Std.bind_ok, Std.uncurry_apply_pair, wide, product]
  cases RoundedPowerDriver.spend (stops index) state.operations units <;> rfl

private theorem integer_exponent_returns (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponents : BoundaryCallerPremises.ExponentContracts) {e : Number} {k : ℤ}
    (read : IsNarrow e ∨ WideReads) (integer : value (stored e) = (k : ℚ)) (inRange : |k| ≤ 999999999) :
    ∃ power, feelite.eval.numeric.integer_power_exponent e = .ok (.Ok power) := by
  obtain ⟨zero, nonzero, _, _⟩ := BoundaryExponentProof.holds integers exponents e read
  by_cases kz : k = 0
  · exact ⟨_, zero (by simpa only [kz, Int.cast_zero] using integer)⟩
  · obtain ⟨magnitude, run, _⟩ := nonzero k integer kz inRange
    exact ⟨_, run⟩

private theorem prepare_null_requires_absence {slots out : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number} {scale : DecimalScale}
    {remaining left : Usize}
    (ret : LinkedPower.operate slots stops span base exponent scale remaining = .ok ((.value none, left), out)) :
    base = none ∨ exponent = none := by
  unfold LinkedPower.operate PowerOperation.operateWith at ret
  obtain ⟨⟨request, preparedSlots⟩, prepared, ret⟩ := NumberStorageProof.bind_returned ret
  simp only [Std.uncurry_apply_pair] at ret
  cases request with
  | Err _ => cases Result.ok_injective ret
  | Ok request =>
    cases request with
    | Certify _ => exact False.elim (Feelite.LinkedPower.lifted_not_null ret)
    | Ready option =>
      cases Result.ok_injective ret
      exact RoundedPowerKernelBridge.prepare_ready_none prepared

private theorem integer_within (s : ℕ) (n : ℤ) (bound : |(n : ℚ)| < 10 ^ 38) :
    ¬ Overflows s (n : ℚ) := by
  rw [RoundedPowerDriver.operation_overflow_iff_of_rounded (PowerOperation.rounded_exact_integer s n)]
  exact fun over => over.elim (not_le.mpr bound) (not_le.mpr bound)

theorem outcomes (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponents : BoundaryCallerPremises.ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (p : RoundedPowerComposition.Premises)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff)
    (std : RoundedPowerDriver.CoreUnits)
    (domain : (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract)) (stageStd : RoundedPowerStageBoundProof.CoreContracts)
    (rpos : RoundedPowerStageBoundDigits.RPositionFor RoundedPowerStageBoundDigits.extractedRightmost)
    {start : Evaluation} {input initial ctx s remaining}
    (option : CheckedOption)
    (selected : PowerScaleInputs.Selected initial)
    (init : Evaluation.with_context input initial ctx start.wide_slots = .ok start)
    (trace : Accounted start.automatic_scale start.operations s remaining)
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number} {left : Usize} {outcome : Ended}
    {out : WideSlots}
    (validSlots : ValidSlots start.wide_slots)
    (run : LinkedPower.operate start.wide_slots stops span base exponent s remaining = .ok ((outcome, left), out)) :
  let exponentReads := ∀ e, exponent = some e → IsNarrow e ∨ WideReads
  let baseReads := ∀ e power b, exponent = some e →
    feelite.eval.numeric.integer_power_exponent e = .ok (.Ok power) →
    base = some b → IsNarrow b ∨ WideReads
  ValidSlots out ∧ (match outcome with
    | .value none => exponentReads → NullInputs base exponent
    | .value (some n) =>
      exponentReads → baseReads → (IsNarrow n ∨ StoreValue) → ∃ nv, RestatementView.stored n = nv ∧ ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧ value ev = (k : ℚ) ∧
        |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧ Rounded s.val (value bv ^ k) (value nv) ∧
        ¬ Overflows s.val (value bv ^ k) ∧ Fits 76 (value nv) ∧ Classified nv
    | .failure f => exponentReads → baseReads → ObservedFailure base exponent s span f
    | .stopped | .limit => exponentReads → baseReads → CutoffInputs base exponent) := by
  obtain ⟨_, hs, hr⟩ := inputs option selected init trace
  have execution := (LinkedPower.operation integers exponents lib p gap std domain stageStd rpos).1
  have validOut := LinkedPower.operate_preserves_slots validSlots run
  refine ⟨validOut, ?_⟩
  let Evidence (o : Ended) : Prop :=
    match o with
    | .value none => NullInputs base exponent
    | .value (some n) =>
      ∃ nv, stored n = nv ∧ ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ stored b = bv ∧ stored e = ev ∧ value ev = (k : ℚ) ∧
        |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧ Rounded s.val (value bv ^ k) (value nv) ∧
        ¬ Overflows s.val (value bv ^ k) ∧ Fits 76 (value nv) ∧ Classified nv
    | .failure f => ObservedFailure base exponent s span f
    | .stopped | .limit => CutoffInputs base exponent
  have all
      (readE : ∀ e, exponent = some e → IsNarrow e ∨ WideReads)
      (readB : ∀ e power b, exponent = some e →
        feelite.eval.numeric.integer_power_exponent e = .ok (.Ok power) →
        base = some b → IsNarrow b ∨ WideReads)
      (content : ∀ n, outcome = .value (some n) → IsNarrow n ∨ StoreValue) :
      Evidence outcome := by
    obtain ⟨null, exponentCases⟩ :=
      execution start.wide_slots stops span base exponent s remaining hs hr
    have missing (why : NullInputs base exponent)
        (observed : LinkedPower.operate start.wide_slots stops span base exponent s remaining =
          .ok ((.value none, remaining), start.wide_slots)) : Evidence outcome := by
      cases Result.ok_injective (observed.symm.trans run)
      exact why
    have rejected (err : PowerDomainError) (why : DomainRejection base exponent err)
        (observed : LinkedPower.operate start.wide_slots stops span base exponent s remaining =
          Std.bind (feelite.eval.numeric.PowerDomainError.failure err span)
            (fun f => .ok ((.failure f, remaining), start.wide_slots))) : Evidence outcome := by
      obtain ⟨f, diagnostic, ret⟩ := NumberStorageProof.bind_returned (observed.symm.trans run)
      cases Result.ok_injective ret
      exact .domain err why diagnostic
    cases exponent with
    | none => exact missing (.inl rfl) (null rfl)
    | some e =>
      have reads := readE e rfl
      obtain ⟨fraction, large, domainCases⟩ := exponentCases e rfl reads
      by_cases integer : ∃ k : ℤ, value (stored e) = (k : ℚ)
      · obtain ⟨k, exp⟩ := integer
        by_cases inRange : |k| ≤ 999999999
        · obtain ⟨absent, baseCases⟩ := domainCases k exp inRange
          cases base with
          | none => exact missing (.inr ⟨e, stored e, k, rfl, rfl, rfl, exp, inRange⟩) (absent rfl)
          | some b =>
            obtain ⟨power, accepted⟩ := integer_exponent_returns integers exponents reads exp inRange
            obtain ⟨zerozero, zeroNeg, zeroPos, one, general⟩ := baseCases b rfl (readB e power b rfl accepted rfl)
            have ready {q : ℚ} (valid : value (stored b) ≠ 0 ∨ 0 < k)
                (powerValue : value (stored b) ^ k = q)
                (rounded : Rounded s.val q q) (fits : ¬ Overflows s.val q)
                (result : ∃ n, LinkedPower.operate start.wide_slots stops span (some b) (some e) s remaining =
                  .ok ((.value (some n), remaining), start.wide_slots) ∧ holdsNumber n q) :
                Evidence outcome := by
              obtain ⟨n, actual, facts⟩ := result
              cases Result.ok_injective (actual.symm.trans run)
              have signed : value (stored n) = q := facts.1
              refine ⟨stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl, exp, inRange, valid, ?_, ?_, ?_, facts.2⟩
              · simpa only [powerValue, signed] using rounded
              · rwa [powerValue]
              · rw [signed]
                exact DecimalPower.rounded_fits hs fits rounded
            by_cases bz : value (stored b) = 0
            · rcases lt_trichotomy k 0 with neg | z | pos
              · exact rejected .ZeroNegative (.zeroNegative b e k rfl rfl rfl rfl bz exp inRange neg) (zeroNeg bz neg)
              · exact rejected .ZeroZero
                  (.zeroZero b e rfl rfl rfl rfl bz (by simpa only [z, Int.cast_zero] using exp))
                  (zerozero bz z)
              · exact ready (Or.inr pos) (by rw [bz, zero_zpow k (by omega)])
                  (by simpa using PowerOperation.rounded_exact_integer s.val 0)
                  (by simpa using integer_within s.val 0 (by norm_num))
                  (zeroPos bz pos)
            · by_cases z : k = 0
              · exact ready (Or.inl bz) (by rw [z, zpow_zero])
                  (by simpa using PowerOperation.rounded_exact_integer s.val 1)
                  (by simpa using integer_within s.val 1 (by norm_num))
                  (one bz z)
              · rcases general bz z with ⟨operands, _, equals, certify⟩ |
                    ⟨_, rounds, ⟨overflows, failed⟩ | ⟨within, n, returned, fields⟩⟩
                rotate_left
                · obtain ⟨f, diagnostic, ret⟩ := NumberStorageProof.bind_returned (failed.symm.trans run)
                  cases Result.ok_injective ret
                  exact .overflow b e k rfl rfl rfl rfl exp inRange (Or.inl bz) overflows diagnostic
                · obtain ⟨_, _, _, _, _, _, _, holds⟩ := fields
                  exact ready (Or.inl bz) rfl rounds within ⟨n, returned, holds⟩
                have liftedRun := equals.symm.trans run
                cases outcome with
                | value option =>
                  cases option with
                  | none => exact False.elim (Feelite.LinkedPower.lifted_not_null liftedRun)
                  | some n =>
                    have driverRun := lifted_number liftedRun
                    have allowed : RoundedPowerDriver.NoWideStorage
                        (RoundedPowerDriver.driveBeforeStorage PowerStageLink.stage stops operands remaining)
                        operands.negative ∨ StoreValue := by
                      rcases content n rfl with narrow | store
                      · left
                        intro c e beforeLeft beforeRun
                        obtain ⟨number, same, fixed⟩ :=
                          Feelite.PowerOperation.returned_after_stage (fun _ _ _ _ => rfl) driverRun beforeRun
                        cases RoundedPowerDriver.Ended.value.inj same
                        exact Feelite.PowerOperation.returned_narrow_from_fixed domain.2 fixed narrow
                      · exact Or.inr store
                    obtain ⟨_, _, r, within, rounds, holds⟩ := (certify validSlots allowed).1 _ out driverRun
                    have signed : value (stored n) = r := holds.1
                    exact ⟨stored n, rfl, b, e, stored b, stored e, k, rfl, rfl, rfl, rfl, exp,
                      inRange, Or.inl bz, by rwa [signed], within,
                      by rw [signed]; exact DecimalPower.rounded_fits hs within rounds, holds.2⟩
                | failure f =>
                  have driverRun := lifted_failure liftedRun
                  have allowed : RoundedPowerDriver.NoWideStorage
                      (RoundedPowerDriver.driveBeforeStorage PowerStageLink.stage stops operands remaining)
                      operands.negative := by
                    intro c e beforeLeft beforeRun
                    obtain ⟨number, impossible, _⟩ :=
                      Feelite.PowerOperation.returned_after_stage (fun _ _ _ _ => rfl) driverRun beforeRun
                    cases impossible
                  obtain ⟨_, _, exceeds, diagnostic⟩ := (certify validSlots (Or.inl allowed)).1 _ out driverRun
                  exact .overflow b e k rfl rfl rfl rfl exp inRange (Or.inl bz) exceeds diagnostic
                | stopped | limit =>
                  exact ⟨b, e, stored b, stored e, k, rfl, rfl, rfl, rfl, exp, inRange, bz, z⟩
        · have range := lt_of_not_ge inRange
          exact rejected .InvalidExponent (.outOfRange e k rfl rfl exp range) (large k exp range)
      · have noninteger : ∀ k : ℤ, value (stored e) ≠ (k : ℚ) := fun k eq => integer ⟨k, eq⟩
        exact rejected .InvalidExponent (.fractional e rfl rfl noninteger) (fraction noninteger)
  cases outcome with
  | failure f =>
    intro readE readB
    exact all readE readB (fun _ impossible => by cases impossible)
  | stopped | limit =>
    intro readE readB
    exact all readE readB (fun _ impossible => by cases impossible)
  | value option =>
    cases option with
    | some n =>
      intro readE readB content
      exact all readE readB (fun _ equality => by cases Ended.value.inj equality; exact content)
    | none =>
      intro readE
      have absent := prepare_null_requires_absence run
      rcases absent with b | e
      · cases exponent with
        | none => exact Or.inl rfl
        | some e =>
          obtain ⟨_, exponentCases⟩ :=
            execution start.wide_slots stops span base (some e) s remaining hs hr
          obtain ⟨fraction, large, _⟩ := exponentCases e rfl (readE e rfl)
          by_cases integer : ∃ k : ℤ, value (stored e) = (k : ℚ)
          · obtain ⟨k, exp⟩ := integer
            by_cases bound : |k| ≤ 999999999
            · exact Or.inr ⟨e, stored e, k, b, rfl, rfl, exp, bound⟩
            · obtain ⟨_, _, impossible⟩ :=
                NumberStorageProof.bind_returned ((large k exp (lt_of_not_ge bound)).symm.trans run)
              cases Result.ok_injective impossible
          · obtain ⟨_, _, impossible⟩ :=
              NumberStorageProof.bind_returned ((fraction (fun k eq => integer ⟨k, eq⟩)).symm.trans run)
            cases Result.ok_injective impossible
      · exact Or.inl e

end Feelite.PowerAccountResults

#print axioms Feelite.PowerAccountResults.charged
#print axioms Feelite.PowerAccountResults.inputs
#print axioms Feelite.PowerAccountResults.pass
#print axioms Feelite.PowerAccountResults.outcomes
