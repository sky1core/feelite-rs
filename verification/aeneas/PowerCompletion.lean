import RoundedPowerLinked
import PowerNullDispatch
import PowerAccountResults
import PowerDiagnostics

namespace Feelite.PowerCompletion

open Aeneas Aeneas.Std Result BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open PowerOperation (Ended ended lifted NullInputs CutoffInputs DomainRejection operateWith)
open PowerDiagnostics (Text rejection overflow domain_error range_error)
open RoundedPowerDriver (Rounded Overflows NoWideStorage driveBeforeStorage DriverReturns)
open DecimalStorage (Fits)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetInputs (CheckedOption)
open PowerAccountResults (Accounted)
open OperandCall.value (Value)
open OperatorOperands (applyPower Numeric inject compatible compatible_iff mismatch mismatch_at
  projection allowed Calculate Join ordinary token label)
open RestatementView (stored IsNarrow ValidSlots StoreValue StoreReturnsAt WideReads Run)
open feelite.number (WideSlots)

open private dispatch rejected rejectedOverflow drive_valid from LinkedPowerCalls
open private make from PowerDiagnostics
open private integer_exponent_returns integer_within from PowerAccountResults

def Correct (stops : ℕ → Bool) (span : Span) (base exponent : Option Number)
    (s : DecimalScale) : Ended → Prop
  | .value none => NullInputs base exponent
  | .value (some n) =>
    ∃ (b e : Number) (x y v : RestatementView.StoredValue) (k : ℤ), base = some b ∧ exponent = some e ∧
      RestatementView.stored b = x ∧ RestatementView.stored e = y ∧ RestatementView.stored n = v ∧ value y = (k : ℚ) ∧
      |k| ≤ 999999999 ∧ (value x ≠ 0 ∨ 0 < k) ∧ Rounded s.val (value x ^ k) (value v) ∧
      ¬ Overflows s.val (value x ^ k) ∧ Fits 76 (value v) ∧ Classified v
  | .failure f =>
    (∃ err, DomainRejection base exponent err ∧ f = rejection span err) ∨
    (∃ (b e : Number) (x y : RestatementView.StoredValue) (k : ℤ), base = some b ∧ exponent = some e ∧ RestatementView.stored b = x ∧ RestatementView.stored e = y ∧
      value y = (k : ℚ) ∧ |k| ≤ 999999999 ∧
      (value x ≠ 0 ∨ 0 < k) ∧ Overflows s.val (value x ^ k) ∧ f = overflow span (toStr "**"))
  | .stopped => CutoffInputs base exponent ∧ ∃ index, stops index = true
  | .limit => CutoffInputs base exponent

def NoWide (slots : WideSlots) (stops : ℕ → Bool) (span : Span) (base exponent : Option Number)
    (scale : DecimalScale) (remaining : Usize) : Prop :=
  ∀ operands, feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (.Ok (.Certify operands), slots) →
    NoWideStorage (driveBeforeStorage PowerStageLink.stage stops operands remaining) operands.negative


def PowerReturns (slots : WideSlots) (returns : feelite.number.WideNumber → Prop)
    (stops : ℕ → Bool) (span : Span) (base exponent : Option Number)
    (scale : DecimalScale) (remaining : Usize) : Prop :=
  ∀ operands, feelite.eval.numeric.prepare_power slots span base exponent scale = .ok (.Ok (.Certify operands), slots) →
    DriverReturns returns (driveBeforeStorage PowerStageLink.stage stops operands remaining) operands.negative

def PowerRead (base exponent : Option Number) : Prop :=
  (∀ e, exponent = some e → IsNarrow e) ∧
  (∀ e n power, exponent = some e → base = some n →
    feelite.eval.numeric.integer_power_exponent e = .ok (.Ok power) → IsNarrow n) ∨ WideReads

def CorrectRun (stops : ℕ → Bool) (span : Span) (base exponent : Option Number) (scale : DecimalScale)
    (remaining : Usize) (out : (Ended × Usize) × WideSlots) : Prop :=
  ValidSlots out.2 ∧ out.1.2.val ≤ remaining.val ∧ Correct stops span base exponent scale out.1.1

def Completion : Prop :=
  ∀ {start : Evaluation} {input initial ctx limits s remaining},
    CheckedOption → PowerScaleInputs.Selected initial →
    Evaluation.with_context input initial ctx start.wide_slots limits = .ok start →
    Accounted start.automatic_scale start.operations s remaining →
    ∀ stops span base exponent, ValidSlots start.wide_slots →
    PowerRead base exponent →
    (NoWide start.wide_slots stops span base exponent s remaining ∨ StoreValue) →
    Run (PowerReturns start.wide_slots (StoreReturnsAt start.wide_slots) stops span base exponent s remaining)
      (LinkedPower.operate start.wide_slots stops span base exponent s remaining)
      (CorrectRun stops span base exponent s remaining)

theorem complete :
  Text → feelite.Feelite.IntegerProjectionPremises.Contracts → BoundaryCallerPremises.ExponentContracts →
  BoundaryFinalStatementTypes.PowerLibraryContracts →
  RoundedPowerComposition.Premises →
  ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff →
  RoundedPowerDriver.CoreUnits →
  (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) → RoundedPowerStageBoundProof.CoreContracts →
  RoundedPowerStageBoundDigits.RPositionFor RoundedPowerStageBoundDigits.extractedRightmost →
  Completion := by
  intro text integers exponents lib p gap std domain stageStd rpos start input initial ctx limits s remaining option
    selected init trace stops span base exponent validSlots reads content
  obtain ⟨_, hs, _⟩ := PowerAccountResults.inputs option selected init trace
  let slots := start.wide_slots
  have divide := WordDivisionModel.powerWriter_of_correspondence p.divideWriter
  have writer : RoundedPowerWriterContractBridge.SameExtractedWriter := rfl
  have bound := RoundedPowerWriterContractBridge.stage_bound_of_provider stageStd rpos p.trim divide p.writer writer
  have drives := LinkedPower.drive_holds (LinkedPower.kernel p gap) bound std domain
  have readE {e} (eq : exponent = some e) : IsNarrow e ∨ WideReads :=
    reads.imp (fun narrow => narrow.1 e eq) id
  have readB {b e val} (be : base = some b) (ee : exponent = some e)
      (accepted : feelite.eval.numeric.integer_power_exponent e = .ok (.Ok val)) : IsNarrow b ∨ WideReads :=
    reads.imp (fun narrow => narrow.2 e b val ee be accepted) id
  have ready (v : Option Number)
      (prepared : feelite.eval.numeric.prepare_power slots span base exponent s = .ok (.Ok (.Ready v), slots)) :
      LinkedPower.operate slots stops span base exponent s remaining = .ok ((.value v, remaining), slots) := by
    simp only [LinkedPower.operate, operateWith, prepared, Std.bind_ok, Std.uncurry_apply_pair]
  have immediate {o : Ended}
      (ret : LinkedPower.operate slots stops span base exponent s remaining = .ok ((o, remaining), slots))
      (correct : Correct stops span base exponent s o) :
      Run (PowerReturns slots (StoreReturnsAt slots) stops span base exponent s remaining)
        (LinkedPower.operate slots stops span base exponent s remaining)
        (CorrectRun stops span base exponent s remaining) :=
    ⟨fun _ eq => by cases Result.ok_injective (ret.symm.trans eq); exact ⟨validSlots, le_rfl, correct⟩,
      fun _ => ⟨_, ret⟩⟩
  have rejected (err : feelite.eval.numeric.PowerDomainError) (why : DomainRejection base exponent err)
      (prepared : feelite.eval.numeric.prepare_power slots span base exponent s =
        Std.bind (feelite.eval.numeric.PowerDomainError.failure err span) (fun f => .ok (.Err f, slots))) :
      Run (PowerReturns slots (StoreReturnsAt slots) stops span base exponent s remaining)
        (LinkedPower.operate slots stops span base exponent s remaining)
        (CorrectRun stops span base exponent s remaining) := by
    have ret : LinkedPower.operate slots stops span base exponent s remaining =
        .ok ((.failure (rejection span err), remaining), slots) := by
      simp only [LinkedPower.operate, operateWith, prepared, domain_error text, Std.bind_ok, Std.uncurry_apply_pair]
    exact immediate ret (.inl ⟨err, why, rfl⟩)
  obtain ⟨nullExponent, exponentCases⟩ := BoundaryPowerProof.holds integers exponents lib slots span base exponent s
  cases exponent with
  | none => exact immediate (ready none (nullExponent rfl)) (Or.inl rfl)
  | some e =>
    obtain ⟨fraction, large, domainCases⟩ := exponentCases e rfl (readE rfl)
    by_cases integer : ∃ k : ℤ, value (stored e) = (k : ℚ)
    · obtain ⟨k, integral⟩ := integer
      by_cases inRange : |k| ≤ 999999999
      · obtain ⟨noneBase, baseCases⟩ := domainCases k integral inRange
        cases base with
        | none =>
          exact immediate (ready none (noneBase rfl)) (Or.inr ⟨e, stored e, k, rfl, rfl, rfl, integral, inRange⟩)
        | some b =>
          obtain ⟨power, accepted⟩ := integer_exponent_returns integers exponents (readE rfl) integral inRange
          obtain ⟨zerozero, zeroNeg, zeroPos, one, general⟩ := baseCases b rfl (readB rfl rfl accepted)
          have readyNumber {q : ℚ} (valid : value (stored b) ≠ 0 ∨ 0 < k)
              (pow : value (stored b) ^ k = q) (rounds : Rounded s.val q q) (fits : ¬ Overflows s.val q)
              (result : ∃ n, feelite.eval.numeric.prepare_power slots span (some b) (some e) s =
                .ok (.Ok (.Ready (some n)), slots) ∧ holdsNumber n q) :
              Run (PowerReturns slots (StoreReturnsAt slots) stops span (some b) (some e) s remaining)
                (LinkedPower.operate slots stops span (some b) (some e) s remaining)
                (CorrectRun stops span (some b) (some e) s remaining) := by
            obtain ⟨n, ran, facts⟩ := result
            have same : value (stored n) = q := facts.1
            apply immediate (ready _ ran)
            refine ⟨b, e, stored b, stored e, stored n, k, rfl, rfl, rfl, rfl, rfl, integral, inRange,
              valid, by simpa only [pow, same] using rounds, by rwa [pow],
              by rw [same]; exact DecimalPower.rounded_fits hs fits rounds, facts.2⟩
          by_cases bz : value (stored b) = 0
          · rcases lt_trichotomy k 0 with neg | z | pos
            · exact rejected .ZeroNegative (.zeroNegative b e k rfl rfl rfl rfl bz integral inRange neg) (zeroNeg bz neg)
            · exact rejected .ZeroZero
                (.zeroZero b e rfl rfl rfl rfl bz (by simpa only [z, Int.cast_zero] using integral))
                (zerozero bz z)
            · exact readyNumber (Or.inr pos) (by rw [bz, zero_zpow k (by omega)])
                (by simpa using PowerOperation.rounded_exact_integer s.val 0)
                (by simpa using integer_within s.val 0 (by norm_num))
                (zeroPos bz pos)
          · by_cases z : k = 0
            · exact readyNumber (Or.inl bz) (by rw [z, zpow_zero])
                (by simpa using PowerOperation.rounded_exact_integer s.val 1)
                (by simpa using integer_within s.val 1 (by norm_num))
                (one bz z)
            · rcases general bz z hs with ⟨operands, prepared, request⟩ |
                  ⟨_, rounds, ⟨overflows, failed⟩ | ⟨within, n, returned, fields⟩⟩
              rotate_left
              · have ret : LinkedPower.operate slots stops span (some b) (some e) s remaining =
                    .ok ((.failure (overflow span (toStr "**")), remaining), slots) := by
                  change feelite.eval.numeric.prepare_power slots span (some b) (some e) s =
                    Std.bind (feelite.eval.numeric.range_overflow span (toStr "**"))
                      (fun f => .ok (.Err f, slots)) at failed
                  simp only [LinkedPower.operate, operateWith, failed, range_error text, Std.bind_ok,
                    Std.uncurry_apply_pair]
                exact immediate ret (Or.inr ⟨b, e, stored b, stored e, k, rfl, rfl, rfl, rfl,
                  integral, inRange, Or.inl bz, overflows, rfl⟩)
              · obtain ⟨_, _, _, _, _, _, _, holds⟩ := fields
                exact readyNumber (Or.inl bz) rfl rounds within ⟨n, returned, holds⟩
              have choose : LinkedPower.operate slots stops span (some b) (some e) s remaining =
                  lifted (LinkedPower.drive slots stops span operands remaining) := by
                simp only [LinkedPower.operate, operateWith, prepared, Std.bind_ok, Std.uncurry_apply_pair]
              have observed := drives slots stops span operands _ s remaining validSlots request hs
              have allowed := observed (content.imp (fun narrow => narrow operands prepared) id)
              refine ⟨?_, ?_⟩
              · intro out ret
                rw [choose] at ret
                unfold lifted at ret
                obtain ⟨⟨⟨result, left⟩, next⟩, actual, mapped⟩ := NumberStorageProof.bind_returned ret
                cases Result.ok_injective mapped
                obtain ⟨validOut, balance, facts⟩ := allowed.1 _ _ actual
                refine ⟨validOut, balance, ?_⟩
                cases result with
                | value n =>
                  obtain ⟨r, within, rounds, holds⟩ := facts
                  have same : value (stored n) = r := holds.1
                  exact ⟨b, e, stored b, stored e, stored n, k, rfl, rfl, rfl, rfl, rfl, integral, inRange,
                    Or.inl bz, by rwa [same], within,
                    by rw [same]; exact DecimalPower.rounded_fits hs within rounds, holds.2⟩
                | failure f =>
                  obtain ⟨exceeds, diagnostic⟩ := facts
                  rw [range_error text] at diagnostic
                  exact Or.inr ⟨b, e, stored b, stored e, k, rfl, rfl, rfl, rfl, integral, inRange, Or.inl bz,
                    exceeds, (Result.ok_injective diagnostic).symm⟩
                | stopped =>
                  exact ⟨⟨b, e, stored b, stored e, k, rfl, rfl, rfl, rfl, integral, inRange, bz, z⟩, facts⟩
                | limit => exact ⟨b, e, stored b, stored e, k, rfl, rfl, rfl, rfl, integral, inRange, bz, z⟩
              · intro returns
                rcases allowed.2 (returns operands prepared) with ⟨⟨result, left⟩, out, actual, _⟩ | ⟨_, left, out, _, actual⟩
                · refine ⟨((ended result, left), out), ?_⟩
                  rw [choose]
                  simp only [lifted, actual, Std.bind_ok, Std.uncurry_apply_pair]
                · refine ⟨((.failure (overflow span (toStr "**")), left), out), ?_⟩
                  rw [choose]
                  simp only [lifted, actual, range_error text, Std.bind_ok, Std.uncurry_apply_pair, ended]
      · exact rejected .InvalidExponent (.outOfRange e k rfl rfl integral (lt_of_not_ge inRange))
          (large k integral (lt_of_not_ge inRange))
    · have noninteger : ∀ k : ℤ, value (stored e) ≠ (k : ℚ) := fun k eq => integer ⟨k, eq⟩
      exact rejected .InvalidExponent (.fractional e rfl rfl noninteger) (fraction noninteger)


def typeError (span : Span) (op : Str) : Failure :=
  .SemanticStop ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), op,
    toStr "this operator does not accept these operand types", none, toStr ""⟩

def OperandCompletion : Prop :=
  ∀ {start : Evaluation} {input initial ctx limits s remaining},
    CheckedOption → PowerScaleInputs.Selected initial →
    Evaluation.with_context input initial ctx start.wide_slots limits = .ok start →
    Accounted start.automatic_scale start.operations s remaining →
    ∀ stops span a b, ValidSlots start.wide_slots →
    (∀ x y, a = inject x → b = inject y → PowerRead x y) →
    ((∀ x y, a = inject x → b = inject y → NoWide start.wide_slots stops span x y s remaining) ∨ StoreValue) →
    let run := applyPower start.wide_slots
      (fun x y => LinkedPower.operate start.wide_slots stops span x y s remaining) span a b remaining
    Run (∀ x y, a = inject x → b = inject y → PowerReturns start.wide_slots (StoreReturnsAt start.wide_slots) stops span x y s remaining) run
      (fun out => ValidSlots out.2 ∧ out.1.2.val ≤ remaining.val ∧
        ((∃ x y, a = inject x ∧ b = inject y ∧ Correct stops span x y s out.1.1) ∨
          (¬ (Numeric a ∧ Numeric b) ∧ out.1.1 = .failure (typeError span (toStr "**")))))

theorem mismatch_error (text : Text) (span : Span) (op : Str) :
    mismatch span op = .ok (typeError span op) := by
  simp only [mismatch_at, make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
    core.convert.IntoFrom.into, text.2.1, feelite.eval.failure.semantic_stop, typeError]

theorem arithmetic_error (text : Text) (calculate : Calculate) (join : Join)
    (slots : WideSlots) (span : Span) (op : BoundaryCallerSpec.Arithmetic) (a b : Value)
    (bad : compatible (token op) a b = false) :
    ordinary calculate join slots span op a b = .ok (.Err (typeError span (label op)), slots) := by
  rw [OperatorOperands.rejected _ _ _ _ _ _ _ bad, mismatch_error text]
  simp only [failed, OperatorOperands.withSlots, Std.bind_ok]

private theorem numeric_injected {v : Value} (h : Numeric v) : ∃ n, v = inject n := by
  rcases h with eq | ⟨n, eq⟩
  · exact ⟨none, eq⟩
  · exact ⟨some n, eq⟩

theorem operands :
  Text → feelite.Feelite.IntegerProjectionPremises.Contracts → BoundaryCallerPremises.ExponentContracts →
  BoundaryFinalStatementTypes.PowerLibraryContracts →
  RoundedPowerComposition.Premises →
  ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff →
  RoundedPowerDriver.CoreUnits →
  (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) → RoundedPowerStageBoundProof.CoreContracts →
  RoundedPowerStageBoundDigits.RPositionFor RoundedPowerStageBoundDigits.extractedRightmost →
  OperandCompletion := by
  intro text integers exponents lib p gap std domain stageStd rpos start input initial ctx limits s remaining option
    selected init trace stops span a b valid reads content
  have completeCall := complete text integers exponents lib p gap std domain stageStd rpos option selected init trace
  dsimp only
  unfold applyPower
  simp only [OperandCall.syntax.ast.Op.text, Std.bind_ok]
  by_cases numeric : Numeric a ∧ Numeric b
  · have compatibleRun := (compatible_iff .Power a b).2 (Or.inl numeric)
    rw [ite_eq_left compatibleRun]
    obtain ⟨x, ax⟩ := numeric_injected numeric.1
    obtain ⟨y, hb⟩ := numeric_injected numeric.2
    simp only [ax, hb, projection, Std.bind_ok]
    obtain ⟨observes, returns⟩ := completeCall stops span x y valid (reads x y ax hb)
      (content.imp (fun noWide => noWide x y ax hb) id)
    exact ⟨fun out ran => by
      obtain ⟨validOut, left, correct⟩ := observes out ran
      exact ⟨validOut, left, Or.inl ⟨x, y, rfl, rfl, correct⟩⟩,
      fun h => returns (h x y rfl rfl)⟩
  · have bad : compatible .Power a b = false := by
      simp [← Bool.not_eq_true, compatible_iff, numeric]
    simp only [bad, Bool.false_eq_true, ite_false, mismatch_error text, Std.bind_ok]
    exact ⟨fun _ ran => by cases Result.ok_injective ran; exact ⟨valid, le_rfl, Or.inr ⟨numeric, rfl⟩⟩,
      fun _ => ⟨_, rfl⟩⟩


theorem terminates (target : LinkedPower.OperationTarget) (text : Text)
    {slots : WideSlots} {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining : Usize}
    (hs : scale.val ≤ 38) (validSlots : ValidSlots slots) :
  ∃ (outcome : Ended) (left : Usize) (out : WideSlots),
      LinkedPower.operate slots stops span base exponent scale remaining = .ok ((outcome, left), out) ∧
      ValidSlots out ∧
      left.val ≤ remaining.val ∧ (outcome = .stopped → ∃ index, stops index = true) := by
  cases dispatch target (stops := stops) (span := span) (base := base) (exponent := exponent)
      (slots := slots) hs with
  | missing _ eq => exact ⟨_, _, slots, eq, validSlots, le_rfl, by simp⟩
  | immediate n eq => exact ⟨_, _, slots, eq, validSlots, le_rfl, by simp⟩
  | reject err _ eq =>
    refine ⟨.failure (rejection span err), remaining, slots, ?_, validSlots, le_rfl, by simp⟩
    rw [eq]
    simp only [rejected, domain_error text, Std.bind_ok]
  | overflow _ _ _ _ _ _ _ _ eq =>
    refine ⟨.failure (overflow span (toStr "**")), remaining, slots, ?_, validSlots, le_rfl, by simp⟩
    rw [eq]
    simp only [rejectedOverflow, range_error text, Std.bind_ok]
  | certified b e k bas exp integer inRange nz kn _ _ =>
    obtain ⟨_, _, exponentCases⟩ := (target slots stops span base exponent scale remaining hs).2 e exp trivial
    obtain ⟨_, _, _, _, classify⟩ := (exponentCases k integer inRange).2 b bas trivial
    rcases classify nz kn with ⟨operands, _, eq, ends⟩ | ⟨_, _, ⟨_, ret⟩ | ⟨_, n, ret, _⟩⟩
    rotate_left
    · refine ⟨.failure (overflow span (toStr "**")), remaining, slots, ?_, validSlots, le_rfl, by simp⟩
      exact ret.trans (by simp only [range_error text, Std.bind_ok])
    · exact ⟨.value (some n), remaining, slots, ret, validSlots, le_rfl, by simp⟩
    rcases ends validSlots with ⟨⟨result, left⟩, out, ret, balance, post⟩ |
      ⟨_, left, out, balance, ret⟩
    · refine ⟨ended result, left, out, ?_, drive_valid validSlots ret, balance, ?_⟩
      · simp only [eq, lifted, ret, Std.bind_ok, Std.uncurry_apply_pair]
      · cases result <;> simp [ended, *]
    · have failureRun : LinkedPower.drive slots stops span operands remaining =
          .ok ((.failure (overflow span (toStr "**")), left), out) := by
        simp only [ret, range_error text, Std.bind_ok]
      exact ⟨.failure (overflow span (toStr "**")), left, out,
        by simp only [eq, lifted, failureRun, Std.bind_ok, Std.uncurry_apply_pair, ended],
        drive_valid validSlots failureRun, balance, by simp⟩

#print axioms terminates
#print axioms complete
#print axioms mismatch_error
#print axioms arithmetic_error
#print axioms operands

end Feelite.PowerCompletion
