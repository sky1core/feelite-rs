import PowerPass
import PowerCompletion

namespace Feelite.PowerBinary

open Aeneas Aeneas.Std ControlFlow
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open PowerBudgetExtract.eval.state (Evaluation)
open PowerDiagnostics (Text)
open PowerAccountSpend (Checked OptionResult)
open PowerOperation (ended)
open RoundedPowerDriver (Ended spend)
open BinaryExtract.eval (operate_binary operate_binary_loop)
open OperandCall.value (Value)
open OperatorOperands (applyPower inject Numeric)
open PowerAccountResults (Accounted)
open PowerBudgetInputs (CheckedOption)
open PowerCompletion (Correct typeError NoWide PowerRead PowerReturns)
open RestatementView (ValidSlots StoreReturnsAt StoreValue Run)
open feelite.number (WideSlots)
open private bind_result from PowerBudgetInputs
open private drive_valid from LinkedPowerCalls

def StateAfter (s out : Evaluation) (left : Usize) : Prop :=
  out = { s with operations := left, wide_slots := out.wide_slots } ∧ ValidSlots out.wide_slots

private theorem drive_replay (text : Text) (opt : OptionResult)
    {s : Evaluation} {stop : Bool} {span : Span} {ops : PowerOperands}
    {e : Ended} {left : Usize} {out : WideSlots} (test : Checked s stop)
    (run : LinkedPower.drive s.wide_slots (fun _ => stop) span ops s.operations = .ok ((e, left), out)) :
    ∃ reply, operate_binary_loop s.input s.wide_slots s.context s.callbacks s.automatic_scale
        s.division_mode s.operations s.memory_remaining s.warnings span (toStr "**") ops
        feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL =
      .ok (reply, {s with operations := left, wide_slots := out}) ∧
      reports span (toStr "**") reply (ended e) := by
  have main : ∀ (fuel i : ℕ) (p : PowerPrecision) (t : Evaluation),
      0 < p.val → Usize.max < p.val + fuel → Checked t stop →
      loop (LinkedPower.pass (fun _ => stop) span ops) (i, t.operations, p, t.wide_slots) =
        .ok ((e, left), out) →
      ∃ reply, operate_binary_loop t.input t.wide_slots t.context t.callbacks t.automatic_scale
          t.division_mode t.operations t.memory_remaining t.warnings span (toStr "**") ops p =
        .ok (reply, {t with operations := left, wide_slots := out}) ∧
        reports span (toStr "**") reply (ended e) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i p t _ enough
      have le : p.val ≤ Usize.max := by scalar_tac
      omega
    | succ fuel ih =>
      intro i p t pos enough check result
      rw [loop.eq_1] at result
      obtain ⟨event, body, rest⟩ := bind_result result
      have next := pass text opt check body
      rcases event with (⟨j, remaining, q, slots⟩ | ⟨⟨result, rem⟩, slots⟩)
      · obtain ⟨rfl, twice, actual⟩ := next
        obtain ⟨reply, final, report⟩ :=
          ih (i + 1) q {t with operations := remaining, wide_slots := slots}
            (by omega) (by omega) check rest
        refine ⟨reply, ?_, report⟩
        unfold operate_binary_loop
        rw [loop.eq_1]
        simp only [actual, Std.bind_ok]
        exact final
      · obtain ⟨pair, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
        obtain ⟨reply, actual, report⟩ := next
        refine ⟨reply, ?_, report⟩
        unfold operate_binary_loop
        rw [loop.eq_1]
        simp only [actual, Std.bind_ok]
  exact main (Usize.max + 1) 0 _ s
    (by unfold feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL; scalar_tac)
    (by omega) test run

theorem drive :
  Text → OptionResult → ∀ (s : Evaluation) stop span ops e left slots',
    ValidSlots s.wide_slots → Checked s stop →
    LinkedPower.drive s.wide_slots (fun _ => stop) span ops s.operations = .ok ((e, left), slots') →
    ValidSlots slots' ∧ ∃ reply out,
      operate_binary_loop s.input s.wide_slots s.context s.callbacks s.automatic_scale
        s.division_mode s.operations s.memory_remaining s.warnings span (toStr "**") ops
        feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL = .ok (reply, out) ∧
      StateAfter s out left ∧ out.wide_slots = slots' ∧ reports span (toStr "**") reply (ended e) := by
  intro text opt s stop span ops e left slots valid check run
  have validOut := drive_valid valid run
  obtain ⟨reply, actual, report⟩ := drive_replay text opt check run
  exact ⟨validOut, reply, _, actual, ⟨rfl, validOut⟩, rfl, report⟩

theorem requests (text : Text) (opt : OptionResult)
    {s : Evaluation} {stop : Bool} {span : Span}
    {x y : Option Number} {outcome : PowerOperation.Ended} {left : Usize}
    (test : Checked s stop) {slots' : WideSlots}
    (run : LinkedPower.operate s.wide_slots (fun _ => stop) span x y s.automatic_scale s.operations =
      .ok ((outcome, left), slots')) :
  ∃ reply, prepared s span x y = .ok (reply, {s with operations := left, wide_slots := slots'}) ∧
    reports span (toStr "**") reply outcome := by
  unfold LinkedPower.operate PowerOperation.operateWith at run
  obtain ⟨⟨request, preparedSlots⟩, call, rest⟩ := bind_result run
  simp only [prepared, call, Std.bind_ok, Std.uncurry_apply_pair]
  rcases request with ((n | ops) | failure)
  · cases Result.ok_injective rest
    exact ⟨_, rfl, rfl⟩
  · unfold PowerOperation.lifted at rest
    obtain ⟨⟨⟨e, left⟩, slots⟩, loopRun, final⟩ := bind_result rest
    cases Result.ok_injective final
    exact drive_replay text opt (s := {s with wide_slots := preparedSlots}) test loopRun
  · cases Result.ok_injective rest
    exact ⟨_, rfl, rfl⟩

theorem simulation :
  Text → OptionResult → ∀ (s : Evaluation) stop span a b outcome left slots',
    ValidSlots s.wide_slots → Checked s stop →
    applyPower s.wide_slots (fun x y => LinkedPower.operate s.wide_slots (fun _ => stop) span x y
      s.automatic_scale s.operations) span a b s.operations = .ok ((outcome, left), slots') →
    ValidSlots slots' ∧ ∃ reply out, operate_binary s span .Power a b = .ok (reply, out) ∧
      StateAfter s out left ∧ out.wide_slots = slots' ∧ reports span (toStr "**") reply outcome := by
  intro text opt s stop span a b outcome left slots valid check run
  rw [dispatch]
  simp only [applyPower, OperandCall.syntax.ast.Op.text, Std.bind_ok] at run
  split
  · rename_i allow
    rw [ite_eq_left allow] at run
    obtain ⟨x, hx, rest⟩ := bind_result run
    obtain ⟨y, hy, rest⟩ := bind_result rest
    simp only [hx, hy, Std.bind_ok]
    have validOut := LinkedPower.operate_preserves_slots valid rest
    obtain ⟨reply, actual, report⟩ := requests text opt check rest
    exact ⟨validOut, reply, _, actual, ⟨rfl, validOut⟩, rfl, report⟩
  · rename_i bad
    rw [ite_eq_right bad, PowerCompletion.mismatch_error text] at run
    rw [PowerCompletion.mismatch_error text]
    simp only [Std.bind_ok] at run ⊢
    cases Result.ok_injective run
    exact ⟨valid, _, s, rfl, ⟨rfl, valid⟩, rfl, rfl⟩

private theorem pass_returns (text : Text) (opt : OptionResult)
    {s : Evaluation} {stop : Bool} {span : Span} {ops : PowerOperands}
    (i : ℕ) {p : PowerPrecision} (check : Checked s stop) {step}
    (ret : operate_binary_loop.body span (toStr "**") ops s.input s.wide_slots s.context
      s.callbacks s.automatic_scale s.division_mode s.operations s.memory_remaining s.warnings p = .ok step) :
    ∃ event, LinkedPower.pass (fun _ => stop) span ops (i, s.operations, p, s.wide_slots) =
      .ok event := by
  unfold operate_binary_loop.body at ret
  obtain ⟨⟨count, width⟩, bound, ret⟩ := bind_result ret
  obtain ⟨blocks, wide, ret⟩ := bind_result ret
  obtain ⟨units, product, ret⟩ := bind_result ret
  have debit := charge text opt s span (toStr "**") units stop (fun _ => check)
  unfold LinkedPower.pass RoundedPowerDriver.passWith
  simp only [bound, wide, product, Std.bind_ok, Std.uncurry_apply_pair]
  cases spent : spend stop s.operations units with
  | inr e => exact ⟨_, rfl⟩
  | inl left =>
    simp only [spent] at debit
    simp only [debit, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      Std.uncurry_apply_pair] at ret
    obtain ⟨⟨stage, slots⟩, finish, ret⟩ := bind_result ret
    unfold RoundedPowerDriver.settleWith
    rcases stage with ((n | _) | f)
    · exact ⟨done ((.value n, left), slots), by
        simp only [finish, Std.bind_ok, Std.uncurry_apply_pair]⟩
    · simp only [Std.bind_ok, Std.uncurry_apply_pair] at ret
      obtain ⟨next, doubled, _⟩ := bind_result ret
      exact ⟨cont (i + 1, left, next, slots), by
        simp only [finish, doubled, Std.bind_ok, Std.uncurry_apply_pair]⟩
    · exact ⟨done ((.failure f, left), slots), by
        simp only [finish, Std.bind_ok, Std.uncurry_apply_pair]⟩

private theorem drive_returns (text : Text) (opt : OptionResult)
    {s : Evaluation} {stop : Bool} {span : Span} {ops : PowerOperands}
    (check : Checked s stop) {reply out}
    (ret : operate_binary_loop s.input s.wide_slots s.context s.callbacks s.automatic_scale
      s.division_mode s.operations s.memory_remaining s.warnings span (toStr "**") ops
      feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL = .ok (reply, out)) :
    ∃ result, LinkedPower.drive s.wide_slots (fun _ => stop) span ops s.operations = .ok result := by
  have main : ∀ (fuel i : ℕ) (p : PowerPrecision) (t : Evaluation),
      0 < p.val → Usize.max < p.val + fuel → Checked t stop →
      operate_binary_loop t.input t.wide_slots t.context t.callbacks t.automatic_scale
        t.division_mode t.operations t.memory_remaining t.warnings span (toStr "**") ops p = .ok (reply, out) →
      ∃ result, loop (LinkedPower.pass (fun _ => stop) span ops) (i, t.operations, p, t.wide_slots) =
        .ok result := by
    intro fuel
    induction fuel with
    | zero =>
      intro i p t _ enough
      have le : p.val ≤ Usize.max := by scalar_tac
      omega
    | succ fuel ih =>
      intro i p t pos enough check ret
      unfold operate_binary_loop at ret
      rw [loop.eq_1] at ret
      obtain ⟨actual, body, rest⟩ := bind_result ret
      obtain ⟨event, linked⟩ := pass_returns text opt i check body
      have next := pass text opt check linked
      rw [loop.eq_1, linked, Std.bind_ok]
      rcases event with (⟨j, remaining, q, slots⟩ | ⟨⟨result, rem⟩, slots⟩)
      · obtain ⟨rfl, twice, actualEq⟩ := next
        cases Result.ok_injective (body.symm.trans actualEq)
        exact ih (i + 1) q {t with operations := remaining, wide_slots := slots}
          (by omega) (by omega) check rest
      · exact ⟨_, rfl⟩
  exact main (Usize.max + 1) 0 _ s
    (by unfold feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL; scalar_tac)
    (by omega) check ret

private theorem simulation_returns (text : Text) (opt : OptionResult)
    {s : Evaluation} {stop : Bool} {span : Span} {a b : Value} {reply out}
    (check : Checked s stop) (ret : operate_binary s span .Power a b = .ok (reply, out)) :
    ∃ result, applyPower s.wide_slots
      (fun x y => LinkedPower.operate s.wide_slots (fun _ => stop) span x y s.automatic_scale s.operations)
      span a b s.operations = .ok result := by
  rw [dispatch] at ret
  unfold applyPower
  simp only [OperandCall.syntax.ast.Op.text, Std.bind_ok]
  by_cases compatible : OperatorOperands.compatible .Power a b = true
  · rw [ite_eq_left compatible] at ret ⊢
    obtain ⟨x, hx, ret⟩ := bind_result ret
    obtain ⟨y, hy, ret⟩ := bind_result ret
    unfold prepared at ret
    obtain ⟨⟨request, preparedSlots⟩, call, ret⟩ := bind_result ret
    simp only [hx, hy, LinkedPower.operate, PowerOperation.operateWith, call, Std.bind_ok, Std.uncurry_apply_pair]
    rcases request with ((n | ops) | failure)
    · exact ⟨_, rfl⟩
    · obtain ⟨⟨⟨outcome, left⟩, slots⟩, run⟩ := drive_returns text opt (s := {s with wide_slots := preparedSlots}) check ret
      exact ⟨((ended outcome, left), slots), by
        simp only [PowerOperation.lifted, run, Std.bind_ok, Std.uncurry_apply_pair]⟩
    · exact ⟨_, rfl⟩
  · rw [ite_eq_right compatible] at ret ⊢
    obtain ⟨f, mismatch, _⟩ := bind_result ret
    exact ⟨((.failure f, s.operations), s.wide_slots), by simp only [mismatch, Std.bind_ok]⟩

def BinaryOutcome (s : Evaluation) (stop : Bool) (span : Span) (a b : Value)
    (reply : Outcome Value) (out : Evaluation) : Prop :=
  ∃ left outcome, StateAfter s out left ∧
    reports span (toStr "**") reply outcome ∧ left.val ≤ s.operations.val ∧
    ((∃ x y, a = inject x ∧ b = inject y ∧ Correct (fun _ => stop) span x y s.automatic_scale outcome) ∨
      (¬ (Numeric a ∧ Numeric b) ∧ outcome = .failure (typeError span (toStr "**"))))

def BinaryTarget : Prop :=
  ∀ {s start : Evaluation} {stop : Bool} {input initial ctx limits},
    CheckedOption → PowerScaleInputs.Selected initial →
    Evaluation.with_context input initial ctx start.wide_slots limits = .ok start →
    Accounted start.automatic_scale start.operations s.automatic_scale s.operations →
    Checked s stop → ValidSlots s.wide_slots → ∀ span a b,
    (∀ x y, a = inject x → b = inject y → PowerRead x y) →
    ((∀ x y, a = inject x → b = inject y →
      NoWide s.wide_slots (fun _ => stop) span x y s.automatic_scale s.operations) ∨ StoreValue) →
    Run (∀ x y, a = inject x → b = inject y →
      PowerReturns s.wide_slots (StoreReturnsAt s.wide_slots) (fun _ => stop) span x y s.automatic_scale s.operations)
      (operate_binary s span .Power a b) (fun (reply, out) => BinaryOutcome s stop span a b reply out)

theorem correct :
  Text → OptionResult → feelite.Feelite.IntegerProjectionPremises.Contracts → BoundaryCallerPremises.ExponentContracts →
  BoundaryFinalStatementTypes.PowerLibraryContracts →
  RoundedPowerComposition.Premises →
  ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff →
  RoundedPowerDriver.CoreUnits → (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) →
  RoundedPowerStageBoundProof.CoreContracts →
  RoundedPowerStageBoundDigits.RPositionFor RoundedPowerStageBoundDigits.extractedRightmost →
  BinaryTarget := by
  intro text opt integers exponents lib p gap std domain stageStd rpos s start stop input initial ctx limits
    option selected init trace check valid span a b reads content
  have initAt : Evaluation.with_context input initial ctx s.wide_slots limits =
      .ok {start with wide_slots := s.wide_slots} := by
    unfold Evaluation.with_context at init ⊢
    obtain ⟨callbacks, call, rest⟩ := bind_result init
    obtain ⟨mode, modeCall, rest⟩ := bind_result rest
    simp only [call, modeCall, Std.bind_ok]
    exact congrArg (fun t : Evaluation => Result.ok {t with wide_slots := s.wide_slots})
      (Result.ok_injective rest)
  have complete : PowerCompletion.OperandCompletion :=
    PowerCompletion.operands text integers exponents lib p gap std domain stageStd rpos
  unfold PowerCompletion.OperandCompletion at complete
  obtain ⟨observes, returns⟩ :=
    complete (start := {start with wide_slots := s.wide_slots}) option selected initAt
      trace (fun _ => stop) span a b valid reads content
  have replay := simulation text opt s stop span a b
  constructor
  · rintro ⟨reply, out⟩ eq
    obtain ⟨⟨⟨outcome, left⟩, slots⟩, run⟩ := simulation_returns text opt check eq
    obtain ⟨_, reply', out', eq', state, _, report⟩ := replay outcome left slots valid check run
    obtain ⟨_, le, classified⟩ := observes _ run
    cases Result.ok_injective (eq.symm.trans eq')
    exact ⟨left, outcome, state, report, le, classified⟩
  · intro ret
    obtain ⟨⟨⟨outcome, left⟩, slots⟩, run⟩ := returns ret
    obtain ⟨_, reply, out, eq, _⟩ := replay outcome left slots valid check run
    exact ⟨(reply, out), eq⟩

end Feelite.PowerBinary

#print axioms Feelite.PowerBinary.drive
#print axioms Feelite.PowerBinary.requests
#print axioms Feelite.PowerBinary.simulation
#print axioms Feelite.PowerBinary.correct
