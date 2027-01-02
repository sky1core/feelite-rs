import ArithmeticRegisters

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (StoreReturns StoreValue ValidSlots Run IsNarrow WideReads stored)
open LinearArithmeticExtract.eval.source_eval (Machine run_next)
open OutcomeCall.syntax.ast (Expr)
open OperandCall.value (Value)
open LinearArithmeticExtract.eval.linear (LinearProgram Site Operand)
open PowerBudgetExtract.eval.state (Evaluation)
open ExactOperators.Checks (symbol operatorName)
open BinaryExtract.eval (operate_binary)

noncomputable section

private theorem step_can_return {schedule program cursor}
    (ready : CanReturn (atLoop schedule program cursor)) :
    CanReturn (scheduleStep schedule program cursor) := by
  unfold atLoop at ready
  rw [run_next.answer.scheduled_next] at ready
  exact ready.before_bind

private theorem checked_return {m : Result α} {returns : Prop} {post : α → Prop}
    (run : Run returns m post) (ready : CanReturn m)
    (fromStore : StoreReturns → returns) : ∃ out, m = .ok out ∧ post out := by
  obtain ⟨out, returned⟩ := ready.elim (fun store => run.2 (fromStore store)) id
  exact ⟨out, returned, run.1 out returned⟩

private theorem store_returns_at (store : StoreReturns) (slots : feelite.number.WideSlots)
    (w : feelite.number.WideNumber) : RestatementView.StoreReturnsAt slots w :=
  ⟨store.2 ⟨w⟩, fun _ => store.1 w⟩

theorem copy_operand_step {schedule program mark destination} (cursor : Cursor)
    {dest : U32} {site : Site} {index : U32} {n : Number}
    (located : Instructions.At program cursor.machine (.Copy dest (.Constant index)) site)
    (uses : AccessesFrom mark destination (.Copy dest (.Constant index)))
    (base : cursor.machine.base = 0#usize)
    (present : OperandContains program cursor.machine (.Constant index) n)
    (fits : dest.val < cursor.machine.registers.val.length)
    (active : schedule cursor.machine.pc cursor.state.context = .ok false)
    (enough : 0 < cursor.budget.remaining.val) (pcRoom : cursor.machine.pc.val < U32.max)
    (ready : CanReturn (atLoop schedule program cursor))
    (content : ∀ pc, (cursor.machine.pc + 1#u32 : Result U32) = .ok pc →
      CopyContent program { cursor.machine with pc } (.Constant index)) :
    ∃ next, Prefix schedule program 1 cursor next ∧ next.state = cursor.state ∧
      next.machine.pc.val = cursor.machine.pc.val + 1 ∧
      RegisterFrame mark destination cursor.machine next.machine ∧
      next.machine.registers.val[dest.val]? = some (.Number n) := by
  obtain ⟨pc, advanced, nextPc⟩ := increment cursor.machine.pc pcRoom
  let m := { cursor.machine with pc }
  have stepped := Instructions.step_copy (schedule cursor.machine.pc) cursor.state program
    cursor.machine cursor.budget located
  obtain ⟨remaining, debited, admitted⟩ := guard_admitted _ _ _ _ _ _ _ active enough
  have entered : scheduleStep schedule program cursor = _ := stepped.trans admitted
  rw [advanced] at entered
  let next : Cursor := ⟨cursor.state, update_register m dest (.Number n), remaining⟩
  have done : scheduleStep schedule program cursor = .ok (.Ok .Continue, next.state, next.machine, next.budget) := by
    have nextReady := step_can_return ready
    rw [entered] at nextReady
    simp only [Std.bind_ok] at nextReady
    have read := read_number m program (.Constant index) n base present
      (content pc advanced) nextReady.before_bind
    have write := write_register m dest (.Number n) base fits
    dsimp only [m] at read write
    simpa only [Std.bind_ok, Std.uncurry_apply_pair, read, consumed, write] using entered
  exact ⟨next, .advance done debited nextPc (.empty next), rfl, nextPc,
    (advance_frame cursor.machine pc mark destination).then (write_frame m mark dest destination (.Number n) uses.1),
    update_self m dest (.Number n) fits⟩

theorem binary_operands_step {schedule program mark destination} (cursor : Cursor)
    {a b s t u left right} {q r : ℚ}
    (lhs : Lowered a none s left t) (rhs : Lowered b none t right u)
    {op : Operation} {dest : U32} {site : Site} (x y : Number)
    (located : Instructions.At program cursor.machine (.Binary (symbol op) dest left right) site)
    (uses : AccessesFrom mark destination (.Binary (symbol op) dest left right))
    (base : cursor.machine.base = 0#usize)
    (leftValue : OperandContains program cursor.machine left x)
    (rightValue : OperandContains program cursor.machine right y)
    (fits : dest.val < cursor.machine.registers.val.length)
    (active : schedule cursor.machine.pc cursor.state.context = .ok false)
    (enough : 0 < cursor.budget.remaining.val) (pcRoom : cursor.machine.pc.val < U32.max)
    (calls : ExactOperators.Calls) (text : PowerDiagnostics.Text)
    (storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (valid : ValidSlots cursor.state.wide_slots)
    (leftRep : OperandRepresentation a q left x) (rightRep : OperandRepresentation b r right y)
    (ready : CanReturn (atLoop schedule program cursor))
    (content : ∀ pc, (cursor.machine.pc + 1#u32 : Result U32) = .ok pc →
      let m := { cursor.machine with pc }
      CopyContent program m left ∧
      ∀ a afterLeft, m.read program left = .ok (.Number a, afterLeft) →
        CopyContent program afterLeft right ∧
        ∀ b afterRight, afterLeft.read program right = .ok (.Number b, afterRight) →
          (IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads) ∧
          DecimalArithmetic.ArithmeticContent op a b) :
    let total := combined op q r
    (Fits 76 total → ∃ n next, Holds (stored n) total ∧ Canonical (stored n).1 ∧
      Prefix schedule program 1 cursor next ∧ ExactOperators.Checks.preservesState cursor.state next.state ∧
      next.machine.pc.val = cursor.machine.pc.val + 1 ∧
      RegisterFrame mark destination cursor.machine next.machine ∧
      next.machine.registers.val[dest.val]? = some (.Number n)) ∧
    (¬Fits 76 total → ∃ (afterRead : Machine) (remaining : LinearArithmeticExtract.eval.state.StepBudget),
      remaining.remaining.val + 1 = cursor.budget.remaining.val ∧
      scheduleStep schedule program cursor =
        .ok (.Err (PowerDiagnostics.overflow site.span (operatorName op)), cursor.state, afterRead, remaining)) := by
  obtain ⟨pc, advanced, nextPc⟩ := increment cursor.machine.pc pcRoom
  let m := { cursor.machine with pc }
  have stepped := Instructions.step_binary (schedule cursor.machine.pc) cursor.state program
    cursor.machine cursor.budget located
  obtain ⟨remaining, debited, admitted⟩ := guard_admitted _ _ _ _ _ _ _ active enough
  have entered : scheduleStep schedule program cursor = _ := stepped.trans admitted
  rw [advanced] at entered
  simp only [Std.bind_ok] at entered
  let reads := consumed (consumed m left) right
  have nextReady := step_can_return ready
  rw [entered] at nextReady
  have conditions := content pc advanced
  have leftRead := read_number m program left x base leftValue conditions.1 nextReady.before_bind
  have leftConsumed := conditions.2 x (consumed m left) leftRead
  have stillPresent := right_survives_read lhs rhs m program x y leftValue rightValue
  have leftHeld := (leftRep.of_copy leftValue conditions.1).1.1
  dsimp only [m] at leftRead
  simp only [leftRead, Std.bind_ok, Std.uncurry_apply_pair] at entered nextReady
  have rightRead := read_number (consumed m left) program right y
    ((consumed_base m left).trans base) stillPresent leftConsumed.1 nextReady.before_bind
  have rightHeld := (rightRep.of_copy stillPresent leftConsumed.1).1.1
  have arguments := leftConsumed.2 y reads rightRead
  dsimp only [m] at rightRead
  simp only [rightRead, Std.bind_ok, Std.uncurry_apply_pair] at entered nextReady
  have capacity : reads.registers.val.length = cursor.machine.registers.val.length := by
    simp only [reads, consumed_capacity, m]
  have sameBase : reads.base = 0#usize := by
    simp only [reads, consumed_base, m, base]
  have samePc : reads.pc = pc := by
    simp only [reads, consumed_pc, m]
  have readable : IsNarrow x ∧ IsNarrow y ∨ WideReads := by
    rcases arguments.1 with narrow | wide
    · exact arguments.2.1.imp (fun y => ⟨narrow, y⟩) id
    · exact .inr wide
  have computations := binary_operands calls text storage cursor.state site op x y readable
  dsimp only at computations ⊢
  rw [leftHeld, rightHeld] at computations
  constructor
  · intro within
    obtain ⟨⟨reply, state⟩, computed, n, rfl, preserved, held, canonical, _⟩ :=
      checked_return (computations.1 within valid arguments.2.2) nextReady.before_bind
        (fun stores _ _ => .inr (fun w _ => store_returns_at stores cursor.state.wide_slots w))
    let wrote := update_register reads dest (.Number n)
    let next : Cursor := ⟨state, wrote, remaining⟩
    have write := write_register reads dest (.Number n) sameBase (by rw [capacity]; exact fits)
    dsimp only [reads, m] at write
    have done : scheduleStep schedule program cursor = .ok (.Ok .Continue, next.state, next.machine, next.budget) := by
      simpa only [computed, write, bind_tc_ok, Std.bind_ok, Std.uncurry_apply_pair] using entered
    have position : next.machine.pc.val = cursor.machine.pc.val + 1 := by
      change reads.pc.val = _
      rw [samePc]
      exact nextPc
    exact ⟨n, next, held, canonical, .advance done debited position (.empty next),
      preserved, position,
      (((advance_frame cursor.machine pc mark destination).then (read_frame m mark destination left uses.2.1)).then
        (read_frame (consumed m left) mark destination right uses.2.2)).then
          (write_frame reads mark dest destination (.Number n) uses.1),
      update_self reads dest (.Number n) (by rw [capacity]; exact fits)⟩
  · intro outside
    have refused := computations.2 outside
    exact ⟨reads, remaining, debited,
      by simpa only [refused, Std.bind_ok, Std.uncurry_apply_pair] using entered⟩

theorem negate_operand_step {schedule program mark destination} (cursor : Cursor)
    {dest : U32} {site : Site} {operand} {n : Number} {q : ℚ} {e : Expr}
    (located : Instructions.At program cursor.machine (.Negate dest operand) site)
    (uses : AccessesFrom mark destination (.Negate dest operand))
    (base : cursor.machine.base = 0#usize)
    (present : OperandContains program cursor.machine operand n)
    (input : OperandRepresentation e q operand n) (fits : dest.val < cursor.machine.registers.val.length)
    (active : schedule cursor.machine.pc cursor.state.context = .ok false)
    (enough : 0 < cursor.budget.remaining.val) (pcRoom : cursor.machine.pc.val < U32.max)
    (std : ExactNegation.Conversions) (storage : PublicClassificationPremises.StorageContracts True True)
    (valid : ValidSlots cursor.state.wide_slots)
    (ready : CanReturn (atLoop schedule program cursor))
    (content : ∀ pc, (cursor.machine.pc + 1#u32 : Result U32) = .ok pc →
      let m := { cursor.machine with pc }
      CopyContent program m operand ∧
      ∀ n after, m.read program operand = .ok (.Number n, after) →
        (IsNarrow n ∨ WideReads) ∧
        (∀ d, ExactNegation.signKernel n = .ok d → ¬ RestatementView.SelectsNarrow d → StoreValue)) :
    ∃ value next, Holds (stored value) (-q) ∧ Canonical (stored value).1 ∧
      Prefix schedule program 1 cursor next ∧ ExactOperators.Checks.preservesState cursor.state next.state ∧
      next.machine.pc.val = cursor.machine.pc.val + 1 ∧
      RegisterFrame mark destination cursor.machine next.machine ∧
      next.machine.registers.val[dest.val]? = some (.Number value) := by
  obtain ⟨pc, advanced, nextPc⟩ := increment cursor.machine.pc pcRoom
  let m := { cursor.machine with pc }
  have stepped := Instructions.step_negate (schedule cursor.machine.pc) cursor.state program
    cursor.machine cursor.budget located
  obtain ⟨remaining, debited, admitted⟩ := guard_admitted _ _ _ _ _ _ _ active enough
  have entered : scheduleStep schedule program cursor = _ := stepped.trans admitted
  rw [advanced] at entered
  simp only [Std.bind_ok] at entered
  let read := consumed m operand
  have nextReady := step_can_return ready
  rw [entered] at nextReady
  have conditions := content pc advanced
  have readInput := read_number m program operand n base present conditions.1 nextReady.before_bind
  have rules := conditions.2 n read readInput
  dsimp only [m] at readInput
  simp only [readInput, Std.bind_ok, Std.uncurry_apply_pair] at entered nextReady
  have capacity : read.registers.val.length = cursor.machine.registers.val.length := by
    simp only [read, consumed_capacity, m]
  have sameBase : read.base = 0#usize := (consumed_base m operand).trans base
  have signed := signed_operand std storage cursor.state site.span n
    (input.of_copy present conditions.1).1 valid rules.1.symm rules.2
  obtain ⟨⟨out, slots⟩, computed, value, rfl, held, canonical, slotsValid⟩ :=
    checked_return signed nextReady.before_bind
      (fun stores f _ => .inr (store_returns_at stores cursor.state.wide_slots ⟨f, (stored n).2⟩))
  let next : Cursor := ⟨{ cursor.state with wide_slots := slots },
    update_register read dest (.Number value), remaining⟩
  have write := write_register read dest (.Number value) sameBase (by rw [capacity]; exact fits)
  dsimp only [read, m] at write
  have done : scheduleStep schedule program cursor = .ok (.Ok .Continue, next.state, next.machine, next.budget) := by
    simpa only [computed, write, bind_tc_ok, Std.bind_ok, Std.uncurry_apply_pair] using entered
  have position : next.machine.pc.val = cursor.machine.pc.val + 1 := by
    change read.pc.val = _
    rw [consumed_pc]
    exact nextPc
  exact ⟨value, next, held, canonical, .advance done debited position (.empty next),
    ⟨slotsValid, by dsimp only [next]⟩, position,
    ((advance_frame cursor.machine pc mark destination).then (read_frame m mark destination operand uses.2)).then
      (write_frame read mark dest destination (.Number value) uses.1),
    update_self read dest (.Number value) (by rw [capacity]; exact fits)⟩

end
end Feelite.NestedArithmetic
