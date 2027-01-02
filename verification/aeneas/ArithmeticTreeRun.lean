import ArithmeticOperandRun
import ArithmeticSchedule
import ArithmeticPublication

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (StoreValue StoreReturns ValidSlots WideReads IsNarrow SelectsNarrow Run stored)
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open LinearArithmeticExtract.eval.linear (Lower Instr Operand Site LinearProgram)
open LinearArithmeticExtract.eval.source_eval (Machine evaluate)
open LinearArithmeticExtract.eval.state (StepBudget)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract (Polls)
open ExactOperators.Checks (symbol operatorName)

noncomputable section

def Checks.interrupted : Prop :=
  ∀ {e : Expr} {k : Nat} {op : Str} {x : Expected} {program : LinearProgram}
    (_tree : Calculation e k op x) (_compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok program)
    (s : Evaluation) (steps : Usize) (_stop : Polls.fixed s.context = .ok true),
    evaluate.answer s program steps = .ok (.Err (.Runtime .Cancelled), s)

theorem interrupted : Checks.interrupted := by
  intro e k op x program tree compiled s steps stop
  obtain ⟨out, last, site, plan, code, sites, _, _, _⟩ := lowered_root_plan tree compiled
  obtain ⟨pairs, order, body, positions⟩ := instruction_order plan
  rw [body] at code
  rw [positions] at sites
  simp only [start, initial, alloc.vec.Vec.new] at code sites
  have nonempty : 0 < pairs.length := by
    cases order <;> simp
  obtain ⟨m, made, _, zero, _⟩ := machine_initial program
  let first : Cursor := ⟨s, m, ⟨steps⟩⟩
  rw [← scheduled_fixed, start_scheduled _ _ _ _ _ _ made rfl]
  exact cancelled_at_guard (schedule := fun _ => Polls.fixed) (.empty first) order
    (code ▸ List.prefix_append _ _) (sites ▸ List.prefix_append _ _)
    (by change m.pc.val = 0; rw [zero]; rfl) nonempty stop

private structure Tables (a b : LinearProgram) : Prop where
  code : a.code.val <+: b.code.val
  sites : a.sites.val <+: b.sites.val
  constants : a.constants.val <+: b.constants.val

private theorem Tables.then {a b c : LinearProgram} (ab : Tables a b) (bc : Tables b c) :
    Tables a c :=
  ⟨ab.code.trans bc.code, ab.sites.trans bc.sites, ab.constants.trans bc.constants⟩

private theorem lowered_tables {e dest s out t} (plan : Lowered e dest s out t) :
    Tables s.program t.program := by
  obtain ⟨_, _, code, sites⟩ := instruction_order plan
  exact ⟨code ▸ List.prefix_append _ _, sites ▸ List.prefix_append _ _, constants_prefix plan⟩

private theorem emitted_tables {s t : Lower} {site : Site} {instruction : Instr} {pc : U32}
    (emit : Lower.emit_at s site instruction = .ok (pc, t)) : Tables s.program t.program := by
  obtain ⟨code, sites, constants⟩ := emit_delta emit
  exact ⟨code ▸ List.prefix_append _ _, sites ▸ List.prefix_append _ _, ⟨[], by simpa using congrArg (fun table => table.val) constants.symm⟩⟩

private structure AtPosition (code sites : Nat) (cursor : Cursor) : Prop where
  pc : cursor.machine.pc.val = code
  aligned : code = sites
  base : cursor.machine.base = 0#usize

private abbrev Position (lower : Lower) (cursor : Cursor) : Prop :=
  AtPosition lower.program.code.val.length lower.program.sites.val.length cursor

private theorem emitted_at {s t : Lower} {program : LinearProgram} {cursor : Cursor}
    {site : Site} {instruction : Instr} {pc : U32}
    (emit : Lower.emit_at s site instruction = .ok (pc, t))
    (tables : Tables t.program program) (atEnd : Position s cursor) :
    Instructions.At program cursor.machine instruction site := by
  obtain ⟨code, sites, _⟩ := emit_delta emit
  obtain ⟨codeTail, codeTable⟩ := tables.code
  obtain ⟨siteTail, siteTable⟩ := tables.sites
  constructor <;> apply vec_index
  · rw [atEnd.pc, ← codeTable, code, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [atEnd.pc, atEnd.aligned, ← siteTable, sites, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp

private theorem emitted_length {s t : Lower} {site : Site} {instruction : Instr} {pc : U32}
    (emit : Lower.emit_at s site instruction = .ok (pc, t)) :
    t.program.code.val.length = s.program.code.val.length + 1 ∧
    t.program.sites.val.length = s.program.sites.val.length + 1 := by
  obtain ⟨code, sites, _⟩ := emit_delta emit
  simp [code, sites]

private def fragment_output (destination : Option U32) (out : Operand) : Operand :=
  (destination.map Operand.Temp).getD out

def TreeContent (program : LinearProgram) (s : Evaluation) (steps : Usize) : Prop :=
  ∀ (first : Machine) (budget : StepBudget) (count : Nat) (cursor : Cursor),
    Machine.new program (alloc.vec.Vec.new Value) = .ok first →
    StepBudget.new steps = .ok budget →
    Prefix (fun _ => Polls.fixed) program count ⟨s, first, budget⟩ cursor →
    Polls.fixed cursor.state.context = .ok false → 0 < cursor.budget.remaining.val →
    ∀ (pc : U32), (cursor.machine.pc + 1#u32 : Result U32) = .ok pc →
      let m := {cursor.machine with pc}
      (∀ dest operand site, Instructions.At program cursor.machine (.Copy dest operand) site →
        CopyContent program m operand) ∧
      (∀ dest operand site, Instructions.At program cursor.machine (.Negate dest operand) site →
        CopyContent program m operand ∧
        ∀ n after, m.read program operand = .ok (.Number n, after) →
          (IsNarrow n ∨ WideReads) ∧
          (∀ d, ExactNegation.signKernel n = .ok d → ¬ SelectsNarrow d → StoreValue)) ∧
      (∀ (op : Operation) dest left right site,
        Instructions.At program cursor.machine (.Binary (symbol op) dest left right) site →
        CopyContent program m left ∧
        ∀ a afterLeft, m.read program left = .ok (.Number a, afterLeft) →
          CopyContent program afterLeft right ∧
          ∀ b afterRight, afterLeft.read program right = .ok (.Number b, afterRight) →
            (IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads) ∧
            DecimalArithmetic.ArithmeticContent op a b)

inductive Completion (program : LinearProgram) (first : Cursor) : Outcome Value → Evaluation → Prop where
  | finish {count last register pc site n next}
      (visited : Prefix (fun _ => Polls.fixed) program count first last)
      (located : Instructions.At program last.machine (.Finish register) site)
      (advanced : (last.machine.pc + 1#u32 : Result U32) = .ok pc)
      (read : Machine.take_temp {last.machine with pc} register = .ok (.Number n, next)) :
      Completion program first (.Ok (.Number n)) last.state
  | overflow {count last span operation next} {remaining : StepBudget}
      (visited : Prefix (fun _ => Polls.fixed) program count first last)
      (debited : remaining.remaining.val + 1 = last.budget.remaining.val)
      (ran : scheduleStep (fun _ => Polls.fixed) program last =
        .ok (.Err (PowerDiagnostics.overflow span operation), last.state, next, remaining)) :
      Completion program first (.Err (PowerDiagnostics.overflow span operation)) last.state

private theorem Completion.prepend {program first middle count out final}
    (visited : Prefix (fun _ => Polls.fixed) program count first middle)
    (done : Completion program middle out final) : Completion program first out final := by
  cases done with
  | finish path located advanced read => exact .finish (visited.then path) located advanced read
  | overflow path debited ran => exact .overflow (visited.then path) debited ran

theorem Completion.returned {program first out final} (done : Completion program first out final) :
    atLoop (fun _ => Polls.fixed) program first = .ok (out, final) := by
  cases done with
  | finish path located advanced read => exact finished_after path located advanced read
  | overflow path _ ran => exact failed_after path ran

private def Fragment (e : Expr) (s t : Lower) (destination : Option U32) (out : Operand)
    (program : LinearProgram) (first : Cursor) : Expected → Prop
  | .error (span, op) => ∃ final, ExactOperators.Checks.preservesState first.state final ∧
      Completion program first (.Err (PowerDiagnostics.overflow span (operatorName op))) final
  | .ok q => ∃ num last, OperandRepresentation e q (fragment_output destination out) num ∧
      OperandContains program last.machine (fragment_output destination out) num ∧
      Prefix (fun _ => Polls.fixed) program (t.program.code.val.length - s.program.code.val.length) first last ∧
      ExactOperators.Checks.preservesState first.state last.state ∧
      Position t last ∧ RegisterFrame s.next destination first.machine last.machine

private theorem state_context {s t : Evaluation} (h : ExactOperators.Checks.preservesState s t) :
    t.context = s.context := by
  have context := congrArg (fun state : Evaluation => state.context) h.2
  exact context

private theorem state_preserved {s t u : Evaluation} (st : ExactOperators.Checks.preservesState s t)
    (tu : ExactOperators.Checks.preservesState t u) : ExactOperators.Checks.preservesState s u := by
  refine ⟨tu.1, ?_⟩
  have eq := congrArg (fun state : Evaluation => { state with wide_slots := s.wide_slots }) tu.2
  exact eq.trans st.2

private def GuardedInstruction (instruction : Instr) : Prop :=
  (∃ dest operand, instruction = .Copy dest operand) ∨
  (∃ dest operand, instruction = .Negate dest operand) ∨
  (∃ op dest lhs rhs, instruction = .Binary op dest lhs rhs)

def Exhausted (program : LinearProgram) (first : Cursor) (state : Evaluation)
    (site : Site) (op : Str) : Prop :=
  ∃ last instruction body,
    Prefix (fun _ => Polls.fixed) program first.budget.remaining.val first last ∧
    last.state = state ∧ ExactOperators.Checks.preservesState first.state state ∧
    Instructions.At program last.machine instruction site ∧ GuardedInstruction instruction ∧
    scheduleStep (fun _ => Polls.fixed) program last =
      Instructions.guarded Polls.fixed last.state program last.machine last.budget site body ∧
    site.operation.text program = .ok op

private theorem Exhausted.after {program first middle count state site op}
    (visited : Prefix (fun _ => Polls.fixed) program count first middle)
    (preserved : ExactOperators.Checks.preservesState first.state middle.state)
    (exhausted : Exhausted program middle state site op) : Exhausted program first state site op := by
  obtain ⟨last, instruction, body, trace, same, remaining, located, kind, guard, spelling⟩ := exhausted
  exact ⟨last, instruction, body, visited.remaining ▸ visited.then trace, same,
    state_preserved preserved remaining, located, kind, guard, spelling⟩

private theorem Exhausted.returned {program first state site op}
    (text : PowerDiagnostics.Text) (active : Polls.fixed first.state.context = .ok false)
    (exhausted : Exhausted program first state site op) :
    atLoop (fun _ => Polls.fixed) program first = .ok (.Err (.Failure (limit site.span op)), state) := by
  obtain ⟨last, _, body, visited, rfl, preserved, _, _, guard, spelling⟩ := exhausted
  apply exhausted_after text visited site op body guard _ rfl spelling
  rw [state_context preserved]
  exact active

private theorem exhausted_at {program first last count instruction} {span : Span} {op : Str}
    (visited : Prefix (fun _ => Polls.fixed) program count first last)
    (preserved : ExactOperators.Checks.preservesState first.state last.state)
    (zero : last.budget.remaining.val = 0)
    (located : Instructions.At program last.machine instruction ⟨span, .Static op⟩)
    (guarded : GuardedInstruction instruction) :
    ∃ site op final, Exhausted program first final site op := by
  obtain ⟨body, guard⟩ := fetched_guard (schedule := fun _ => Polls.fixed) last located guarded
  have spent : count = first.budget.remaining.val := by simpa only [zero, Nat.add_zero] using visited.remaining
  exact ⟨_, _, _, last, instruction, body, spent ▸ visited, rfl, preserved, located, guarded, guard, rfl⟩

private theorem ready_after {schedule program count first last}
    (ready : CanReturn (atLoop schedule program first)) (path : Prefix schedule program count first last) :
    CanReturn (atLoop schedule program last) :=
  follow_prefix path ▸ ready

private theorem emitted_registers {s t : Lower} {site : Site} {instruction : Instr} {pc : U32}
    (emit : Lower.emit_at s site instruction = .ok (pc, t)) : t.registers = s.registers :=
  (emitted_state emit).2.1

private theorem run_number {e : Expr} {n copied : Number} {s t : Lower}
    {dest next regs index : U32} {destination : Option U32} {constants : alloc.vec.Vec Value}
    (kind : e.kind = .Number n) (classified : Classified (stored n))
    (alloc : reserveAt s destination = .ok (dest, next, regs))
    (clone : LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone n = .ok copied)
    (constant : LinearArithmeticExtract.eval.linear.append s.program.constants (.Number copied) =
      .ok (index, constants))
    (placed : placeAt { s with registers := regs, program := { s.program with constants } }
      e destination (.Constant index) = .ok t)
    {program : LinearProgram} {first : Cursor} (startAt : Position s first)
    (tables : Tables t.program program) (capacity : t.registers.val ≤ first.machine.registers.val.length)
    (room : t.program.code.val.length ≤ U32.max)
    (active : Polls.fixed first.state.context = .ok false)
    (valid : ValidSlots first.state.wide_slots)
    (ready : CanReturn (atLoop (fun _ => Polls.fixed) program first))
    (content : ∀ pc, (first.machine.pc + 1#u32 : Result U32) = .ok pc →
      ∀ dest operand site, Instructions.At program first.machine (.Copy dest operand) site →
        0 < first.budget.remaining.val → CopyContent program { first.machine with pc } operand) :
    Fragment e s t destination (.Constant index) program first (.ok (value (stored n))) ∨
      ∃ site op final, Exhausted program first final site op := by
  let initial := { s with registers := regs, program := { s.program with constants } }
  have plan := Lowered.number kind alloc clone constant placed
  have representation (content : IsNarrow copied ∨ RestatementView.WideCopyValue) :
      Representation e (value (stored n)) copied := by
    rw [copied_value clone content]
    exact ⟨⟨rfl, classified⟩, .inr kind⟩
  obtain ⟨indexAt, added⟩ := append_constants constant
  have consts : t.program.constants = constants := (place_state placed).2.2
  have found : program.constants.val[index.val]? = some (.Number copied) := by
    obtain ⟨tail, eq⟩ := tables.constants
    rw [← eq, consts, added, List.append_assoc, indexAt, List.getElem?_append_right (Nat.le_refl _)]
    simp
  cases destination with
  | none =>
    have same : initial = t := Result.ok_injective placed
    subst t
    exact .inl ⟨copied, first, representation, found, by simpa only [initial, Nat.sub_self] using Prefix.empty first,
      ⟨valid, by cases first.state; rfl⟩, startAt, .same _ _ _⟩
  | some reg =>
    let site : Site := ⟨e.span, .Static (toStr "evaluate")⟩
    change (do let (_, after) ← Lower.emit_at initial site (.Copy reg (.Constant index))
               .ok after) = .ok t at placed
    obtain ⟨⟨pc, done⟩, emit, eq⟩ := bind_result (by simpa only [bind_tc_eq] using placed)
    have same : done = t := Result.ok_injective eq
    subst done
    have lengths := emitted_length emit
    change t.program.code.val.length = s.program.code.val.length + 1 ∧
      t.program.sites.val.length = s.program.sites.val.length + 1 at lengths
    have atInstruction := emitted_at emit tables (show Position initial first from startAt)
    by_cases zero : first.budget.remaining.val = 0
    · exact .inr (exhausted_at (.empty first) ⟨valid, by cases first.state; rfl⟩ zero atInstruction
        (.inl ⟨_, _, rfl⟩))
    apply Or.inl
    have fits : reg.val < first.machine.registers.val.length := (register_allocation plan).2.2.2.2.trans_le capacity
    have used : AccessesFrom s.next (some reg) (.Copy reg (.Constant index)) := ⟨.inr rfl, trivial⟩
    obtain ⟨last, visited, stateEq, nextPc, frame, result⟩ :=
      copy_operand_step (schedule := fun _ => Polls.fixed) first atInstruction used
        startAt.base found fits active (by omega) (by have := startAt.pc; omega) ready
        (fun pc advance => content pc advance _ _ _ atInstruction (by omega))
    obtain ⟨pc, advanced, _⟩ := increment first.machine.pc (by have := startAt.pc; omega)
    have copyContent := content pc advanced _ _ _ atInstruction (by omega)
    have borrowed : ({ first.machine with pc } : Machine).borrow_operand program (.Constant index) =
        .ok (.Number copied) := by
      simp only [Machine.borrow_operand, Std.lift, vec_index program.constants index found, Std.bind_ok]
    have same : ExactOperators.Checks.preservesState first.state last.state := by
      rw [stateEq]
      exact ⟨valid, by cases first.state; rfl⟩
    refine ⟨copied, last, representation (copyContent copied borrowed), result, ?_,
      same, ⟨?_, ?_, frame.base.trans startAt.base⟩, frame⟩
    · rw [show t.program.code.val.length - s.program.code.val.length = 1 by omega]
      exact visited
    · rw [nextPc, startAt.pc, lengths.1]
    · have := startAt.aligned; omega

private theorem result_operand {s : Lower} {destination : Option U32} {dest next regs : U32}
    (alloc : reserveAt s destination = .ok (dest, next, regs)) :
    fragment_output destination (.Temp dest) = .Temp dest := by
  have eq := (reserve_result alloc).1
  cases destination <;> simp [fragment_output, eq]

private theorem append_prefix {program a b c start middle finish}
    (earlier : start ≤ middle) (later : middle ≤ finish)
    (left : Prefix (fun _ => Polls.fixed) program (middle - start) a b)
    (right : Prefix (fun _ => Polls.fixed) program (finish - middle) b c) :
    Prefix (fun _ => Polls.fixed) program (finish - start) a c := by
  rw [show finish - start = (middle - start) + (finish - middle) by omega]
  exact left.then right

open scoped Classical in
private theorem fragment {e : Expr} {k : Nat} {tag : Str} {x : Expected}
    (tree : Calculation e k tag x) (std : ExactNegation.Conversions) (calls : ExactOperators.Calls)
    (text : PowerDiagnostics.Text) (storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (signStorage : PublicClassificationPremises.StorageContracts True True)
    {destination : Option U32} {s t : Lower} {out : Operand} (plan : Lowered e destination s out t)
    {program : LinearProgram} {first : Cursor} (atStart : Position s first)
    (tables : Tables t.program program) (capacity : t.registers.val ≤ first.machine.registers.val.length)
    (room : t.program.code.val.length ≤ U32.max)
    (active : Polls.fixed first.state.context = .ok false)
    (valid : ValidSlots first.state.wide_slots)
    (ready : CanReturn (atLoop (fun _ => Polls.fixed) program first))
    {initial : Cursor} {steps : Nat} {stepLimit : Usize}
    (boot : Machine.new program (alloc.vec.Vec.new Value) = .ok initial.machine)
    (budget : StepBudget.new stepLimit = .ok initial.budget)
    (seen : Prefix (fun _ => Polls.fixed) program steps initial first)
    (content : TreeContent program initial.state stepLimit) :
    Fragment e s t destination out program first x ∨
      ∃ site op final, Exhausted program first final site op := by
  induction tree generalizing destination s t out first steps with
  | @number e n kind classified =>
    cases plan with
    | number kind' alloc clone constant placed =>
      cases kind.symm.trans kind'
      exact run_number kind classified alloc clone constant placed atStart tables capacity room active
        valid ready (fun pc advance dest operand site located fuel =>
          (content _ _ _ _ boot budget seen active fuel pc advance).1 dest operand site located)
    | negate kind' | binary kind' => cases kind.symm.trans kind'
  | @sign e a _ _ x kind child ih =>
    cases plan with
    | @negate _ _ s u v t dest next regs pc destination operand kind' alloc lowered emit finish =>
      cases kind.symm.trans kind'
      have sameProgram := finish_delta finish
      have sameRegs := finished_registers finish
      have lengths := emitted_length emit
      rw [← sameProgram] at lengths
      have before : s.program.code.val.length ≤ u.program.code.val.length :=
        (lowered_tables lowered).code.length_le
      have target := (register_allocation (.negate kind alloc lowered emit finish)).2.2.2.2
      have childCapacity : u.registers.val ≤ first.machine.registers.val.length := by
        simpa only [sameRegs, emitted_registers emit] using capacity
      have parentTables : Tables v.program program := sameProgram ▸ tables
      have answer := ih lowered (show Position { s with next, registers := regs } first from atStart)
        ((emitted_tables emit).then parentTables) childCapacity (by omega) active valid ready seen
      rcases answer with answer | stopped
      · match x with
        | .error (span, op) => exact .inl answer
        | .ok q =>
          obtain ⟨n, reached, rep, present, visited, sameState, position, frame⟩ := answer
          have debit : u.program.code.val.length - s.program.code.val.length + reached.budget.remaining.val =
              first.budget.remaining.val := visited.remaining
          by_cases zero : reached.budget.remaining.val = 0
          · exact .inr (exhausted_at visited sameState zero (emitted_at emit parentTables position)
              (.inr (.inl ⟨_, _, rfl⟩)))
          apply Or.inl
          have pcAt := position.pc
          have regAt : dest.val < reached.machine.registers.val.length := by
            rw [frame.capacity]
            exact ((reserve_result alloc).1 ▸ target).trans_le capacity
          have mark : s.next.val ≤ next.val := by rw [(reserve_result alloc).2.1]; exact Nat.le_max_left _ _
          have reads : ReadsFrom s.next operand := (operand_from lowered).relax mark
          have uses : AccessesFrom s.next destination (.Negate dest operand) :=
            ⟨(reserve_result alloc).1.symm ▸ destination_access s destination, reads⟩
          obtain ⟨num, last, holds, canonical, step, same, pcNext, kept, value⟩ :=
            negate_operand_step (schedule := fun _ => Polls.fixed) reached
              (emitted_at emit parentTables position) uses position.base present rep regAt
              (by rw [state_context sameState]; exact active) (by omega) (by omega) std signStorage
              sameState.1 (ready_after ready visited) (fun pc advance =>
                (content _ _ _ _ boot budget (seen.then visited)
                  (by rw [state_context sameState]; exact active) (by omega) pc advance).2.1
                  _ _ _ (emitted_at emit parentTables position))
          have path := append_prefix (finish := t.program.code.val.length) before (by omega) visited
            (by rw [show t.program.code.val.length - u.program.code.val.length = 1 by omega]; exact step)
          refine ⟨num, last, ?_, ?_, path, state_preserved sameState same,
            ⟨by rw [pcNext, pcAt, lengths.1], ?_, kept.base.trans position.base⟩, (frame.relax mark).then kept⟩
          · rw [result_operand alloc]
            exact ⟨holds, .inl canonical⟩
          · rw [result_operand alloc]
            exact value
          · have := position.aligned; omega
      · exact .inr stopped
    | number kind' | binary kind' => cases kind.symm.trans kind'
  | @apply e a b op _ _ _ _ x y kind left right ihl ihr =>
    cases plan with
    | @binary _ _ _ _ opName s u v w t dest next regs pc destination lhs rhs kind' alloc
        loweredLeft loweredRight spelling emit finish =>
      cases kind.symm.trans kind'
      have sameProgram := finish_delta finish
      have lengths := emitted_length emit
      rw [← sameProgram] at lengths
      have leftTables := lowered_tables loweredLeft
      have rightTables := lowered_tables loweredRight
      have leftGrowth : s.program.code.val.length ≤ u.program.code.val.length := leftTables.code.length_le
      have rightGrowth := rightTables.code.length_le
      have rightRegs := (register_allocation loweredRight).2.2.1
      have target := (register_allocation (.binary kind alloc loweredLeft loweredRight spelling emit finish)).2.2.2.2
      have rightCapacity : v.registers.val ≤ first.machine.registers.val.length := by
        simpa only [finished_registers finish, emitted_registers emit] using capacity
      have parentTables : Tables w.program program := sameProgram ▸ tables
      have beforeParent := (emitted_tables emit).then parentTables
      have leftAnswer := ihl loweredLeft (show Position { s with next, registers := regs } first from atStart)
        (rightTables.then beforeParent) (rightRegs.trans rightCapacity) (by omega) active valid ready seen
      rcases leftAnswer with leftAnswer | stopped
      · match x with
        | .error (span, op) => exact .inl leftAnswer
        | .ok q =>
          obtain ⟨n, middle, leftRep, leftValue, leftPath, leftState, leftAt, leftFrame⟩ := leftAnswer
          have leftDebit : u.program.code.val.length - s.program.code.val.length + middle.budget.remaining.val =
              first.budget.remaining.val := leftPath.remaining
          have rightAnswer := ihr loweredRight leftAt beforeParent (by rw [leftFrame.capacity]; exact rightCapacity)
            (by omega) (by rw [state_context leftState]; exact active) leftState.1
            (ready_after ready leftPath) (seen.then leftPath)
          rcases rightAnswer with rightAnswer | ⟨site, op, final, stopped⟩
          · match y with
            | .error (span, op) =>
              obtain ⟨final, preserved, failed⟩ := rightAnswer
              exact .inl ⟨final, state_preserved leftState preserved, failed.prepend leftPath⟩
            | .ok r =>
              obtain ⟨m, reached, rightRep, rightValue, rightPath, rightState, position, rightFrame⟩ := rightAnswer
              have rightDebit := rightPath.remaining
              have before := append_prefix leftGrowth rightGrowth leftPath rightPath
              have sameState := state_preserved leftState rightState
              by_cases zero : reached.budget.remaining.val = 0
              · exact .inr (exhausted_at before sameState zero (emitted_at emit parentTables position)
                  (.inr (.inr ⟨_, _, _, _, rfl⟩)))
              apply Or.inl
              have pcAt := position.pc
              have regAt : dest.val < reached.machine.registers.val.length := by
                rw [rightFrame.capacity, leftFrame.capacity]
                exact ((reserve_result alloc).1 ▸ target).trans_le capacity
              have mark : s.next.val ≤ next.val := by rw [(reserve_result alloc).2.1]; exact Nat.le_max_left _ _
              have rhsMark : s.next.val ≤ u.next.val := mark.trans (register_allocation loweredLeft).2.1
              have uses : AccessesFrom s.next destination (.Binary (symbol op) dest lhs rhs) :=
                ⟨(reserve_result alloc).1.symm ▸ destination_access s destination,
                  (operand_from loweredLeft).relax mark, (operand_from loweredRight).relax rhsMark⟩
              have preserved := OperandContains.framed (out := lhs) leftValue rightFrame (register_allocation loweredLeft).1
              have executed :=
                binary_operands_step (op := op) (schedule := fun _ => Polls.fixed) reached loweredLeft loweredRight
                  n m (emitted_at emit parentTables position) uses position.base preserved rightValue regAt
                  (by rw [state_context sameState]; exact active) (by omega) (by omega) calls text storage
                  sameState.1 leftRep rightRep (ready_after ready before) (fun pc advance =>
                    (content _ _ _ _ boot budget (seen.then before)
                      (by rw [state_context sameState]; exact active) (by omega) pc advance).2.2
                      _ _ _ _ _ (emitted_at emit parentTables position))
              change Fragment e s t destination (.Temp dest) program first
                (if Fits 76 (combined op q r) then .ok (combined op q r) else .error (e.span, op))
              by_cases fits : Fits 76 (combined op q r)
              · rw [ite_eq_left fits]
                obtain ⟨num, last, holds, canonical, step, same, pcNext, kept, value⟩ := executed.1 fits
                have path := append_prefix (finish := t.program.code.val.length) (leftGrowth.trans rightGrowth) (by omega) before
                  (by rw [show t.program.code.val.length - v.program.code.val.length = 1 by omega]; exact step)
                refine ⟨num, last, ?_, ?_, path, state_preserved sameState same,
                  ⟨by rw [pcNext, pcAt, lengths.1], ?_, kept.base.trans position.base⟩,
                  ((leftFrame.relax mark).then (rightFrame.relax rhsMark)).then kept⟩
                · rw [result_operand alloc]
                  exact ⟨holds, .inl canonical⟩
                · rw [result_operand alloc]
                  exact value
                · have := position.aligned; omega
              · rw [ite_eq_right fits]
                obtain ⟨_, _, debited, ran⟩ := executed.2 fits
                exact ⟨reached.state, sameState, .overflow before debited ran⟩
          · exact .inr ⟨site, op, final, stopped.after leftPath leftState⟩
      · exact .inr stopped
    | number kind' | negate kind' => cases kind.symm.trans kind'

theorem Exhausted.before_guard_count {program : LinearProgram} {first : Cursor} {state site op}
    {e k tag x} (tree : Calculation e k tag x) (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok program)
    (initialPc : first.machine.pc.val = 0) (exhausted : Exhausted program first state site op) :
    first.budget.remaining.val < k := by
  obtain ⟨last, instr, _, trace, _, _, located, guarded, _, _⟩ := exhausted
  obtain ⟨_, lowered, _, plan, code, _, _, _, _⟩ := lowered_root_plan tree compiled
  obtain ⟨pairs, order, instructions, _⟩ := instruction_order plan
  have count := guarded_count tree order
  have length : lowered.program.code.val.length = pairs.length := by
    simp [instructions, start, initial]
  have atInstr := located.1
  change Slice.index_usize program.code.slice (UScalar.cast .Usize last.machine.pc) = .ok instr at atInstr
  rw [Slice.index_usize, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq] at atInstr
  have items : (program.code.slice : List Instr) = program.code.val := rfl
  rw [items] at atInstr
  have found : program.code.val[last.machine.pc.val]? = some instr := by
    split at atInstr
    · simp [Result.fail] at atInstr
    · next y eq => exact eq.trans (congrArg some (Result.ok_injective atInstr))
  have within := (List.getElem?_eq_some_iff.mp found).choose
  have before : last.machine.pc.val < lowered.program.code.val.length := by
    by_contra h
    have position : last.machine.pc.val = lowered.program.code.val.length := by
      rw [code, List.length_append] at within
      simp at within
      omega
    rw [code, position, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    have eq : instr = .Finish 0#u32 := (Option.some.inj found).symm
    subst instr
    rcases guarded with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  have position := trace.position
  omega

def Checks.evaluated : Prop :=
  ∀ (_std : ExactNegation.Conversions) (_calls : ExactOperators.Calls)
    (_text : PowerDiagnostics.Text) {e : Expr} {k : Nat} {op : Str} {x : Expected}
    (_tree : Calculation e k op x) (_positions : k < U32.max) {program : LinearProgram}
    (_compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok program)
    (s : Evaluation) (steps : Usize) (_active : Polls.fixed s.context = .ok false)
    (_valid : ValidSlots s.wide_slots) (_content : TreeContent program s steps)
    (_storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (_signStorage : PublicClassificationPremises.StorageContracts True True),
    Run StoreReturns (evaluate.answer s program steps)
      (fun (out, t) => ValidSlots t.wide_slots ∧ {t with wide_slots := s.wide_slots} = s ∧
        ∃ machine, Machine.new program (.new _) = .ok machine ∧
          (Completion program ⟨s, machine, ⟨steps⟩⟩ out t ∧ Stored e t (.ok (out, t)) x ∨
            ∃ site op, Exhausted program ⟨s, machine, ⟨steps⟩⟩ t site op ∧
              out = .Err (.Failure (limit site.span op))))

theorem evaluated : Checks.evaluated := by
  intro std calls text e k op x tree positions program compiled s steps active valid content storage signStorage
  obtain ⟨out, last, site, plan, code, sites, constants, regs, _⟩ := lowered_root_plan tree compiled
  obtain ⟨pairs, order, instructions, _⟩ := instruction_order plan
  have guards := guarded_count tree order
  have length : last.program.code.val.length = pairs.length := by
    simp [instructions, start, initial]
  have room : last.program.code.val.length < U32.max := by omega
  have tables : Tables last.program program :=
    ⟨code ▸ List.prefix_append _ _, sites ▸ List.prefix_append _ _,
       ⟨[], by simpa using congrArg (fun v => v.val) constants.symm⟩⟩
  obtain ⟨machine, made, base, pc, capacity⟩ := machine_initial program
  let first : Cursor := ⟨s, machine, ⟨steps⟩⟩
  have startAt : Position (start e (.Static op)) first :=
    ⟨by change machine.pc.val = 0; rw [pc]; rfl, rfl, base⟩
  have available : last.registers.val ≤ first.machine.registers.val.length := by
    change last.registers.val ≤ machine.registers.val.length
    rw [capacity, regs]
  have loop : evaluate.answer s program steps = atLoop (fun _ => Polls.fixed) program first := by
    rw [← scheduled_fixed]
    exact start_scheduled _ _ _ _ _ _ made rfl
  rw [loop]
  have complete (ready : CanReturn (atLoop (fun _ => Polls.fixed) program first)) :
      ∃ out final, atLoop (fun _ => Polls.fixed) program first = .ok (out, final) ∧
        ExactOperators.Checks.preservesState s final ∧
          (Completion program first out final ∧ Stored e final (.ok (out, final)) x ∨
            ∃ site op, Exhausted program first final site op ∧ out = .Err (.Failure (limit site.span op))) := by
    have run := fragment tree std calls text storage signStorage plan startAt tables available room.le
      active valid ready made rfl (.empty first) content
    rcases run with run | ⟨guardSite, op, final, stopped⟩
    · match x with
      | .error (span, op) =>
        obtain ⟨final, preserved, failed⟩ := run
        exact ⟨_, final, failed.returned, preserved, .inl ⟨failed, rfl⟩⟩
      | .ok q =>
        obtain ⟨n, reached, rep, result, visited, sameState, position, _⟩ := run
        have atFinish : Instructions.At program reached.machine (.Finish 0#u32) site := by
          constructor <;> apply vec_index
          · rw [code, position.pc, List.getElem?_append_right (Nat.le_refl _)]
            simp
          · rw [sites, position.pc, position.aligned, List.getElem?_append_right (Nat.le_refl _)]
            simp
        obtain ⟨next, advance, _⟩ := increment reached.machine.pc (by rw [position.pc]; exact room)
        have returned := take_register { reached.machine with pc := next } 0#u32 (.Number n) position.base result
        have done := Completion.finish visited atFinish advance returned
        exact ⟨_, reached.state, done.returned, sameState, .inl ⟨done, n, rep, rfl⟩⟩
    · have evidence := stopped
      obtain ⟨_, _, _, _, _, preserved, _, _, _, _⟩ := evidence
      exact ⟨_, final, stopped.returned text active, preserved, .inr ⟨guardSite, op, stopped, rfl⟩⟩
  constructor
  · rintro ⟨out, state⟩ ran
    obtain ⟨reply, final, known, preserved, observes⟩ := complete (.inr ⟨_, ran⟩)
    cases Result.ok_injective (known.symm.trans ran)
    exact ⟨preserved.1, preserved.2, machine, made, observes⟩
  · intro returns
    obtain ⟨out, final, known, _, _⟩ := complete (.inl returns)
    exact ⟨(out, final), known⟩


end
end Feelite.NestedArithmetic
