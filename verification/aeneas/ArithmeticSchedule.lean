import ArithmeticRegisters
import ArithmeticLayout

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open LinearArithmeticExtract.eval.linear (Instr Site LinearProgram)
open LinearArithmeticExtract.eval.source_eval (Machine)
open LinearArithmeticExtract.eval.state (StepBudget MAX_STEPS)
open BoundarySpec (Outcome)
open PowerBudgetExtract.eval.state (Evaluation)

noncomputable section

theorem fetch_pair (program : LinearProgram) (machine : Machine)
    {code : List (Instr × Site)} {instruction : Instr} {site : Site}
    (instructions : code.map Prod.fst <+: program.code.val)
    (locations : code.map Prod.snd <+: program.sites.val)
    (next : code[machine.pc.val]? = some (instruction, site)) :
    Instructions.At program machine instruction site := by
  have within : machine.pc.val < code.length := (List.getElem?_eq_some_iff.mp next).choose
  obtain ⟨tail, eqCode⟩ := instructions
  obtain ⟨sites, eqSites⟩ := locations
  constructor
  · apply vec_index
    rw [← eqCode, List.getElem?_append_left (by simpa using within), List.getElem?_map, next]
    rfl
  · apply vec_index
    rw [← eqSites, List.getElem?_append_left (by simpa using within), List.getElem?_map, next]
    rfl

theorem fetched_guard {schedule program} (cursor : Cursor)
    {instruction : Instr} {site : Site}
    (fetched : Instructions.At program cursor.machine instruction site)
    (guarded : (∃ dest operand, instruction = .Copy dest operand) ∨
      (∃ dest operand, instruction = .Negate dest operand) ∨
      (∃ op dest lhs rhs, instruction = .Binary op dest lhs rhs)) :
    ∃ body, scheduleStep schedule program cursor =
      Instructions.guarded (schedule cursor.machine.pc) cursor.state program cursor.machine cursor.budget site body := by
  unfold scheduleStep
  rcases guarded with ⟨dest, operand, rfl⟩ | ⟨dest, operand, rfl⟩ | ⟨op, dest, lhs, rhs, rfl⟩
  · exact ⟨_, Instructions.step_copy _ _ _ _ _ fetched⟩
  · exact ⟨_, Instructions.step_negate _ _ _ _ _ fetched⟩
  · exact ⟨_, Instructions.step_binary _ _ _ _ _ fetched⟩

private theorem order_guard {e dest out code} (order : Order e dest out code)
    {instruction : Instr} {site : Site} (member : (instruction, site) ∈ code) :
    (∃ dest operand, instruction = .Copy dest operand) ∨
    (∃ dest operand, instruction = .Negate dest operand) ∨
    (∃ op dest lhs rhs, instruction = .Binary op dest lhs rhs) := by
  induction order with
  | number => simp at member
  | copy =>
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    exact .inl ⟨_, _, member.1⟩
  | negate _ _ ih =>
    rw [List.mem_append, List.mem_singleton, Prod.mk.injEq] at member
    exact member.elim ih (fun m => .inr (.inl ⟨_, _, m.1⟩))
  | binary _ _ _ _ ihl ihr =>
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at member
    exact member.elim (fun m => m.elim ihl ihr) (fun m => .inr (.inr ⟨_, _, _, _, m.1⟩))

theorem guarded_position {schedule : Schedule} {program : LinearProgram}
    {count : Nat} {last : Cursor} {e dest out code}
    (order : Order e dest out code) (instructions : code.map Prod.fst <+: program.code.val)
    (locations : code.map Prod.snd <+: program.sites.val)
    (position : last.machine.pc.val = count) (beforeFinish : count < code.length) :
    ∃ site body, scheduleStep schedule program last =
      Instructions.guarded (schedule last.machine.pc) last.state program last.machine last.budget site body := by
  have pcFits : last.machine.pc.val < code.length := by omega
  have next := List.getElem?_eq_getElem pcFits
  rcases entry : code[last.machine.pc.val] with ⟨instruction, site⟩
  rw [entry] at next
  have member := List.mem_of_getElem? next
  obtain ⟨body, guard⟩ := fetched_guard (schedule := schedule) last
    (fetch_pair program last.machine instructions locations next) (order_guard order member)
  exact ⟨site, body, guard⟩

theorem cancelled_at_guard {schedule program count first last e dest out code}
    (visited : Prefix schedule program count first last)
    (order : Order e dest out code) (instructions : code.map Prod.fst <+: program.code.val)
    (locations : code.map Prod.snd <+: program.sites.val)
    (position : last.machine.pc.val = count) (beforeFinish : count < code.length)
    (cancelled : schedule last.machine.pc last.state.context = .ok true) :
    atLoop schedule program first = .ok (.Err (.Runtime .Cancelled), last.state) := by
  obtain ⟨site, body, guard⟩ := guarded_position order instructions locations position beforeFinish
  exact cancelled_after visited site body guard cancelled

theorem source_guard_admitted {schedule program count first last e dest out code}
    (visited : Prefix schedule program count first last)
    (order : Order e dest out code) (instructions : code.map Prod.fst <+: program.code.val)
    (locations : code.map Prod.snd <+: program.sites.val)
    (position : last.machine.pc.val = count) (beforeFinish : count < code.length)
    (source : Source e src) (initial : StepBudget.new = .ok first.budget)
    (active : schedule last.machine.pc last.state.context = .ok false) :
    ∃ next : StepBudget, next.remaining.val + 1 = last.budget.remaining.val ∧
      ∃ body : Machine → StepBudget → Result StepResult, scheduleStep schedule program last =
        (do let pc ← last.machine.pc + 1#u32; body { last.machine with pc } next) := by
  obtain ⟨_, _, _, tree, _⟩ := sufficient source
  have covering := (guard_room source tree order).2
  have budget : first.budget.remaining = MAX_STEPS := by
    exact congrArg StepBudget.remaining (Result.ok_injective initial).symm
  have positive := visited.count_available beforeFinish (by rw [budget]; exact covering)
  obtain ⟨site, body, guard⟩ := guarded_position order instructions locations position beforeFinish
  obtain ⟨next, debit, admitted⟩ := guard_admitted _ _ _ _ _ site body active positive
  exact ⟨next, debit, body, guard.trans admitted⟩

end
end Feelite.NestedArithmetic
