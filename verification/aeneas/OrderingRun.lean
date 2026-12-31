import OrderingReads
import OrderingRegisters
import OrderingPrefix
import OrderingSteps

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Span Outcome)
open feelite.diagnostic (Diagnostic)
open OperandCall.syntax.ast (Op)
open OperandCall.value (Value)
open BinaryExtract.eval (operate_binary OrderedComparison)
open LinearOrderingExtract.eval.linear (LinearProgram Site Instr Operand)
open LinearOrderingExtract.eval.source_eval (Machine evaluate run_next)
open LinearOrderingExtract.eval.state (StepBudget)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.eval.state (Evaluation)
open NumericDispatch (token label)
open RestatementView (Run)

noncomputable section

set_option linter.unusedSimpArgs false

private theorem loaded {m : Machine} {p : LinearProgram} {instruction : Instr} {site : Site}
    (code : readIndex p.code m.pc = .ok instruction) (sites : readIndex p.sites m.pc = .ok site) :
    Loaded p m instruction site := ⟨code, sites⟩

def debitResult {A : Type} (steps : Usize) (refused : A) (admitted : Usize → A) : A :=
  match steps.checked_sub 1#usize with
  | none => refused
  | some left => admitted left

def inputResult {A : Type} (operand : OperandShape) (steps : Usize) (refused : A)
    (admitted : Usize → A) : A :=
  match operand with
  | .input _ _ => debitResult steps refused admitted
  | .number _ | .null | .boolean _ => admitted steps

def applyResult {A : Type} (span lhs rhs : Span) (op : Str) (left right : OperandShape)
    (steps : Usize) (refused : Diagnostic → A) (answer : A) : A :=
  inputResult left steps (refused (limitDiagnostic lhs (toStr "evaluate"))) fun next =>
    inputResult right next (refused (limitDiagnostic rhs (toStr "evaluate"))) fun last =>
      debitResult last (refused (limitDiagnostic span op)) (fun _ => answer)

theorem debitResult_map {A B : Type} (f : A → B) (steps : Usize) (refused : A)
    (admitted : Usize → A) :
    f (debitResult steps refused admitted) =
      debitResult steps (f refused) (fun next => f (admitted next)) := by
  unfold debitResult
  split <;> rfl

theorem inputResult_map {A B : Type} (f : A → B) (operand : OperandShape) (steps : Usize)
    (refused : A) (admitted : Usize → A) :
    f (inputResult operand steps refused admitted) =
      inputResult operand steps (f refused) (fun next => f (admitted next)) := by
  cases operand <;> simp only [inputResult, debitResult_map f]

theorem applyResult_map {A B : Type} (f : A → B) (span lhs rhs : Span) (op : Str)
    (left right : OperandShape) (steps : Usize) (refused : Diagnostic → A) (answer : A) :
    f (applyResult span lhs rhs op left right steps refused answer) =
      applyResult span lhs rhs op left right steps (fun d => f (refused d)) (f answer) := by
  simp only [applyResult, inputResult_map f, debitResult_map f]

def inputVerdict (operand : OperandShape) (span : Span) (steps : Usize)
    (admitted : Usize → Verdict) : Verdict :=
  inputResult operand steps (.exhausted (limitDiagnostic span (toStr "evaluate"))) admitted

def stepVerdict (span : Span) (steps : Usize) (admitted : Usize → Verdict) : Verdict :=
  debitResult steps (.exhausted (limitDiagnostic span (toStr "evaluate"))) admitted

private theorem advance_input {p : LinearProgram} {s : Evaluation} {poll : U32 → Poll}
    {budget : Usize} {reg slot key pc npc : U32} {span : Span}
    {xs ys : List Value} {pre : xs.length ≤ Usize.max} {post : ys.length ≤ Usize.max}
    {old v : Value} {arc : Key} {spellingText : Str} {returns : Prop}
    {result : Usize → Outcome Value × Evaluation}
    (input : Loaded p (registersAt pc xs pre) (.Input reg slot key) ⟨span, .Static (toStr "evaluate")⟩)
    (go : poll pc s.context = .ok false) (text : PowerDiagnostics.Text)
    (advance : (pc + 1#u32 : Result U32) = .ok npc)
    (keyAt : readIndex p.names key = .ok arc) (named : readName arc = .ok spellingText)
    (found : Reads s.input (UScalar.cast .Usize slot) (some v))
    (copy : Run (ValueCopyReturns v) (cloneValue v) (· = v))
    (oldAt : xs[reg.val]? = some old) (stored : xs.set reg.val v = ys)
    (rest : ∀ next, Run returns (run_next.answer.observed poll s p (registersAt npc ys post) ⟨next⟩)
      (· = result next)) :
    Run (ValueCopyReturns v ∧ returns)
      (run_next.answer.observed poll s p (registersAt pc xs pre) ⟨budget⟩)
      (· = debitResult budget (.Err (.Failure (limitDiagnostic span (toStr "evaluate"))), s) result) := by
  cases paid : budget.checked_sub 1#usize with
  | none =>
    simpa only [debitResult, paid, Verdict.inside] using
      (run_of_eq (returns := ValueCopyReturns v ∧ returns)
        (input_refused input (guard_limit text _ p (toStr "evaluate") rfl go paid)))
  | some next =>
    simpa only [debitResult, paid, Verdict.inside] using
      input_continues input (guard_active _ p go paid) advance
        keyAt named found copy (put_register v oldAt stored) (rest next)

private theorem binary_admitted {p : LinearProgram} {s t : Evaluation} {poll : U32 → Poll}
    {budget next : Usize} {pc npc endPc : U32} {site : Site} {op : Op} {lhs rhs : Operand}
    {ready first second : List Value}
    {pre : ready.length ≤ Usize.max} {mid : first.length ≤ Usize.max}
    {post : (Value.Null :: second).length ≤ Usize.max}
    {a z : Value} {out : Outcome Value}
    (bin : Loaded p (registersAt pc ready pre) (.Binary op 0#u32 lhs rhs) site)
    (go : poll pc s.context = .ok false) (paid : budget.checked_sub 1#usize = some next)
    (advance : (pc + 1#u32 : Result U32) = .ok npc)
    {leftReturns rightReturns : Prop}
    (left : Run leftReturns (Machine.read (registersAt npc ready pre) p lhs)
      (· = (a, registersAt npc first mid)))
    (right : Run rightReturns (Machine.read (registersAt npc first mid) p rhs)
      (· = (z, registersAt npc (.Null :: second) post)))
    (done : operate_binary s site.span op a z = .ok (out, t))
    (finish : readIndex p.code npc = .ok (.Finish 0#u32) ∧ readIndex p.sites npc = .ok site)
    (lastPc : (npc + 1#u32 : Result U32) = .ok endPc) :
    Run (leftReturns ∧ rightReturns)
      (run_next.answer.observed poll s p (registersAt pc ready pre) ⟨budget⟩) (· = (out, t)) := by
  have guard : checked (poll (registersAt pc ready pre).pc) ⟨budget⟩ s.context site p =
      .ok (.Ok (), ⟨next⟩) := guard_active site p go paid
  have advancePc : ((registersAt pc ready pre).pc + 1#u32 : Result U32) = .ok npc := advance
  rw [run_next.answer.observed_next, step_binary bin]
  simp only [guard, advancePc, bind_tc_eq,
    Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair, Prod.casesOn]
  apply run_bind left
  simp only [Std.uncurry_apply_pair, Prod.casesOn, Std.bind_assoc]
  apply run_returns (run_bind right (nextReturns := True) ?_) (fun h => ⟨h, trivial⟩)
  simp only [Std.uncurry_apply_pair, Prod.casesOn, done, Std.bind_ok]
  apply run_of_eq
  cases out with
  | Err f =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_eq,
      Prod.casesOn]
    rfl
  | Ok v =>
    have width : (v :: second).length ≤ Usize.max := post
    have write : Machine.write (registersAt npc (.Null :: second) post) 0#u32 v =
        .ok (registersAt npc (v :: second) width) :=
      put_register v (old := .Null) (by simp) (by simp)
    have take : Machine.take_temp (registersAt endPc (v :: second) width) 0#u32 =
        .ok (v, registersAt endPc (.Null :: second) post) :=
      take_register (by simp) (by simp)
    have complete := finish_instruction (s := t) (poll := poll) (b := ⟨next⟩)
      (m := registersAt npc (v :: second) width) (site := site) finish lastPc take
    simp only [write, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    exact complete

private theorem binary_to_finish {p : LinearProgram} {s t : Evaluation} {poll : U32 → Poll}
    {budget : Usize} {pc npc endPc : U32} {span : Span} {opName : Str} {op : Op} {lhs rhs : Operand}
    {ready first second : List Value}
    {pre : ready.length ≤ Usize.max} {mid : first.length ≤ Usize.max}
    {post : (Value.Null :: second).length ≤ Usize.max}
    {a z : Value} {out : Outcome Value}
    (bin : Loaded p (registersAt pc ready pre) (.Binary op 0#u32 lhs rhs) ⟨span, .Static opName⟩)
    (go : poll pc s.context = .ok false) (text : PowerDiagnostics.Text)
    (advance : (pc + 1#u32 : Result U32) = .ok npc)
    {leftReturns rightReturns : Prop}
    (left : Run leftReturns (Machine.read (registersAt npc ready pre) p lhs)
      (· = (a, registersAt npc first mid)))
    (right : Run rightReturns (Machine.read (registersAt npc first mid) p rhs)
      (· = (z, registersAt npc (.Null :: second) post)))
    (done : operate_binary s span op a z = .ok (out, t))
    (finish : readIndex p.code npc = .ok (.Finish 0#u32) ∧ readIndex p.sites npc = .ok ⟨span, .Static opName⟩)
    (lastPc : (npc + 1#u32 : Result U32) = .ok endPc) :
    Run (leftReturns ∧ rightReturns)
      (run_next.answer.observed poll s p (registersAt pc ready pre) ⟨budget⟩) (· = debitResult budget (.Err (.Failure (limitDiagnostic span opName)), s) (fun _ => (out, t))) := by
  cases paid : budget.checked_sub 1#usize with
  | none =>
    simpa only [debitResult, paid, Verdict.inside] using
      (run_of_eq (returns := leftReturns ∧ rightReturns)
        (binary_refused bin (guard_limit text _ p opName rfl go paid)))
  | some next =>
    simpa only [debitResult, paid, Verdict.inside] using binary_admitted bin go paid advance left right done finish lastPc

theorem ordered_apply_run (s t : Evaluation) (poll : U32 → Poll) (steps : Usize) (text : PowerDiagnostics.Text)
    (root lhs rhs : Span) (op : Op) (spelling : Str) {left right : OperandShape}
    {a b : Value} {out : Outcome Value}
    (first : Reading s.context s.input (poll 0#u32) left a)
    (second : Reading s.context s.input (poll (left.nextPc 0#u32)) right b)
    (active : poll (right.nextPc (left.nextPc 0#u32)) s.context = .ok false)
    (leftCopy : Run (ValueCopyReturns a) (cloneValue a) (· = a))
    (rightCopy : Run (ValueCopyReturns b) (cloneValue b) (· = b))
    (result : operate_binary s root op a b = .ok (out, t)) :
    Run (ValueCopyReturns a ∧ ValueCopyReturns b)
      (evaluate.answer.observed poll s (orderedProgram root lhs rhs op spelling left right) steps)
      (· = applyResult root lhs rhs spelling left right steps (fun d => (.Err (.Failure d), s)) (out, t)) := by
  let p := orderedProgram root lhs rhs op spelling left right
  change Run _ (evaluate.answer.observed poll s p steps) _
  cases first <;> cases second
  case input.input =>
    rw [start_run_result (new_registers (values := [.Null, .Null, .Null]) (bound := by simp; scalar_tac) p rfl) (initial_budget steps)]
    simp only [applyResult, inputResult]
    refine run_returns (required := ValueCopyReturns a ∧ (ValueCopyReturns b ∧ (True ∧ True)))
      ?_ (fun h => ⟨h.1, h.2, trivial, trivial⟩)
    refine advance_input (p := p) (s := s) (poll := poll)
      (pc := 0#u32) (npc := 1#u32) (budget := steps)
      (span := lhs) (reg := 1#u32) (key := 0#u32)
      (v := a) (old := .Null) (xs := [.Null, .Null, .Null]) (ys := [.Null, a, .Null]) (pre := by simp; scalar_tac) (post := by simp; scalar_tac)
      (by constructor <;> apply vector_index <;> rfl)
      (by assumption) text rfl (by apply vector_index; rfl) (by assumption) (by assumption)
      (by assumption) rfl rfl ?_
    intro left
    refine advance_input (p := p) (s := s) (poll := poll)
      (pc := 1#u32) (npc := 2#u32) (budget := left)
      (span := rhs) (reg := 2#u32) (key := 1#u32)
      (v := b) (old := .Null) (xs := [.Null, a, .Null]) (ys := [.Null, a, b]) (pre := by simp; scalar_tac) (post := by simp; scalar_tac)
      (by constructor <;> apply vector_index <;> rfl)
      (by assumption) text rfl (by apply vector_index; rfl) (by assumption) (by assumption)
      (by assumption) rfl rfl ?_
    intro right
    refine binary_to_finish (pc := 2#u32) (npc := 3#u32) (endPc := 4#u32)
      (budget := right) (span := root) (opName := spelling)
      (lhs := .Temp 1#u32)
      (rhs := .Temp 2#u32)
      (first := [.Null, .Null, b]) (second := [.Null, .Null])
      (post := by simp; scalar_tac) (mid := by simp; scalar_tac)
      (bin := by constructor <;> apply vector_index <;> rfl)
      active text rfl ?_ ?_ result
      (by constructor <;> apply vector_index <;> rfl) rfl
    · exact run_of_eq (returns := True) (read_register _ rfl rfl)
    · exact run_of_eq (returns := True) (read_register _ rfl rfl)
  case input.number | input.null | input.boolean =>
    rw [start_run_result (new_registers (values := [.Null, .Null, .Null]) (bound := by simp; scalar_tac) p rfl) (initial_budget steps)]
    simp only [applyResult, inputResult]
    refine run_returns (required := ValueCopyReturns a ∧ (True ∧ _)) ?_
      (fun h => ⟨h.1, trivial, h.2⟩)
    refine advance_input (p := p) (s := s) (poll := poll)
      (pc := 0#u32) (npc := 1#u32) (budget := steps)
      (span := lhs) (reg := 1#u32) (key := 0#u32)
      (v := a) (old := .Null) (xs := [.Null, .Null, .Null]) (ys := [.Null, a, .Null]) (pre := by simp; scalar_tac) (post := by simp; scalar_tac)
      (by constructor <;> apply vector_index <;> rfl)
      (by assumption) text rfl (by apply vector_index; rfl) (by assumption) (by assumption)
      (by assumption) rfl rfl ?_
    intro left
    refine binary_to_finish (pc := 1#u32) (npc := 2#u32) (endPc := 3#u32)
      (span := root) (opName := spelling)
      (lhs := .Temp 1#u32)
      (rhs := .Constant 0#u32)
      (first := [.Null, .Null, .Null]) (second := [.Null, .Null])
      (post := by simp; scalar_tac) (mid := by simp; scalar_tac)
      (bin := by constructor <;> apply vector_index <;> rfl)
      active text rfl ?_ ?_ result
      (by constructor <;> apply vector_index <;> rfl) rfl
    · exact run_of_eq (returns := True) (read_register _ rfl rfl)
    · exact read_constant_run p _ _ _ (by apply vector_index; rfl) (by assumption)
  case number.input | null.input | boolean.input =>
    rw [start_run_result (new_registers (values := [.Null, .Null]) (bound := by simp; scalar_tac) p rfl) (initial_budget steps)]
    simp only [applyResult, inputResult]
    refine run_returns (required := ValueCopyReturns b ∧ (_ ∧ True)) ?_
      (fun h => ⟨h.2, h.1, trivial⟩)
    refine advance_input (p := p) (s := s) (poll := poll)
      (pc := 0#u32) (npc := 1#u32) (budget := steps)
      (span := rhs) (reg := 1#u32) (key := 0#u32)
      (v := b) (old := .Null) (xs := [.Null, .Null]) (ys := [.Null, b]) (pre := by simp; scalar_tac) (post := by simp; scalar_tac)
      (by constructor <;> apply vector_index <;> rfl)
      (by assumption) text rfl (by apply vector_index; rfl) (by assumption) (by assumption)
      (by assumption) rfl rfl ?_
    intro right
    refine binary_to_finish (pc := 1#u32) (npc := 2#u32) (endPc := 3#u32)
      (span := root) (opName := spelling)
      (lhs := .Constant 0#u32)
      (rhs := .Temp 1#u32)
      (first := [.Null, b]) (second := [.Null])
      (post := by simp; scalar_tac) (mid := by simp; scalar_tac)
      (bin := by constructor <;> apply vector_index <;> rfl)
      active text rfl ?_ ?_ result
      (by constructor <;> apply vector_index <;> rfl) rfl
    · exact read_constant_run p _ _ _ (by apply vector_index; rfl) (by assumption)
    · exact run_of_eq (returns := True) (read_register _ rfl rfl)
  case number.number | number.null | number.boolean | null.number | null.null | null.boolean | boolean.number | boolean.null | boolean.boolean =>
    rw [start_run_result (new_registers (values := [.Null, .Null]) (bound := by simp; scalar_tac) p rfl) (initial_budget steps)]
    simp only [applyResult, inputResult]
    apply binary_to_finish (pc := 0#u32) (npc := 1#u32) (endPc := 2#u32)
      (budget := steps) (span := root) (opName := spelling)
      (lhs := .Constant 0#u32)
      (rhs := .Constant 1#u32)
      (first := [.Null, .Null]) (second := [.Null])
      (post := by simp; scalar_tac) (mid := by simp; scalar_tac)
      (bin := by constructor <;> apply vector_index <;> rfl)
      active text rfl ?_ ?_ result
      (by constructor <;> apply vector_index <;> rfl) rfl
    · exact read_constant_run p _ _ _ (by apply vector_index; rfl) (by assumption)
    · exact read_constant_run p _ _ _ (by apply vector_index; rfl) (by assumption)

set_option linter.unusedVariables false in
theorem ordered_apply (share : SharedCopy) (text : PowerDiagnostics.Text)
    (s t : Evaluation) (poll : U32 → Poll) (steps : Usize)
    (root lhs rhs : Span) (op : Op) (spelling : Str) {left right : OperandShape}
    {a b : Value} {out : Outcome Value}
    (first : Reading s.context s.input (poll 0#u32) left a)
    (second : Reading s.context s.input (poll (left.nextPc 0#u32)) right b)
    (active : poll (right.nextPc (left.nextPc 0#u32)) s.context = .ok false)
    (leftReturns : ValueCopyReturns a) (leftContent : ValueCopyContent a)
    (rightReturns : ValueCopyReturns b) (rightContent : ValueCopyContent b)
    (result : operate_binary s root op a b = .ok (out, t)) :
    evaluate.answer.observed poll s (orderedProgram root lhs rhs op spelling left right) steps =
      .ok (applyResult root lhs rhs spelling left right steps (fun d => (.Err (.Failure d), s)) (out, t)) := by
  have h := ordered_apply_run s t poll steps text root lhs rhs op spelling first second active
    (value_copy share a leftContent) (value_copy share b rightContent) result
  obtain ⟨r, done⟩ := h.2 ⟨leftReturns, rightReturns⟩
  rw [h.1 r done] at done
  exact done

open PowerBudgetExtract.evaluation_context (EvaluationContext)

def ShapeCopyReturns (ctx : EvaluationContext) (slots : Option Slots) (poll : Poll)
    (operand : OperandShape) : Prop :=
  ∀ value, Reading ctx slots poll operand value → ValueCopyReturns value

def ShapeCopyContent (ctx : EvaluationContext) (slots : Option Slots) (poll : Poll)
    (operand : OperandShape) : Prop :=
  ∀ value, Reading ctx slots poll operand value → ValueCopyContent value

def PathReturns (ctx : EvaluationContext) (slots : Option Slots) (poll : U32 → Poll)
    (l r : OperandShape) : Prop :=
  ShapeCopyReturns ctx slots (poll 0#u32) l ∧
    ((∃ a, Reading ctx slots (poll 0#u32) l a) →
      ShapeCopyReturns ctx slots (poll (l.nextPc 0#u32)) r)

def PathContent (ctx : EvaluationContext) (slots : Option Slots) (poll : U32 → Poll)
    (l r : OperandShape) : Prop :=
  ShapeCopyContent ctx slots (poll 0#u32) l ∧
    ((∃ a, Reading ctx slots (poll 0#u32) l a) →
      ShapeCopyContent ctx slots (poll (l.nextPc 0#u32)) r)

def PathReads (ctx : EvaluationContext) (slots : Option Slots) (poll : U32 → Poll)
    (l r : OperandShape) : Prop :=
  ∀ a b, Reading ctx slots (poll 0#u32) l a →
    Reading ctx slots (poll (l.nextPc 0#u32)) r b →
    poll (r.nextPc (l.nextPc 0#u32)) ctx = .ok false → ComparisonReads a b

inductive Expected (ctx : EvaluationContext) (slots : Option Slots) (poll : U32 → Poll) (span lhs rhs : Span)
    (o : OrderedComparison) : OperandShape → OperandShape → (Usize → Verdict) → Prop where
  | stopped {l r : OperandShape} (stop : poll 0#u32 ctx = .ok true) :
      Expected ctx slots poll span lhs rhs o l r (fun _ => .stopped)
  | left {j : Usize} {key : Key} {nameText : Str} {r : OperandShape}
      (start : poll 0#u32 ctx = .ok false) (named : readName key = .ok nameText)
      (empty : Reads slots (UScalar.cast .Usize (UScalar.cast .U32 j)) none) :
      Expected ctx slots poll span lhs rhs o (.input j key) r (fun steps => stepVerdict lhs steps (fun _ => .problem (missing lhs nameText)))
  | rightStop {j k : Usize} {x y : Key} {v : Value}
      (first : Reading ctx slots (poll 0#u32) (.input j x) v)
      (stop : poll 1#u32 ctx = .ok true) :
      Expected ctx slots poll span lhs rhs o (.input j x) (.input k y) (fun steps => stepVerdict lhs steps (fun _ => .stopped))
  | right {l : OperandShape} {j : Usize} {key : Key} {v : Value} {nameText : Str}
      (first : Reading ctx slots (poll 0#u32) l v)
      (go : poll (l.nextPc 0#u32) ctx = .ok false) (named : readName key = .ok nameText)
      (empty : Reads slots (UScalar.cast .Usize (UScalar.cast .U32 j)) none) :
      Expected ctx slots poll span lhs rhs o l (.input j key) (fun steps => inputVerdict l lhs steps fun next =>
        stepVerdict rhs next (fun _ => .problem (missing rhs nameText)))
  | binaryStop {l r : OperandShape} {a b : Value}
      (first : Reading ctx slots (poll 0#u32) l a)
      (second : Reading ctx slots (poll (l.nextPc 0#u32)) r b)
      (stop : poll (r.nextPc (l.nextPc 0#u32)) ctx = .ok true) :
      Expected ctx slots poll span lhs rhs o l r (fun steps => inputVerdict l lhs steps fun next =>
        inputVerdict r rhs next (fun _ => .stopped))
  | apply {l r : OperandShape} {a b : Value} {v : Verdict}
      (first : Reading ctx slots (poll 0#u32) l a)
      (second : Reading ctx slots (poll (l.nextPc 0#u32)) r b)
      (go : poll (r.nextPc (l.nextPc 0#u32)) ctx = .ok false)
      (result : Pair span o a b v) :
      Expected ctx slots poll span lhs rhs o l r (fun steps =>
        applyResult span lhs rhs (label o) l r steps Verdict.exhausted v)

open Classical in
set_option maxHeartbeats 1500000 in
theorem run (share : SharedCopy) (text : PowerDiagnostics.Text) (calls : LibraryCalls)
    (s : Evaluation) (poll : U32 → Poll) (steps : Usize) (span lhs rhs : Span) (o : OrderedComparison)
    {l r : OperandShape} {v : Usize → Verdict} (witness : Expected s.context s.input poll span lhs rhs o l r v) :
    let execution := evaluate.answer.observed poll s (orderedProgram span lhs rhs (token o) (label o) l r) steps
    if poll 0#u32 s.context = .ok true then execution = .ok ((v steps).inside, s)
    else PathContent s.context s.input poll l r → PathReads s.context s.input poll l r →
      Run (PathReturns s.context s.input poll l r) execution (· = ((v steps).inside, s)) := by
  dsimp only
  by_cases stop : poll 0#u32 s.context = .ok true
  · rw [ite_eq_left stop]
    have cancelled := ordered_initial_cancelled s poll steps span lhs rhs (token o) (label o) l r stop
    rw [cancelled]
    cases witness with
    | stopped => rfl
    | binaryStop first second _ =>
      cases first <;> cases second <;> simp_all [OperandShape.nextPc, inputVerdict, inputResult, Verdict.inside]
    | left go _ _ => simp [stop] at go
    | rightStop first _ => cases first; simp_all
    | right first go _ _ =>
      cases first <;> simp_all [OperandShape.nextPc]
    | apply first second go _ =>
      cases first <;> cases second <;> simp_all [OperandShape.nextPc]
  · rw [ite_eq_right stop]
    intro content reads
    cases witness with
    | stopped h => exact (stop h).elim
    | left go named empty =>
      cases paid : steps.checked_sub 1#usize with
      | none =>
        simpa [stepVerdict, debitResult, paid, firstLimit, Verdict.inside] using
          (run_of_eq (ordered_initial_exhausted s poll steps span lhs rhs _ _ (.input _ _) _ go paid text))
      | some next =>
        simpa [stepVerdict, debitResult, paid, Verdict.inside] using
          (run_of_eq (ordered_left_missing s poll steps next paid span lhs rhs _ _ _ _ _ _ go named empty text))
    | @rightStop j k x y v first stop =>
      have hContent := content.1 v first
      have hReturns : PathReturns s.context s.input poll (.input j x) (.input k y) → ValueCopyReturns v :=
        fun h => h.1 v first
      cases first with
      | @input _ _ nameText _ go named found =>
        cases paid : steps.checked_sub 1#usize with
        | none =>
          simpa [stepVerdict, debitResult, paid, firstLimit, Verdict.inside] using
            (run_of_eq (ordered_initial_exhausted s poll steps span lhs rhs _ _ (.input j x) (.input k y) go paid text))
        | some next =>
          simpa [stepVerdict, debitResult, paid, Verdict.inside] using
            run_returns ((ordered_right_lookup share s poll steps next paid span lhs rhs (token o) (label o) j k x y nameText
              (toStr "") v go named found hContent text).1 stop) hReturns
    | @right l j key v nameText first go named empty =>
      have hContent := content.1 v first
      have hReturns : PathReturns s.context s.input poll l (.input j key) → ValueCopyReturns v :=
        fun h => h.1 v first
      cases paid : steps.checked_sub 1#usize with
      | none =>
        cases first <;> simpa [inputVerdict, inputResult, stepVerdict, debitResult, paid, firstLimit, Verdict.inside] using
          (run_of_eq (ordered_initial_exhausted s poll steps span lhs rhs _ _ _ (.input j key)
            (by assumption) paid text))
      | some next =>
        cases first with
        | number | null | boolean =>
          simpa [inputVerdict, inputResult, stepVerdict, debitResult, paid, Verdict.inside] using
            (run_of_eq (ordered_first_right_missing s poll steps next paid span lhs rhs (token o) (label o)
              _ rfl j key nameText go named empty text))
        | @input i x leftName _ start leftNamed found =>
          cases debit : next.checked_sub 1#usize <;>
            simpa [inputVerdict, inputResult, stepVerdict, debitResult, paid, debit, Verdict.inside] using
              run_returns ((ordered_right_lookup share s poll steps next paid span lhs rhs (token o) (label o) i j x key leftName
                nameText v start leftNamed found hContent text).2 go named empty) hReturns
    | @binaryStop l r a b first second stop =>
      have leftContent := content.1 a first
      have rightContent := content.2 ⟨a, first⟩ b second
      have leftReturns : PathReturns s.context s.input poll l r → ValueCopyReturns a :=
        fun h => h.1 a first
      have rightReturns : PathReturns s.context s.input poll l r → ValueCopyReturns b :=
        fun h => h.2 ⟨a, first⟩ b second
      cases first with
      | @input j x leftName _ go named found =>
        cases paid : steps.checked_sub 1#usize with
        | none =>
          simpa [inputVerdict, inputResult, debitResult, paid, firstLimit, Verdict.inside] using
            (run_of_eq (ordered_initial_exhausted s poll steps span lhs rhs _ _ (.input j x) r go paid text))
        | some next =>
          cases second with
          | @input k y rightName _ goRight namedRight foundRight =>
            cases debit : next.checked_sub 1#usize <;>
              simpa [inputVerdict, inputResult, debitResult, paid, debit, Verdict.inside] using
                run_returns (ordered_two_then_cancelled share s poll steps next paid span lhs rhs (token o) (label o)
                  j k x y leftName rightName a b go goRight stop named namedRight found foundRight leftContent rightContent text)
                  (fun h => ⟨leftReturns h, rightReturns h⟩)
          | number | null | boolean =>
            simpa [inputVerdict, inputResult, debitResult, paid, Verdict.inside] using
              run_returns (ordered_left_then_cancelled share s poll steps next paid span lhs rhs (token o) (label o)
                j x leftName a _ rfl go stop named found leftContent) leftReturns
      | number | null | boolean =>
        cases second with
        | input go named found =>
          cases paid : steps.checked_sub 1#usize with
          | none =>
            simpa [inputVerdict, inputResult, debitResult, paid, firstLimit, Verdict.inside] using
              (run_of_eq (ordered_initial_exhausted s poll steps span lhs rhs _ _ _ _ go paid text))
          | some next =>
            simpa [inputVerdict, inputResult, debitResult, paid, Verdict.inside] using
              run_returns (ordered_right_then_cancelled share s poll steps next paid span lhs rhs (token o) (label o)
                _ _ _ b _ rfl go stop named found rightContent) rightReturns
        | number | null | boolean => exact (‹poll 0#u32 s.context ≠ .ok true› stop).elim
    | apply first second go result =>
      simp only [applyResult_map (fun v : Verdict => (v.inside, s))]
      exact run_returns (ordered_apply_run s s poll steps text span lhs rhs _ _ first second go
        (value_copy share _ (content.1 _ first)) (value_copy share _ (content.2 ⟨_, first⟩ _ second))
        (dispatch calls text s result (reads _ _ first second go)))
        (fun h => ⟨h.1 _ first, h.2 ⟨_, first⟩ _ second⟩)

open Classical in
theorem run_compiled (share : SharedCopy) (text : PowerDiagnostics.Text) (calls : LibraryCalls)
    (s : Evaluation) (poll : U32 → Poll) (steps : Usize) (span lhs rhs : Span) (o : OrderedComparison)
    {l r l' r' : OperandShape} {v : Usize → Verdict}
    (witness : Expected s.context s.input poll span lhs rhs o l r v)
    (first : l.lowered = .ok l') (second : r.lowered = .ok r') :
    let execution := evaluate.answer.observed poll s (orderedProgram span lhs rhs (token o) (label o) l' r') steps
    if poll 0#u32 s.context = .ok true then execution = .ok ((v steps).inside, s)
    else PathContent s.context s.input poll l r → PathReads s.context s.input poll l r →
      Run (PathReturns s.context s.input poll l r) execution (· = ((v steps).inside, s)) := by
  dsimp only
  have verified := run share text calls s poll steps span lhs rhs o witness
  dsimp only at verified
  by_cases stop : poll 0#u32 s.context = .ok true
  · simp only [stop, ↓reduceIte] at verified ⊢
    have original := ordered_initial_cancelled s poll steps span lhs rhs (token o) (label o) l r stop
    have actual := ordered_initial_cancelled s poll steps span lhs rhs (token o) (label o) l' r' stop
    exact actual.trans (original.symm.trans verified)
  · rw [ite_eq_right stop] at verified ⊢
    intro content reads
    cases witness with
    | stopped h => exact (stop h).elim
    | left go named empty =>
      have same : _ = l' := Result.ok_injective first
      subst l'
      cases paid : steps.checked_sub 1#usize with
      | none =>
        simpa [stepVerdict, debitResult, paid, firstLimit, Verdict.inside] using
          (run_of_eq (ordered_initial_exhausted s poll steps span lhs rhs _ _ (.input _ _) r' go paid text))
      | some next =>
        simpa [stepVerdict, debitResult, paid, Verdict.inside] using
          (run_of_eq (ordered_left_missing s poll steps next paid span lhs rhs _ _ _ _ _ r' go named empty text))
    | rightStop =>
      have left : _ = l' := Result.ok_injective first
      have right : _ = r' := Result.ok_injective second
      subst l' r'
      exact verified content reads
    | right reading _ _ _ =>
      have same := reading.lowered_eq first (content.1 _ reading)
      have right : _ = r' := Result.ok_injective second
      subst l' r'
      exact verified content reads
    | binaryStop a b _ | apply a b _ _ =>
      have left := a.lowered_eq first (content.1 _ a)
      have right := b.lowered_eq second (content.2 ⟨_, a⟩ _ b)
      subst l' r'
      exact verified content reads

end
end Feelite.OrderingEvaluation
