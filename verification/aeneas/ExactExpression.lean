import ExactDelivery
import ExactEntry

namespace Feelite.ExactStack

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (IsNarrow WideCopyValue)
open OperandCall.«syntax».ast (Op)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.state (StepBudget)
open LinearExactExtract.eval.source_eval (evaluate)
open BinaryExtract.eval (operate_binary)
open ExactOperators (Calls Projection)
open ExactOperators.Checks (symbol operatorName)

noncomputable section

def Checks.right_exact : Prop :=
  Calls → PowerDiagnostics.Text →
  NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  ∀ (s : Evaluation) (span : Span) (o : Operation) (a b : Number),
    (RestatementView.WideReads ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b) →
    let q := combined o (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := operate_binary s span (symbol o) (.Number a) (.Number b)
    (Fits 76 q → RestatementView.ValidSlots s.wide_slots → DecimalArithmetic.ArithmeticContent o a b →
      RestatementView.Run (DecimalArithmetic.ArithmeticReturns s.wide_slots o a b) run
        (fun (out, next) => RestatementView.ValidSlots next.wide_slots ∧
          {next with wide_slots := s.wide_slots} = s ∧
          ∃ n, out = .Ok (.Number n) ∧ Holds (RestatementView.stored n) q ∧
            Canonical (RestatementView.stored n).1 ∧
            ((RestatementView.stored n).2 = .Ok () ↔ Fits 38 q))) ∧
    (¬ Fits 76 q → run = .ok (.Err (PowerDiagnostics.overflow span (operatorName o)), s))

theorem right_exact : Checks.right_exact := by
  intro calls text storage s span o a b reads
  have library := DecimalClassificationProved.exactStoreContracts storage
  have spec := ExactOperators.stored calls text library s span o a b reads.symm
  refine ⟨fun fits valid content => ?_, spec.2⟩
  have checked := spec.1 fits valid content
  refine ⟨?_, checked.2⟩
  rintro ⟨out, next⟩ ran
  obtain ⟨n, value, ⟨validNext, preserved⟩, held, canonical, publicValue⟩ := checked.1 _ ran
  exact ⟨validNext, preserved, n, value, held, canonical, publicValue⟩

open PowerBudgetExtract (Poll Polls)
variable {check : Poll}

theorem binary_step (text : PowerDiagnostics.Text) (budget : StepBudget)
    (s : Evaluation) (o : Operation) (a b : Number) (reply : Reply)
    (poll : check s.context = .ok reply)
    {e l r : Expr} (_root : e.kind = .Binary (symbol o) l r) :
    Classified budget e.span (operatorName o) reply
      (enterAt check budget s.context (binarySite e.span (operatorName o))
        (binaryProgram e.span (symbol o) (operatorName o) a b)) :=
  classify text check budget s.context _ _ (operatorName o) reply rfl poll

open StackDelivery (reports)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open PowerBudgetExtract.evaluation_context (EvaluationContext)

theorem visit {budget : StepBudget} {span : Span} {op : Str} {reply : Reply}
    {result : Checked} {next : StepBudget → Prop} {failed : Failure → StepBudget → Prop}
    (checked : Classified budget span op reply result)
    (continueWith : ∀ b : StepBudget, result = .ok (.Ok (), b) → next b)
    (refuse : ∀ f b, result = .ok (.Err f, b) → failed f b) :
    Node budget span op reply result next failed := by
  cases reply with
  | true =>
    simp only [Node, ite_true] at checked ⊢
    exact ⟨checked.1, refuse _ _ checked.1⟩
  | false =>
    cases sub : Usize.checked_sub budget.remaining 1#usize with
    | some left =>
      simp only [Node, Bool.false_eq_true, ↓reduceIte, sub] at checked ⊢
      exact ⟨checked.1, checked.2.1, continueWith _ checked.1⟩
    | none =>
      simp only [Node, Bool.false_eq_true, ↓reduceIte, sub] at checked ⊢
      exact ⟨checked.1, refuse _ _ checked.1⟩

def Refused (s : Evaluation) (a b : Number) (failure : Failure)
    (result : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure)
    (raw : Evaluated) (output : StackDelivery.Returned) : Prop :=
  (∀ n ∈ [a, b], IsNarrow n ∨ WideCopyValue) →
    RestatementView.Run (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b)
      raw (· = (.Err failure, s)) ∧
    RestatementView.Run (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b)
      output (· = result)

def Run (s : Evaluation) (e : Expr) (o : Operation) (a b : Number)
    (steps : Usize) (reply : Reply) (raw : Evaluated) (output : StackDelivery.Returned) : Prop :=
  if reply then Refused s a b (.Runtime .Cancelled) (.Err .Cancelled) raw output
  else
    match Usize.checked_sub steps 1#usize with
    | some _ => Delivered raw output s e o a b
    | none =>
      let d := limit e.span (operatorName o)
      Refused s a b (.Failure d) (.Err (.Diagnostic d)) raw output

theorem narrow_cancelled (s : Evaluation) (steps : Usize) (e : Expr) (o : Operation) (a b : Number)
    (raw : Evaluated) (output : StackDelivery.Returned)
    (left : IsNarrow a) (right : IsNarrow b)
    (run : Run s e o a b steps true raw output) :
    raw = .ok (.Err (.Runtime .Cancelled), s) ∧
      reports s.warnings output (.Runtime .Cancelled) := by
  have content : ∀ n ∈ [a, b], IsNarrow n ∨ WideCopyValue := by
    intro n member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .inl left
    · exact .inl right
  have returns : RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b := by
    cases a <;> cases b <;> simp_all [IsNarrow, RestatementView.NumberCloneReturns]
  have refused : Refused s a b (.Runtime .Cancelled) (.Err .Cancelled) raw output := run
  obtain ⟨rawRun, publishedRun⟩ := refused content
  obtain ⟨r, ran⟩ := rawRun.2 returns
  obtain ⟨out, published⟩ := publishedRun.2 returns
  exact ⟨ran.trans (congrArg Result.ok (rawRun.1 r ran)),
    published.trans (congrArg Result.ok (publishedRun.1 out published))⟩

def observations (reply : Reply) : Poll := fun _ => .ok reply

def Checks.observed : Prop :=
  Calls → PowerDiagnostics.Text → Projection →
  ∀ (s : Evaluation) (steps : Usize) (reply : Reply) (e l r : Expr)
    (o : Operation) (a b : Number),
    e.kind = .Binary (symbol o) l r → l.kind = .Number a → r.kind = .Number b →
    let poll := observations reply
    (reply = false → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts) →
    Run s e o a b steps reply
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate.answer.observed poll s program steps)
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate_host_aware_from_state.observed poll s program steps)

def Checks.expression : Prop :=
  Calls → PowerDiagnostics.Text → Projection →
  ∀ (s : Evaluation) (steps : Usize) (reply : Reply) (e l r : Expr)
    (o : Operation) (a b : Number),
    EvaluationContext.is_cancelled s.context = .ok reply →
    e.kind = .Binary (symbol o) l r → l.kind = .Number a → r.kind = .Number b →
    (reply = false → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts) →
    Run s e o a b steps reply
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate.answer s program steps)
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate_host_aware_from_state s program steps)

private theorem refused_at_entry (poll : Poll) (s : Evaluation) (steps : Usize)
    (e l r : Expr) (o : Operation) (a b : Number)
    (root : e.kind = .Binary (symbol o) l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    {failure : Failure} {out : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure}
    (stopped : enterAt poll (initialBudget steps) s.context (binarySite e.span (operatorName o))
      (binaryProgram e.span (symbol o) (operatorName o) a b) = .ok (.Err failure, initialBudget steps))
    (report_exact : ∀ delivery, reports s.warnings delivery failure → delivery = .ok out) :
    Refused s a b failure out
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate.answer.observed poll s program steps)
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate_host_aware_from_state.observed poll s program steps) := by
  intro content
  have spelling : (symbol o).text = .ok (operatorName o) := by cases o <;> rfl
  have liftRun {T : Type} (run : LinearProgram → Result T) (result : T)
      (ready : ∀
        (_left : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a)
        (_right : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b),
        run (binaryProgram e.span (symbol o) (operatorName o) a b) = .ok result) :
      RestatementView.Run (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b)
        (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; run program) (· = result) := by
    have checked := run_with_literals e l r (symbol o) (operatorName o) a b root lhs rhs spelling content
      run (returns := True) (post := (· = result)) (fun left right =>
        ⟨fun _ ran => Result.ok_injective (ran.symm.trans (ready left right)),
          fun _ => ⟨_, ready left right⟩⟩)
    exact ⟨checked.1, fun returns => checked.2 ⟨returns.1, returns.2, trivial⟩⟩
  have raw := binary_refused poll s steps e.span (symbol o) (operatorName o) a b failure stopped
  exact ⟨liftRun (fun p => evaluate.answer.observed poll s p steps) _ raw,
    liftRun (fun p => evaluate_host_aware_from_state.observed poll s p steps) _
      (fun left right => report_exact _ (StackDelivery.failed (raw left right)))⟩

theorem interpret (calls : Calls) (text : PowerDiagnostics.Text)
    (projection : Projection) (s : Evaluation) (poll : Poll) (steps : Usize)
    (reply : Reply) (e l r : Expr) (o : Operation) (a b : Number)
    (response : poll s.context = .ok reply)
    (root : e.kind = .Binary (symbol o) l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b) :
    (reply = false → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts) →
    Run s e o a b steps reply
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate.answer.observed poll s program steps)
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate_host_aware_from_state.observed poll s program steps) := by
  intro storage
  cases reply with
  | false =>
    cases charged : Usize.checked_sub steps 1#usize with
    | none =>
      simp only [Run, Bool.false_eq_true, ↓reduceIte, charged]
      apply refused_at_entry poll s steps e l r o a b root lhs rhs
        (initial_limited text poll s.context _ _ steps (operatorName o) rfl response charged)
      intro _ delivered
      simpa only [reports, binarySite,
        OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from, Std.bind_ok] using delivered
    | some left =>
      simpa only [Run, Bool.false_eq_true, ↓reduceIte, charged] using
        delivered calls text projection s steps left o a b e l r root lhs rhs response charged (storage rfl)
  | true =>
    apply refused_at_entry poll s steps e l r o a b root lhs rhs
      (initial_cancelled poll s.context _ _ steps response)
    intro _ delivered
    exact delivered

theorem observed : Checks.observed := by
  intro calls text projection s steps reply e l r o a b root lhs rhs
  exact interpret calls text projection s (observations reply) steps reply e l r o a b
    rfl root lhs rhs

theorem expression : Checks.expression := by
  intro calls text projection s steps reply e l r o a b poll root lhs rhs storage
  have run := interpret calls text projection s Polls.fixed steps reply e l r o a b
    poll root lhs rhs storage
  rw [evaluate.answer.observed_fixed, fixed_result] at run
  exact run

end
end Feelite.ExactStack

#print axioms Feelite.ExactStack.copy
#print axioms Feelite.ExactStack.right_exact
#print axioms Feelite.ExactStack.finish
#print axioms Feelite.ExactStack.fixed_enter
#print axioms Feelite.ExactStack.fixed_result
#print axioms Feelite.ExactStack.diagnostic
#print axioms Feelite.ExactStack.classify
#print axioms Feelite.ExactStack.binary_step
#print axioms Feelite.ExactStack.explanation
#print axioms Feelite.ExactStack.delivered
#print axioms Feelite.ExactStack.visit
#print axioms Feelite.ExactStack.interpret
#print axioms Feelite.ExactStack.observed
#print axioms Feelite.ExactStack.expression
