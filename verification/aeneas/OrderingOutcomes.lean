import OrderingContext
import OrderingRun

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token label)
open ProgramExtract.program (Program)
open ProgramExtract.environment (PreparedInput EvaluationLimits)
open ProgramExtract.evaluation_context (CancellationSignal)
open ProgramProof (Inputs DefaultStorage Unset Viewed fresh start mark Reports limitsOf)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearOrderingExtract.eval.linear (LinearProgram)
open LinearOrderingExtract.eval.source_eval (evaluate)
open RestatementView (Run)
open feelite.diagnostic (Span)

noncomputable section

def Defaults : Prop :=
  Unset ∧ Viewed (none : Option CancellationSignal) ∧ (∃ s, DefaultStorage = .ok s)

variable {p : Program} {arg : Option PreparedInput} {slots : Option Slots}
  {e l r : Expr} {o : OrderedComparison} {v : Verdict}

def leafStep (e : Expr) (steps : Usize) (next : Usize → Verdict) : Verdict :=
  match e.kind with
  | .Host _ _ => stepVerdict e.span steps next
  | _ => next steps

def comparisonVerdict (e l r : Expr) (o : OrderedComparison) (steps : Usize) (v : Verdict) : Verdict :=
  leafStep l steps fun afterLeft =>
    leafStep r afterLeft fun afterRight =>
      debitResult afterRight (.exhausted (limitDiagnostic e.span (label o))) (fun _ => v)

theorem leafStep_kind {e : Expr} {a : OperandShape} (h : e.kind = a.kind)
    (steps : Usize) (next : Usize → Verdict) :
    leafStep e steps next = inputVerdict a e.span steps next := by
  cases a <;> simp only [leafStep, h, OperandShape.kind, inputVerdict, inputResult, stepVerdict]

theorem comparisonVerdict_kind {e l r : Expr} {a b : OperandShape}
    (lhs : l.kind = a.kind) (rhs : r.kind = b.kind)
    (o : OrderedComparison) (steps : Usize) (v : Verdict) :
    comparisonVerdict e l r o steps v =
      applyResult e.span l.span r.span (label o) a b steps Verdict.exhausted v := by
  simp only [comparisonVerdict, leafStep_kind lhs, leafStep_kind rhs, inputVerdict, applyResult]

theorem values {x y : Value} (takeSlots : ProgramProof.SlotsTake) (txt : PowerDiagnostics.Text)
    (calls : LibraryCalls) (defaults : Defaults) (share : SharedCopy) (i : Inputs p)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program) (root : e.kind = .Binary (token o) l r)
    (ready : Admitted p arg slots) (fitL : FitsHostSlot l) (fitR : FitsHostSlot r)
    (left : Leaf slots l (.Ok x)) (right : Leaf slots r (.Ok y))
    (pair : Pair e.span o x y v)
    (leftContent : ValueCopyContent x) (rightContent : ValueCopyContent y)
    (reads : ComparisonReads x y) (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) :
    Answers p arg (exactlyReturning (ValueCopyReturns x ∧ ValueCopyReturns y)
      ((comparisonVerdict e l r o limits.steps v).stamp i.source.source_id)) := by
  obtain ⟨ctx, made, _, active⟩ := fresh defaults.1 defaults.2.1 defaults.2.2
  obtain ⟨a, lhs, first⟩ := Reading.ofLeaf (poll := Polls.fixed) left fitL active
  obtain ⟨b, rhs, second⟩ := Reading.ofLeaf (poll := Polls.fixed) right fitR active
  obtain ⟨a', b', ca, cb, stored⟩ := lowering_returned e l r (token o) (label o) a b p.program root lhs rhs
    (spelling o) (a.name_copied share) (b.name_copied share) compiled
  rw [first.lowered_eq ca leftContent, second.lowered_eq cb rightContent] at stored
  rw [comparisonVerdict_kind lhs rhs]
  apply answers_run takeSlots i ready made limits configured
  · intro _ _
    exact ⟨label o, by rw [stored]; rfl⟩
  · dsimp only
    rw [stored]
    let s : Evaluation := { start i ctx limits with input := slots }
    have execution := ordered_apply_run s s (fun _ => Polls.fixed) limits.steps txt e.span l.span r.span
      (token o) (label o) first second active (value_copy share x leftContent) (value_copy share y rightContent) (dispatch calls txt _ pair reads)
    have mapped := applyResult_map (fun v : Verdict => (v.inside, s))
      e.span l.span r.span (label o) a b limits.steps Verdict.exhausted v
    exact ⟨fun r h => ⟨_, (execution.1 r h).trans mapped.symm⟩, execution.2⟩

def faultAnswer (returns : Prop) (code op : Str) (id : ProgramProof.Label) (span : Span) (v : Verdict) :
    ProgramProof.Returned → ProgramProof.Projected → Prop :=
  match v with
  | .problem _ => faultsReturning returns code op id span
  | other => exactlyReturning returns (other.stamp id)

theorem faultAnswer_of_exact (returns : Prop) (code op : Str) (id : ProgramProof.Label) (span : Span) (v : Verdict)
    (reported : ∀ d, v = .problem d → Reports (mark id d) op id span code)
    {out : ProgramProof.Returned} {short : ProgramProof.Projected}
    (result : exactlyReturning returns (v.stamp id) out short) :
    faultAnswer returns code op id span v out short := by
  cases v with
  | problem d =>
    exact ⟨mark id d, reported d rfl,
      ⟨fun y h => Result.ok_injective (result.1.1 y h), result.1.2⟩,
      ⟨fun y h => Result.ok_injective (result.2.1 y h), result.2.2⟩⟩
  | truth | null | stopped | exhausted => exact result

def unavailableAnswer (p : LinearProgram) (site : LinearOrderingExtract.eval.linear.Site)
    (keyText : Str) (id : ProgramProof.Label) (steps : Usize) :
    ProgramProof.Returned → ProgramProof.Projected → Prop :=
  fun out short =>
    match steps.checked_sub 1#usize with
    | some _ => faults (toStr "UNKNOWN_NAME") keyText id site.span out short
    | none =>
      out = Std.bind (site.operation.text p) (fun op => ((Verdict.exhausted (limitDiagnostic site.span op)).stamp id).output) ∧
      short = Std.bind (site.operation.text p) (fun op => ((Verdict.exhausted (limitDiagnostic site.span op)).stamp id).project)

theorem absent_left (takeSlots : ProgramProof.SlotsTake) (txt : PowerDiagnostics.Text) (defaults : Defaults) (i : Inputs p)
    (ready : Admitted p arg slots) (site : LinearOrderingExtract.eval.linear.Site)
    {dest keyIndex : U32} {slot : Usize} {key : Key} {keyText : Str}
    (fit : SlotFits slot)
    (code : readIndex p.program.code 0#u32 = .ok (.Input dest (UScalar.cast .U32 slot) keyIndex))
    (atSite : readIndex p.program.sites 0#u32 = .ok site)
    (keyAt : readIndex p.program.names keyIndex = .ok key)
    (named : readName key = .ok keyText) (absent : Reads slots slot none)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) :
    Answers p arg (unavailableAnswer p.program site keyText i.source.source_id limits.steps) := by
  obtain ⟨ctx, made, _, active⟩ := fresh defaults.1 defaults.2.1 defaults.2.2
  cases paid : limits.steps.checked_sub 1#usize with
  | some next =>
    refine (answers (v := .problem (missing site.span keyText)) i ready takeSlots made limits configured ?_ ?_).imp ?_
    · intro x hx
      cases hx
    · exact ⟨_, initial_input_missing { start i ctx limits with input := slots } (fun _ => Polls.fixed)
        limits.steps next paid p.program site dest _ keyIndex key keyText code atSite keyAt active named
        (by rw [slot_roundtrip slot fit]; exact absent) txt⟩
    · intro _ _ result
      simp only [unavailableAnswer, paid]
      exact ⟨mark i.source.source_id (missing site.span keyText), Reports.of_borrowed rfl, result⟩
  | none =>
    have raw := initial_input_exhausted { start i ctx limits with input := slots } (fun _ => Polls.fixed)
      limits.steps p.program site dest _ keyIndex code atSite active paid txt
    cases site with
    | mk span operation =>
      cases operation with
      | Static op =>
        simp only [LinearOrderingExtract.eval.linear.Operation.text, Std.bind_ok] at raw
        refine (answers (v := .exhausted (limitDiagnostic span op)) i ready takeSlots made limits configured
          (fun _ h => by cases h) ⟨_, raw⟩).imp ?_
        intro _ _ result
        unfold exactly at result
        simpa only [unavailableAnswer, paid, LinearOrderingExtract.eval.linear.Operation.text, Std.bind_ok] using result
      | Name index =>
        simp only [LinearOrderingExtract.eval.linear.Operation.text, Std.bind_fail] at raw
        have failed := observation_failure takeSlots i (fun _ => Polls.fixed) ready limits configured raw
        rw [ProgramProof.fixed_program] at failed
        cases arg <;> simp only [Answers, unavailableAnswer, paid, LinearOrderingExtract.eval.linear.Operation.text,
          Std.bind_fail, Program.evaluate, Program.evaluate_prepared, made, Std.bind_ok, failed,
          Program.evaluate_value, Program.evaluate_prepared_value] <;> exact ⟨trivial, trivial⟩


theorem debit_problem {steps : Usize} {d r wanted : feelite.diagnostic.Diagnostic}
    {next : Usize → Verdict}
    (h : debitResult steps (.exhausted r) next = .problem d)
    (keeps : ∀ steps, next steps = .problem d → d = wanted) : d = wanted := by
  unfold debitResult at h
  split at h
  · cases h
  · exact keeps _ h

theorem input_problem {a : OperandShape} {span : Span} {steps : Usize}
    {d wanted : feelite.diagnostic.Diagnostic} {next : Usize → Verdict}
    (h : inputVerdict a span steps next = .problem d)
    (keeps : ∀ steps, next steps = .problem d → d = wanted) : d = wanted := by
  cases a with
  | input => exact debit_problem h keeps
  | number | null | boolean => exact keeps steps h

theorem leaf_problem {e : Expr} {steps : Usize}
    {d wanted : feelite.diagnostic.Diagnostic} {next : Usize → Verdict}
    (h : leafStep e steps next = .problem d)
    (keeps : ∀ steps, next steps = .problem d → d = wanted) : d = wanted := by
  unfold leafStep at h
  split at h
  · exact debit_problem h keeps
  · exact keeps steps h

theorem absent_right (takeSlots : ProgramProof.SlotsTake) (txt : PowerDiagnostics.Text)
    (defaults : Defaults) (share : SharedCopy) (i : Inputs p)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program) (root : e.kind = .Binary (token o) l r)
    (ready : Admitted p arg slots) {x : Value} (fitL : FitsHostSlot l)
    (left : Leaf slots l (.Ok x)) {j : Usize} {key : Key} {keyText : Str} (fitR : SlotFits j)
    (kind : r.kind = .Host j key) (named : readName key = .ok keyText) (absent : Reads slots j none)
    (content : ValueCopyContent x) (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) :
    Answers p arg (faultAnswer (ValueCopyReturns x) (toStr "UNKNOWN_NAME") keyText i.source.source_id r.span
      (leafStep l limits.steps fun next => stepVerdict r.span next (fun _ => .problem (missing r.span keyText)))) := by
  obtain ⟨ctx, made, _, active⟩ := fresh defaults.1 defaults.2.1 defaults.2.2
  obtain ⟨a, lhs, first⟩ := Reading.ofLeaf (poll := Polls.fixed) left fitL active
  obtain ⟨a', b', ca, cb, stored⟩ := lowering_returned e l r (token o) (label o) a (.input j key) p.program
    root lhs kind (spelling o) (a.name_copied share) ((OperandShape.input j key).name_copied share) compiled
  have right : OperandShape.input j key = b' := Result.ok_injective cb
  rw [first.lowered_eq ca content, ← right] at stored
  rw [leafStep_kind lhs]
  let v := inputVerdict a l.span limits.steps fun next =>
    stepVerdict r.span next (fun _ => .problem (missing r.span keyText))
  refine (answers_run (v := v) takeSlots i ready made limits configured
      (returns := ValueCopyReturns x) ?_ ?_).imp ?_
  · intro _ _
    exact ⟨label o, by rw [stored]; rfl⟩
  · dsimp only
    let s : Evaluation := { start i ctx limits with input := slots }
    have empty : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 j)) none := by
      rw [slot_roundtrip j fitR]
      exact absent
    rw [stored]
    have execution : Run (ValueCopyReturns x)
        (evaluate.answer.observed (fun _ => Polls.fixed) s
          (orderedProgram e.span l.span r.span (token o) (label o) a (.input j key)) limits.steps)
        (· = (v.inside, s)) := by
      cases paid : limits.steps.checked_sub 1#usize with
      | none =>
        cases first <;> simpa [v, inputVerdict, inputResult, stepVerdict, debitResult, paid, firstLimit, Verdict.inside] using
          (run_of_eq (ordered_initial_exhausted s (fun _ => Polls.fixed) limits.steps
            e.span l.span r.span (token o) (label o) _ (.input j key) active paid txt))
      | some next =>
        cases first with
        | number | null | boolean =>
          simpa [v, inputVerdict, inputResult, stepVerdict, debitResult, paid, Verdict.inside] using
            (run_of_eq (ordered_first_right_missing s (fun _ => Polls.fixed) limits.steps next paid
              e.span l.span r.span (token o) (label o) _ rfl j key keyText active named empty txt))
        | input go read bound =>
          cases debit : next.checked_sub 1#usize <;>
            simpa [v, inputVerdict, inputResult, stepVerdict, debitResult, paid, debit, Verdict.inside] using
              (ordered_right_lookup share s (fun _ => Polls.fixed) limits.steps next paid e.span l.span r.span
                (token o) (label o) _ j _ key _ keyText x go read bound content txt).2 active named empty
    exact ⟨fun raw h => ⟨_, execution.1 raw h⟩, execution.2⟩
  · intro _ _ result
    refine faultAnswer_of_exact _ _ _ _ _ _ ?_ result
    intro d h
    have same : d = missing r.span keyText := by
      exact input_problem h (fun _ next => debit_problem next (fun _ eq => (Verdict.problem.inj eq).symm))
    rw [same]
    exact Reports.of_borrowed rfl

end
end Feelite.OrderingEvaluation
