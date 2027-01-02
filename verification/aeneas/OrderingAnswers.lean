import OrderingOutcomes
import OrderingRun

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Number)
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open PowerBudgetExtract (Poll Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token label Mismatch Ranked)
open ProgramExtract.program (Program)
open ProgramExtract.environment (PreparedInput PreparedInputData Environment EvaluationLimits)
open ProgramProof (Inputs mark Reports ReportsUnder reportsUnder_mark limitsOf)
open LinearOrderingExtract.eval.linear (LinearProgram)
open LinearOrderingExtract.eval.source_eval (evaluate)
open RestatementView (Run IsNarrow WideReads)
open Classical

noncomputable section

def Checks.literal_pair : Prop :=
  ProgramProof.SlotsTake → PowerDiagnostics.Text → LibraryCalls → Defaults →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (o : OrderedComparison) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program → e.kind = .Binary (token o) l r → l.kind = .Number a → r.kind = .Number b →
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    ValueCopyContent (.Number a) → ValueCopyContent (.Number b) →
    let truth := NumericDispatch.comparesStored (NumericDispatch.op o) a b
    ∀ limits, limitsOf p.environment = .ok limits →
    Answers p none (exactlyReturning (ValueCopyReturns (.Number a) ∧ ValueCopyReturns (.Number b))
      ((comparisonVerdict e l r o limits.steps (.truth truth)).stamp i.source.source_id))

def Checks.host_pair : Prop :=
  ProgramProof.SlotsTake → SharedCopy → PowerDiagnostics.Text → LibraryCalls → Defaults →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (o : OrderedComparison)
    (a b : Number) (input : PreparedInput) (env : Environment) (d : PreparedInputData)
    (j k : Usize) (x y : Key) (sx sy : Str),
    p.environment = some env → ProgramProof.read input.backing = .ok d → matchesEnv env d = .ok true →
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program → e.kind = .Binary (token o) l r → l.kind = .Host j x → r.kind = .Host k y →
    readName x = .ok sx → readName y = .ok sy →
    SlotFits j → SlotFits k →
    fetch d.slots j = .ok (some (.Number a)) → fetch d.slots k = .ok (some (.Number b)) →
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    ValueCopyContent (.Number a) → ValueCopyContent (.Number b) →
    let truth := NumericDispatch.comparesStored (NumericDispatch.op o) a b
    ∀ limits, limitsOf p.environment = .ok limits →
    Answers p (some input) (exactlyReturning (ValueCopyReturns (.Number a) ∧ ValueCopyReturns (.Number b))
      ((comparisonVerdict e l r o limits.steps (.truth truth)).stamp i.source.source_id))

def Checks.null_absent : Prop :=
  ProgramProof.SlotsTake → SharedCopy → PowerDiagnostics.Text → Defaults →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (o : OrderedComparison)
    (a : PreparedInput) (table : Slots) (j k : Usize) (x y : Key) (sx sy : Str),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program → e.kind = .Binary (token o) l r → Admitted p (some a) (some table) →
    l.kind = .Host j x → r.kind = .Host k y → readName x = .ok sx → readName y = .ok sy →
    SlotFits j → SlotFits k →
    fetch table j = .ok (some .Null) → fetch table k = .ok none →
    ∀ limits, limitsOf p.environment = .ok limits →
    Answers p (some a) (faultAnswer True (toStr "UNKNOWN_NAME") sy i.source.source_id r.span
      (leafStep l limits.steps fun next => stepVerdict r.span next (fun _ => .problem (missing r.span sy))))

def Checks.values : Prop :=
  ProgramProof.SlotsTake → SharedCopy → PowerDiagnostics.Text → LibraryCalls → Defaults →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (o : OrderedComparison)
    (arg : Option PreparedInput) (table : Option Slots) (x y : Value),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program → e.kind = .Binary (token o) l r → Admitted p arg table →
    FitsHostSlot l → FitsHostSlot r → Leaf table l (.Ok x) → Leaf table r (.Ok y) →
    ValueCopyContent x → ValueCopyContent y →
    ∀ limits, limitsOf p.environment = .ok limits →
    let returns := ValueCopyReturns x ∧ ValueCopyReturns y
    let verdict := comparisonVerdict e l r o limits.steps
    ((x = .Null ∧ Ranked y ∨ Ranked x ∧ y = .Null) →
      Answers p arg (exactlyReturning returns ((verdict .null).stamp i.source.source_id))) ∧
    (x = .Null → y = .Null →
      Answers p arg (exactlyReturning returns ((verdict (bothNull o)).stamp i.source.source_id))) ∧
    (Mismatch x y → Answers p arg (faultAnswer returns (toStr "TYPE_MISMATCH") (label o) i.source.source_id e.span
      (verdict (.problem ⟨e.span, .Borrowed (toStr "TYPE_MISMATCH"), label o,
        toStr "ordering is defined only for matching ordered types", none, toStr ""⟩))))

set_option linter.unusedVariables false in
def Checks.unavailable : Prop :=
  ProgramProof.SlotsTake →
  ∀ (txt : PowerDiagnostics.Text) (defaults : Defaults) (p : Program) (i : Inputs p)
    (arg : Option PreparedInput) (slots : Option Slots),
    Admitted p arg slots →
    ∀ (site : LinearOrderingExtract.eval.linear.Site) (dest keyIndex : U32) (slot : Usize)
      (key : Key) (nameText : Str),
      SlotFits slot →
      readIndex p.program.code 0#u32 = .ok (.Input dest (UScalar.cast .U32 slot) keyIndex) →
      readIndex p.program.sites 0#u32 = .ok site →
      readIndex p.program.names keyIndex = .ok key →
      readName key = .ok nameText → Reads slots slot none →
      ∀ limits, limitsOf p.environment = .ok limits →
      Answers p arg (unavailableAnswer p.program site nameText i.source.source_id limits.steps)

theorem literal_pair : Checks.literal_pair := by
  intro takeSlots txt calls defaults p i e l r o a b compiled root lhs rhs reads leftContent rightContent truth limits configured
  obtain ⟨ctx, made, _, active⟩ := ProgramProof.fresh defaults.1 defaults.2.1 defaults.2.2
  obtain ⟨a', b', ca, cb, stored⟩ := lowering_returned e l r (token o) (label o) (.number a) (.number b)
    p.program root lhs rhs (spelling o) trivial trivial compiled
  rw [OperandShape.lowered_number ca leftContent, OperandShape.lowered_number cb rightContent] at stored
  let v := Verdict.truth (NumericDispatch.comparesStored (NumericDispatch.op o) a b)
  rw [comparisonVerdict_kind (a := .number a) (b := .number b) lhs rhs]
  apply answers_run takeSlots i .absent made limits configured
  · intro _ _
    exact ⟨label o, by rw [stored]; rfl⟩
  · dsimp only
    rw [stored]
    let s := ProgramProof.start i ctx limits
    have execution := ordered_apply_run s s (fun _ => Polls.fixed) limits.steps txt e.span l.span r.span
      (token o) (label o) (.number a) (.number b) active (number_copy_run a leftContent)
      (number_copy_run b rightContent) (dispatch calls txt s (.numbers a b) reads)
    have mapped := applyResult_map (fun v : Verdict => (v.inside, s))
      e.span l.span r.span (label o) (.number a) (.number b) limits.steps Verdict.exhausted v
    exact ⟨fun result h => ⟨_, (execution.1 result h).trans mapped.symm⟩, execution.2⟩

theorem host_pair : Checks.host_pair := by
  intro takeSlots share txt calls defaults p i e l r o a b input env d j k x y sx sy
    bound loaded same compiled root lhs rhs lx ry fitL fitR first second reads leftContent rightContent truth limits configured
  exact values takeSlots txt calls defaults share i compiled root (.present bound loaded same)
    (by simp only [FitsHostSlot, lhs]; exact fitL) (by simp only [FitsHostSlot, rhs]; exact fitR)
    (.host j x sx (some (.Number a)) lhs lx first)
    (.host k y sy (some (.Number b)) rhs ry second)
    (.numbers a b) leftContent rightContent reads limits configured

theorem null_absent : Checks.null_absent := by
  intro takeSlots share txt defaults p i e l r o arg table j k x y sx sy compiled root ready lhs rhs lx ry
    fitL fitR first second limits configured
  exact absent_right takeSlots txt defaults share i compiled root ready
    (by simp only [FitsHostSlot, lhs]; exact fitL)
    (.host j x sx (some .Null) lhs lx first) fitR rhs ry second trivial limits configured

theorem unavailable : Checks.unavailable := by
  intro takeSlots txt defaults p i arg slots ready site dest keyIndex slot key nameText fit code atSite keyAt named absent limits configured
  exact absent_left takeSlots txt defaults i ready site fit code atSite keyAt named absent limits configured

theorem null_or_invalid : Checks.values := by
  intro takeSlots share txt calls defaults p i e l r o arg table x y compiled root ready fitL fitR left right
    leftContent rightContent limits configured
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨rfl, ranked⟩ | ⟨ranked, rfl⟩)
    · exact values takeSlots txt calls defaults share i compiled root ready fitL fitR left right
        (.left y ranked) leftContent rightContent trivial limits configured
    · cases x <;> exact values takeSlots txt calls defaults share i compiled root ready fitL fitR left right
        (.right _ ranked) leftContent rightContent trivial limits configured
  · rintro rfl rfl
    have run := values takeSlots txt calls defaults share i compiled root ready fitL fitR left right
      .nulls leftContent rightContent trivial limits configured
    cases o <;> exact run
  · intro bad
    have reads : ComparisonReads x y := by
      cases x <;> cases y <;> first | exact trivial | exact bad.elim
    let raw : feelite.diagnostic.Diagnostic := ⟨e.span, .Borrowed (toStr "TYPE_MISMATCH"), label o,
      toStr "ordering is defined only for matching ordered types", none, toStr ""⟩
    refine (values takeSlots txt calls defaults share i compiled root ready fitL fitR left right
      (.mismatch x y bad) leftContent rightContent reads limits configured).imp ?_
    intro _ _ result
    refine faultAnswer_of_exact _ _ _ _ _ _ ?_ result
    intro d eq
    have same : d = raw := by
      exact leaf_problem eq fun _ afterLeft =>
        leaf_problem afterLeft fun _ afterRight =>
          debit_problem afterRight fun _ same => (Verdict.problem.inj same).symm
    rw [same]
    exact Reports.of_borrowed rfl

theorem evaluate_result (share : SharedCopy) (txt : PowerDiagnostics.Text) (calls : LibraryCalls)
    {p : LinearProgram} {s : Evaluation} {poll : U32 → Poll} {span lhs rhs : BoundarySpec.Span}
    {o : OrderedComparison} {a b : OperandShape} {v : Usize → Verdict} (steps : Usize)
    (stored : p = orderedProgram span lhs rhs (token o) (label o) a b)
    (clean : s.warnings.val = [])
    (witness : Expected s.context s.input poll span lhs rhs o a b v) :
    let execution := OutcomeCall.Ordering.eval.evaluate_host_aware_from_state.observed poll s p steps
    if poll 0#u32 s.context = .ok true then execution = (v steps).output
    else PathContent s.context s.input poll a b → PathReads s.context s.input poll a b →
      Run (PathReturns s.context s.input poll a b) execution (fun result => .ok result = (v steps).output) := by
  subst p
  have checked := run share txt calls s poll steps span lhs rhs o witness
  dsimp only at checked ⊢
  by_cases h : poll 0#u32 s.context = .ok true
  · simp only [h, ↓reduceIte] at checked ⊢
    exact finish (v steps) clean (fun _ _ => ⟨label o, rfl⟩) checked
  · rw [ite_eq_right h] at checked ⊢
    intro content reads
    exact finish_run (v steps) clean (fun _ _ => ⟨label o, rfl⟩) (checked content reads)

set_option linter.unusedVariables false in
def Checks.schedule : Prop :=
  ProgramProof.SlotsTake →
  ∀ (txt : PowerDiagnostics.Text) (calls : LibraryCalls)
    (share : SharedCopy) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (o : OrderedComparison) (arg : Option PreparedInput) (slots : Option Slots)
    (poll : U32 → Poll) (v : Usize → Verdict) (a b : OperandShape)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program) (root : e.kind = .Binary (token o) l r)
    (lhs : l.kind = a.kind) (rhs : r.kind = b.kind) (ready : Admitted p arg slots)
    (witness : Expected ctx slots poll e.span l.span r.span o a b v),
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed poll p arg ctx
    if poll 0#u32 ctx = .ok true then out = (v limits.steps).output
    else PathContent ctx slots poll a b → PathReads ctx slots poll a b →
    let returns := PathReturns ctx slots poll a b
    match v limits.steps with
    | .problem raw =>
      ∃ d, ReportsUnder raw i.source.source_id d ∧ Run returns out (· = .Ok (.NullWithError d))
    | other => Run returns out (fun result => .ok result = (other.stamp i.source.source_id).output)

theorem schedule : Checks.schedule := by
  intro takeSlots txt calls share p i ctx e l r o arg slots poll v a b compiled root lhs rhs ready witness limits configured
  obtain ⟨a', b', ca, cb, stored⟩ := lowering_returned e l r (token o) (label o) a b p.program root lhs rhs
    (spelling o) (a.name_copied share) (b.name_copied share) compiled
  dsimp only
  by_cases stop : poll 0#u32 ctx = .ok true
  · rw [ite_eq_left stop]
    have verdict : (v limits.steps).stamp i.source.source_id = v limits.steps := by
      cases witness with
      | stopped => rfl
      | binaryStop first second _ =>
        cases first <;> cases second <;> simp_all [OperandShape.nextPc, inputVerdict, inputResult, Verdict.stamp]
      | left go _ _ => simp [stop] at go
      | rightStop first _ => cases first; simp_all
      | right first go _ _ => cases first <;> simp_all [OperandShape.nextPc]
      | apply first second go _ => cases first <;> cases second <;> simp_all [OperandShape.nextPc]
    rw [← verdict]
    apply observed takeSlots i poll ready limits configured (fun _ _ => ⟨label o, by rw [stored]; rfl⟩)
    dsimp only
    rw [stored]
    have checked := run_compiled share txt calls { ProgramProof.start i ctx limits with input := slots }
      poll limits.steps e.span l.span r.span o witness ca cb
    have firstStop : poll 0#u32 ({ ProgramProof.start i ctx limits with input := slots } : Evaluation).context = .ok true := stop
    dsimp only at checked
    rw [ite_eq_left firstStop] at checked
    exact ⟨_, checked⟩
  · rw [ite_eq_right stop]
    intro content reads
    have projected := observed_run (v := v limits.steps) takeSlots i poll ready limits configured
      (fun _ _ => ⟨label o, by rw [stored]; rfl⟩) (returns := PathReturns ctx slots poll a b) (by
        dsimp only
        rw [stored]
        have checked := run_compiled share txt calls { ProgramProof.start i ctx limits with input := slots }
          poll limits.steps e.span l.span r.span o witness ca cb
        dsimp only at checked
        have firstActive : poll 0#u32 ({ ProgramProof.start i ctx limits with input := slots } : Evaluation).context ≠ .ok true := stop
        rw [ite_eq_right firstActive] at checked
        have run := checked content reads
        exact ⟨fun result h => ⟨_, run.1 result h⟩, run.2⟩)
    cases resolved : v limits.steps with
    | problem d =>
      rw [resolved] at projected
      exact ⟨mark i.source.source_id d, reportsUnder_mark i.source.source_id d,
        fun out r => Result.ok_injective (projected.1 out r), projected.2⟩
    | truth | null | stopped | exhausted =>
      rw [resolved] at projected
      exact projected

set_option linter.unusedVariables false in
def Checks.stopped : Prop :=
  ProgramProof.SlotsTake →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (arg : Option PreparedInput) (slots : Option Slots) (ready : Admitted p arg slots)
    (span lhs rhs : BoundarySpec.Span) (o : OrderedComparison) (a b : OperandShape)
    (stored : p.program = orderedProgram span lhs rhs (token o) (label o) a b)
    (stop : ProgramExtract.evaluation_context.EvaluationContext.is_cancelled ctx = .ok true),
    Program.evaluate_with_context p arg ctx = .ok (.Err .Cancelled)

theorem stopped : Checks.stopped := by
  intro takeSlots p i ctx arg slots ready span lhs rhs o a b stored stop
  obtain ⟨limits, configured⟩ := ProgramProof.limits_available p.environment
  apply context (v := .stopped) takeSlots i ready limits configured (fun _ h => by cases h)
  dsimp only
  rw [stored]
  exact ⟨_, ordered_initial_cancelled _ (fun _ => Polls.fixed) limits.steps span lhs rhs _ _ a b stop⟩

set_option linter.unusedVariables false in
def Checks.steps : Prop :=
  ∀ (txt : PowerDiagnostics.Text) (calls : LibraryCalls) (share : SharedCopy)
    (s : Evaluation) (poll : U32 → Poll) (span lhs rhs : BoundarySpec.Span)
    (o : OrderedComparison) (l r : OperandShape) (v : Usize → Verdict) (steps : Usize),
    Expected s.context s.input poll span lhs rhs o l r v →
      let execution := evaluate.answer.observed poll s (orderedProgram span lhs rhs (token o) (label o) l r) steps
      if poll 0#u32 s.context = .ok true then execution = .ok ((v steps).inside, s)
      else PathContent s.context s.input poll l r → PathReads s.context s.input poll l r →
        Run (PathReturns s.context s.input poll l r) execution (· = ((v steps).inside, s))

theorem steps : Checks.steps := by
  intro txt calls share s poll span lhs rhs o l r v steps witness
  exact run share txt calls s poll steps span lhs rhs o witness

def Checks.rejected : Prop :=
  Defaults → ∀ (p : Program) (a : PreparedInput), ProgramProof.Viewed p.environment →
    (p.environment = none ∨ ∃ (env : Environment) (d : PreparedInputData),
      p.environment = some env ∧ ProgramProof.read a.backing = .ok d ∧
      matchesEnv env d = .ok false) →
    Program.evaluate_prepared p a = .ok (.Err .EnvironmentMismatch) ∧
    Program.evaluate_prepared_value p a = .ok (.Err (.Runtime .EnvironmentMismatch))

theorem rejected : Checks.rejected := by
  intro defaults p a view different
  obtain ⟨ctx, made, _, _⟩ := ProgramProof.fresh defaults.1 defaults.2.1 defaults.2.2
  have full : Program.evaluate_prepared p a = .ok (.Err .EnvironmentMismatch) := by
    simp only [Program.evaluate_prepared, made, Std.bind_ok]
    rcases different with absent | ⟨env, d, bound, loaded, different⟩
    · exact unbound ctx view absent
    · exact mismatch ctx view bound loaded different
  exact ⟨full, ((ProgramProof.projections p).2 a).2.2 .EnvironmentMismatch full⟩

end
end Feelite.OrderingEvaluation

#print axioms Feelite.ProgramProof.projections
#print axioms Feelite.OrderingEvaluation.clone
#print axioms Feelite.OrderingEvaluation.numeric_copy
#print axioms Feelite.OrderingEvaluation.host
#print axioms Feelite.OrderingEvaluation.library
#print axioms Feelite.OrderingEvaluation.dispatch
#print axioms Feelite.OrderingEvaluation.spelling
#print axioms Feelite.OrderingEvaluation.run
#print axioms Feelite.OrderingEvaluation.source
#print axioms Feelite.OrderingEvaluation.value
#print axioms Feelite.OrderingEvaluation.finish
#print axioms Feelite.OrderingEvaluation.evaluate_result
#print axioms Feelite.OrderingEvaluation.host_with
#print axioms Feelite.OrderingEvaluation.prepared
#print axioms Feelite.OrderingEvaluation.mismatch
#print axioms Feelite.OrderingEvaluation.unbound
#print axioms Feelite.OrderingEvaluation.returned
#print axioms Feelite.OrderingEvaluation.observed
#print axioms Feelite.OrderingEvaluation.context
#print axioms Feelite.OrderingEvaluation.answers
#print axioms Feelite.OrderingEvaluation.values
#print axioms Feelite.OrderingEvaluation.absent_left
#print axioms Feelite.OrderingEvaluation.absent_right
#print axioms Feelite.OrderingEvaluation.literal_pair
#print axioms Feelite.OrderingEvaluation.host_pair
#print axioms Feelite.OrderingEvaluation.null_absent
#print axioms Feelite.OrderingEvaluation.unavailable
#print axioms Feelite.OrderingEvaluation.null_or_invalid
#print axioms Feelite.OrderingEvaluation.stopped
#print axioms Feelite.OrderingEvaluation.schedule
#print axioms Feelite.OrderingEvaluation.steps
#print axioms Feelite.OrderingEvaluation.rejected
