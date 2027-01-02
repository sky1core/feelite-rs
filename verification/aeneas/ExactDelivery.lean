import ExactOperators
import NumberStorageSpec
import BoundaryCommon
import DecimalArithmetic
import BoundaryArithmeticProof
import DirectArithmetic
import ExactDiagnostic
import ExactStack
import StackDelivery
import RestatementView

namespace Feelite.ExactStack

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (Run WideReads WideCopyValue IsNarrow ValidSlots stored toFixed SelectsNarrow)
open OperandCall.«syntax».ast (Op)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.source_eval (evaluate)
open BinaryExtract.eval (operate_binary)
open ExactOperators (Calls Projection)
open ExactOperators.Checks (symbol operatorName)
open OutcomeCall.outcome (EvaluationOutcome)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open StackDelivery (reports success)
open PowerDiagnostics (overflow)
open PowerBudgetExtract (Poll)

noncomputable section

abbrev Evaluated := Result (Outcome Value × Evaluation)

def Published (raw : Evaluated) (output : StackDelivery.Returned)
    (v : Evaluation) (e : Expr) (o : Operation) (q : ℚ) : Prop :=
  let op := operatorName o
  ∃ n,
    (∃ t, raw = .ok (.Ok (.Number n), t) ∧
      RestatementView.ValidSlots t.wide_slots ∧ {t with wide_slots := v.wide_slots} = v) ∧ Holds (RestatementView.stored n) q ∧ Canonical (RestatementView.stored n).1 ∧
    ((Feelite.RestatementView.stored n).2 = .Ok () ↔ Fits 38 q) ∧
    (Fits 38 q → output = .ok (.Ok (success v.warnings (.Number n))) ∧
       EvaluationOutcome.into_value_result (success v.warnings (.Number n)) = .ok (.Ok (.Number n))) ∧
    (¬ Fits 38 q → ∃ why, (Feelite.RestatementView.stored n).2 = .Err why ∧
       PublicClassificationSpecIndependent.Allowed q (.Err why) ∧ reports v.warnings output (rejection e.span op why))
def Delivered (raw : Evaluated) (output : StackDelivery.Returned)
    (v : Evaluation) (e : Expr) (o : Operation) (a b : Number) : Prop :=
  let q := combined o (value (RestatementView.stored a)) (value (RestatementView.stored b))
  let op := operatorName o
  let literals := RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b ∧
    (∀ program, LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok program →
      constantReturns program.constants.val 0 ∧ constantReturns program.constants.val 1)
  let returns := literals ∧ DecimalArithmetic.ArithmeticReturns v.wide_slots o a b
  let accepted :=
    RestatementView.ValidSlots v.wide_slots →
    RestatementView.Run returns raw (fun (out, next) =>
      RestatementView.ValidSlots next.wide_slots ∧ {next with wide_slots := v.wide_slots} = v ∧
      ∃ n, out = .Ok (.Number n) ∧ Holds (RestatementView.stored n) q ∧
        Canonical (RestatementView.stored n).1 ∧ ((RestatementView.stored n).2 = .Ok () ↔ Fits 38 q)) ∧
    (DecimalArithmetic.ArithmeticReadsOutput o a b →
      (∀ r out, raw = .ok r → output = .ok out → Published (.ok r) (.ok out) v e o q) ∧
      (returns → ∃ out, output = .ok out))
  (RestatementView.WideReads ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b) →
  (RestatementView.WideCopyValue ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b) →
  (Fits 76 q → DecimalArithmetic.ArithmeticContent o a b → accepted) ∧
  (Fits 38 (value (RestatementView.stored a)) → Fits 38 (value (RestatementView.stored b)) →
    DecimalArithmetic.ArithmeticContent o a b → accepted) ∧
  (¬ Fits 76 q →
    RestatementView.Run literals raw (· = (.Err (overflow e.span op), v)) ∧
    RestatementView.Run literals output (fun out => reports v.warnings (.ok out) (overflow e.span op)))

private theorem published_number
    (projection : Projection) (text : PowerDiagnostics.Text)
    (poll : Poll) (s t : Evaluation) (steps : Usize) (e : Expr) (o : Operation) (a b n : Number) (q : ℚ)
    (valid : ValidSlots t.wide_slots) (preserved : {t with wide_slots := s.wide_slots} = s)
    (run : evaluate.answer.observed poll s (binaryProgram e.span (symbol o) (operatorName o) a b) steps =
      .ok (.Ok (.Number n), t))
    (held : Holds (stored n) q) (canonical : Canonical (stored n).1)
    (classified : (stored n).2 = .Ok () ↔ Fits 38 q) (reads : WideReads ∨ IsNarrow n)
    (publicCheck : Fits 38 q → PublicationExtract.eval.publication.validate
      (.Number n) e.span (operatorName o) = .ok (.Ok ())) :
    let raw := evaluate.answer.observed poll s (binaryProgram e.span (symbol o) (operatorName o) a b) steps
    let out := evaluate_host_aware_from_state.observed poll s
      (binaryProgram e.span (symbol o) (operatorName o) a b) steps
    Published raw out s e o q ∧ ∃ result, out = .ok result := by
  have origin : (binaryProgram e.span (symbol o) (operatorName o) a b).origin.operation.text
      (binaryProgram e.span (symbol o) (operatorName o) a b) = .ok (operatorName o) := rfl
  have warnings : t.warnings = s.warnings := congrArg (·.warnings) preserved
  have accept (fits : Fits 38 q) := StackDelivery.accepted origin run (publicCheck fits)
  have reject (outside : ¬ Fits 38 q) := explanation projection text e.span (operatorName o) n q held outside reads
  refine ⟨⟨n, ⟨t, run, valid, preserved⟩, held, canonical, classified, ?_, ?_⟩, ?_⟩
  · intro fits
    simpa only [warnings] using accept fits
  · intro outside
    obtain ⟨why, cached, allowed, diagnose⟩ := reject outside
    exact ⟨why, cached, allowed, warnings ▸ StackDelivery.refused origin run diagnose⟩
  · by_cases fits : Fits 38 q
    · exact ⟨_, (accept fits).1⟩
    · obtain ⟨why, _, _, diagnose⟩ := reject fits
      exact ⟨_, (StackDelivery.refused origin run diagnose).1⟩

private theorem reads_stored_output (library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (s t : Evaluation) (span : Span) (o : Operation) (a b n : Number)
    (valid : ValidSlots s.wide_slots)
    (reads : DecimalArithmetic.ArithmeticReadsOutput o a b)
    (returned : operate_binary s span (symbol o) (.Number a) (.Number b) = .ok (.Ok (.Number n), t)) :
    WideReads ∨ IsNarrow n := by
  let direct := BinaryArithmetic.direct o
  have token : symbol o = OperatorOperands.token direct := by cases o <;> rfl
  have selected : BinaryArithmetic.selected s direct := by cases o <;> trivial
  have operation : feelite.eval.numeric.arithmetic s.wide_slots span direct a b =
      feelite.eval.numeric.fixed_stored_operation s.wide_slots span (operatorName o) o a b := by
    cases o <;> simp [direct, BinaryArithmetic.direct, feelite.eval.numeric.arithmetic,
      feelite.eval.numeric.Arithmetic.text, operatorName, Std.bind_ok]
  rw [token, BinaryArithmetic.numbers s span direct a b selected, operation] at returned
  change Std.bind _ _ = .ok _ at returned
  obtain ⟨⟨result, slots⟩, storedResult, wrapped⟩ := NumberStorageProof.bind_returned returned
  cases result with
  | Err f =>
    simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at wrapped
    cases wrapped.1
  | Ok num =>
    have same := congrArg Prod.fst (Result.ok_injective wrapped)
    have eq : num = n := by cases same; rfl
    subst num
    have arithmetic : feelite.eval.numeric.fixed_stored_operation s.wide_slots span (operatorName o) o a b =
        Std.bind (DecimalArithmetic.arithmeticKernel o a b) (fun result => match result with
          | .Ok d => feelite.eval.numeric.store_exact s.wide_slots span (operatorName o) d
          | .Err _ => failedWithSlots s.wide_slots (feelite.eval.numeric.range_overflow span (operatorName o))) := by
      rw [BoundaryArithmeticProof.core_eq]
      simp only [BoundaryArithmeticProof.withKernel, DecimalArithmetic.arithmeticKernel,
        bind_tc_eq, Std.bind_assoc]
      rfl
    rw [arithmetic] at storedResult
    obtain ⟨kernel, computed, writeback⟩ := NumberStorageProof.bind_returned storedResult
    cases kernel with
    | Err err =>
      obtain ⟨_, _, impossible⟩ := NumberStorageProof.bind_returned writeback
      cases Result.ok_injective impossible
    | Ok d =>
      by_cases narrow : SelectsNarrow (toFixed d)
      · right
        have storage := BoundaryCommon.store_exact library.2 s.wide_slots span (operatorName o) d
          (library.1 (toFixed d))
        by_cases fits : Fits 76 (RestatementView.value (toFixed d))
        · obtain ⟨num, resultEq, classification, encoded, _, _, _⟩ :=
            (storage.1 fits valid (fun wide => (wide narrow).elim)).1 (.Ok n, slots) writeback
          have same : num = n := (core.result.Result.Ok.inj resultEq).symm
          subst num
          change n = RestatementView.encode (toFixed d, classification) at encoded
          simp [encoded, RestatementView.encode, narrow, IsNarrow]
        · have rejected := storage.2 fits
          have failed := rejected.symm.trans writeback
          obtain ⟨_, _, impossible⟩ := NumberStorageProof.bind_returned failed
          cases Result.ok_injective impossible
      · exact .inl (reads d computed narrow)

theorem delivered {poll : Poll} (calls : Calls) (text : PowerDiagnostics.Text)
    (projection : Projection) (s : Evaluation) (steps leftSteps : Usize) (o : Operation) (a b : Number)
    (e l r : Expr) (root : e.kind = .Binary (symbol o) l r)
    (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (admitted : poll s.context = .ok false)
    (charged : Usize.checked_sub steps 1#usize = some leftSteps) :
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    Delivered (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate.answer.observed poll s program steps)
      (do let program ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; evaluate_host_aware_from_state.observed poll s program steps)
      s e o a b := by
  intro library reads copies
  have content : ∀ n ∈ [a, b], IsNarrow n ∨ WideCopyValue := by
    intro n member
    rcases copies with wide | ⟨left, right⟩
    · exact .inr wide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact .inl left
      · exact .inl right
  have spelling : (symbol o).text = .ok (operatorName o) := by cases o <;> rfl
  let advance program := evaluate.answer.observed poll s program steps
  let publish program := evaluate_host_aware_from_state.observed poll s program steps
  let program := binaryProgram e.span (symbol o) (operatorName o) a b
  let q := combined o (value (stored a)) (value (stored b))
  let arithmeticReturns := DecimalArithmetic.ArithmeticReturns s.wide_slots o a b
  let constants := ∀ p, LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p →
    constantReturns p.constants.val 0 ∧ constantReturns p.constants.val 1
  let literals := RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b ∧ constants
  have spec := ExactOperators.binary calls projection text library s e.span o a b reads.symm
  have accepted (fit : Fits 76 q) (values : DecimalArithmetic.ArithmeticContent o a b)
      (valid : ValidSlots s.wide_slots) :
      Run (literals ∧ arithmeticReturns) (do let p ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; advance p)
        (fun (out, next) => ValidSlots next.wide_slots ∧ {next with wide_slots := s.wide_slots} = s ∧
          ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) q ∧ Canonical (stored n).1 ∧
            ((stored n).2 = .Ok () ↔ Fits 38 q)) ∧
      (DecimalArithmetic.ArithmeticReadsOutput o a b →
        (∀ r out, (do let p ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; advance p) = .ok r →
          (do let p ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; publish p) = .ok out → Published (.ok r) (.ok out) s e o q) ∧
        (literals ∧ arithmeticReturns → ∃ out, (do let p ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; publish p) = .ok out)) := by
    have checked := spec.1 fit valid values
    have lifted := run_with_literals e l r (symbol o) (operatorName o) a b root lhs rhs spelling
      content advance (returns := arithmeticReturns)
      (fun left right => (compute_copied poll s steps leftSteps e.span (symbol o) (operatorName o) a b admitted charged left right).symm ▸ checked)
    refine ⟨⟨?_, ?_⟩, fun outputReads => ?_⟩
    · intro out returned
      obtain ⟨n, raw, ⟨nextValid, preserved⟩, held, canonical, classified⟩ :=
        (lifted.1 out returned).1
      exact ⟨nextValid, preserved, n, raw, held, canonical, classified⟩
    · rintro ⟨⟨aReturns, bReturns, _⟩, arithmetic⟩
      exact lifted.2 ⟨aReturns, bReturns, arithmetic⟩
    · have published := run_with_literals e l r (symbol o) (operatorName o) a b root lhs rhs spelling
        content publish (returns := arithmeticReturns)
        (post := fun out => ∀ r, (do let p ← LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩; advance p) = .ok r →
          Published (.ok r) (.ok out) s e o q) (fun left right => by
          have finished := compute_copied poll s steps leftSteps e.span (symbol o) (operatorName o) a b admitted charged left right
          have lowered := run_lowered e l r (symbol o) (operatorName o) a b root lhs rhs spelling advance left right
          have observe (r : Outcome Value × Evaluation) (ran : advance program = .ok r) :
              Published (advance program) (publish program) s e o q ∧
                ∃ out, publish program = .ok out := by
            have fields := checked.1 r (finished.symm.trans ran)
            obtain ⟨n, num, ⟨validNext, preserved⟩, held, canonical, classified⟩ := fields.1
            obtain ⟨published, same, check⟩ := fields.2
            obtain ⟨result, next⟩ := r
            dsimp only at num same
            subst result
            have sameNumber : published = n := by cases same; rfl
            subst published
            have canRead := reads_stored_output library s next e.span o a b n valid outputReads
              (finished.symm.trans ran)
            exact published_number projection text poll s next steps e o a b n q validNext preserved
              ran held canonical classified canRead (check canRead.symm e.span (operatorName o)).1
          constructor
          · intro out delivered r raw
            have ran := lowered.symm.trans raw
            have claim := (observe r ran).1
            rw [ran, delivered] at claim
            exact claim
          · intro returns
            obtain ⟨r, ran⟩ := checked.2 returns
            exact (observe r (finished.trans ran)).2)
      refine ⟨fun r out raw output => published.1 out output r raw, ?_⟩
      rintro ⟨⟨aReturns, bReturns, _⟩, arithmetic⟩
      exact published.2 ⟨aReturns, bReturns, arithmetic⟩
  refine ⟨fun fits values valid => accepted fits values valid, ?_, ?_⟩
  · intro fitA fitB values valid
    apply accepted _ values valid
    cases o with
    | Add => exact DecimalStorage.add fitA fitB
    | Subtract => exact DecimalStorage.sub fitA fitB
    | Multiply => exact DecimalStorage.mul fitA fitB
  · intro outside
    have ran (left : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a)
        (right : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b) :=
      (compute_copied poll s steps leftSteps e.span (symbol o) (operatorName o) a b admitted charged left right).trans (spec.2 outside)
    constructor
    · apply run_with_literals e l r (symbol o) (operatorName o) a b root lhs rhs spelling content
      intro left right
      exact ⟨fun _ returned => Result.ok_injective (returned.symm.trans (ran left right)),
        fun _ => ⟨_, ran left right⟩⟩
    · apply run_with_literals e l r (symbol o) (operatorName o) a b root lhs rhs spelling content
      intro left right
      have report := StackDelivery.failed (ran left right)
      refine ⟨fun out returned => ?_, fun _ => ⟨_, report.1⟩⟩
      rwa [returned] at report

end
end Feelite.ExactStack
