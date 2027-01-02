import ProgramSum
import ProductReader
import RangeDiagnostic
import SumCost

namespace Feelite.AggregatePairProgram

open Aeneas Aeneas.Std BoundarySpec RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open PowerBudgetExtract (Polls)
open OutcomeCall.syntax.ast (Expr)
open OutcomeCall.syntax.names (NumericAggregate)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof (Inputs scaleOf Unset Viewed DefaultStorage)
open CallLowering (binaryArgs builtinName)
open LinearAggregateExtract.eval.linear (LinearProgram)
open SumCost (builtin pair)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)

abbrev Kernel := Program → feelite.number.Number → feelite.number.Number → Result (core.result.Result ExactDecimal FixedExactError)

noncomputable def sumKernel : Kernel := fun p a b =>
  SumDispatch.kernel (pair a b) .Exact (scaleOf p.environment)

noncomputable def productKernel : Kernel := fun _ a b => do
  let src ← ProductReader.operands (pair a b)
  StackExtract.feelite_decnum.fixed_exact.product.fixed_product ProductReader.reader ProductReader.copy src

def storeReturns (kernel : Kernel) (p : Program) (a b : feelite.number.Number) : Prop :=
  ∀ d, kernel p a b = .ok (.Ok d) →
    SelectsNarrow (toFixed d) ∨ SumBoundary.StorageReturns d

def content (kernel : Kernel) (p : Program) (a b : feelite.number.Number) : Prop :=
  ((¬ (IsNarrow a ∧ IsNarrow b)) → WideCopyValue) ∧
  (WideReads ∨ IsNarrow a ∧ IsNarrow b) ∧
  (∀ d, kernel p a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → StoreValue)

def resultReturns (kernel : Kernel) (p : Program) (a b : feelite.number.Number) : Prop :=
  RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b ∧ storeReturns kernel p a b

def Publishes (combine : ℚ → ℚ → ℚ) (p : Program) (i : Inputs p) (op : Str) (a b : feelite.number.Number)
    (accept : feelite.number.Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  let q := combine (toRational (stored a)) (toRational (stored b))
  (Fits 38 q → ∃ n, Holds (stored n) q ∧ (stored n).2 = .Ok () ∧ accept n) ∧
  (¬ Fits 38 q → ∃ d, ProgramProof.OutsideRange q d op i.source.source_id p.program.origin.span ∧ reject d)

def Observed (kind : NumericAggregate) (combine : ℚ → ℚ → ℚ) (kernel : Kernel) : Prop :=
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : feelite.number.Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    if x then out = .ok (.Err .Cancelled)
    else if y then Run (RestatementView.NumberCloneReturns a) out (· = .Err .Cancelled)
    else if z then
      Run (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b) out (· = .Err .Cancelled)
    else content kernel p a b →
      Run (resultReturns kernel p a b) out (fun reply =>
        Publishes combine p i (builtinName (builtin kind)) a b
          (fun n => reply = .Ok (.Value (.Number n)))
          (fun d => reply = .Ok (.NullWithError d)))

def ContextResult (kind : NumericAggregate) (combine : ℚ → ℚ → ℚ) (kernel : Kernel) : Prop :=
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : feelite.number.Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    if reply then out = .ok (.Err .Cancelled)
    else content kernel p a b →
      Run (resultReturns kernel p a b) out (fun r =>
        Publishes combine p i (builtinName (builtin kind)) a b
          (fun n => r = .Ok (.Value (.Number n)))
          (fun d => r = .Ok (.NullWithError d)))

def Basic (kind : NumericAggregate) (combine : ℚ → ℚ → ℚ) (kernel : Kernel) : Prop :=
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : feelite.number.Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    content kernel p a b →
    let returns := resultReturns kernel p a b
    Publishes combine p i (builtinName (builtin kind)) a b
      (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
        Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
      (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
        Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

end Feelite.AggregatePairProgram
