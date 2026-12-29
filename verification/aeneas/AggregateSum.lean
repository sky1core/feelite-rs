import AggregatePublic
import SumCost

namespace Feelite.AggregateSum

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored WideReads IsNarrow)
open feelite.number (WideSlots)
open ProgramExtract
open program (Program)
open evaluation_context (CancellationSignal EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Polls)
open PowerDiagnostics (Text numeric)
open ExactOperators (Projection)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin NumericAggregate)
open OperandCall.value (Value)
open LinearAggregateExtract.eval.linear (LinearProgram)
open CallLowering
open SumDispatch (Calculation Dispatch)
open SumCost (builtin pair single Fold OneFold)

noncomputable section

structure DispatchContracts : Prop where
  text : Text
  backing : SumArguments.Backing
  transpose : SumDispatch.Transpose
  projection : Projection

theorem compute_pair {kind : NumericAggregate} {compute : Calculation}
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : Fold)
    (s : PowerBudgetExtract.eval.state.Evaluation) (span : Span)
    (op : Str) (a b : Number) (outcome : Outcome Value) (next : WideSlots)
    (readsA : IsNarrow a ∨ WideReads) (readsB : IsNarrow b ∨ WideReads)
    (answer : compute s.wide_slots (pair a b) s.automatic_scale span op = .ok (outcome, next)) :
    StackExtract.eval.eval_builtin_values s span (builtin kind) op ⟨pair a b, 4#u8, none⟩ =
      .ok (outcome, {s with wide_slots := next}) :=
  SumCost.computed dispatch c.text c.backing c.transpose s span op _ _ next
    (SumCost.bound span op a b) (by simp [pair]) (SumCost.charge c.projection fold a b readsA readsB) answer

theorem compute_one {kind : NumericAggregate} {compute : Calculation}
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : OneFold)
    (s : PowerBudgetExtract.eval.state.Evaluation) (span : Span)
    (op : Str) (a : Number) (outcome : Outcome Value) (next : WideSlots)
    (reads : IsNarrow a ∨ WideReads)
    (answer : compute s.wide_slots (single a) s.automatic_scale span op = .ok (outcome, next)) :
    StackExtract.eval.eval_builtin_values s span (builtin kind) op ⟨single a, 4#u8, none⟩ =
      .ok (outcome, {s with wide_slots := next}) :=
  SumCost.computed dispatch c.text c.backing c.transpose s span op _ _ next
    (SumCost.oneBound span op a) (by simp [single]) (SumCost.oneCharge c.projection fold a reads) answer

theorem pair_origin (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (lib : Library)
    (p : Program) (root left right : Expr) (fn : Builtin)
    (a b : Number)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b) :
    p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok (builtinName fn) := by
  have model := Result.ok_injective (compiled.symm.trans
    (lower_builtin_two borrowed cloned lib root left right fn a b shape lhs rhs))
  rw [model]
  exact ⟨rfl, rfl⟩

theorem one_origin (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (lib : Library)
    (p : Program) (root child : Expr) (fn : Builtin) (a : Number)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin fn (unaryArgs child))
    (arg : child.kind = .Number a) :
    p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok (builtinName fn) := by
  have model := Result.ok_injective (compiled.symm.trans
    (lower_builtin_one borrowed cloned lib root child fn a shape arg))
  rw [model]
  exact ⟨rfl, rfl⟩

abbrev Published (p : Program) (i : Inputs p) (op : Str) (q : ℚ)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  (Fits 38 q → ∃ n, Holds (stored n) q ∧ (stored n).2 = .Ok () ∧ accept n) ∧
  (¬ Fits 38 q → ∃ d, OutsideRange q d op i.source.source_id p.program.origin.span ∧ reject d)

abbrev result (compute : Calculation) (p : Program) (op : Str) (a b : Number) :=
  compute emptyWideSlots (pair a b) (scaleOf p.environment) p.program.origin.span op

def Delivers (compute : Calculation) (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  (∀ code msg slots, result compute p op a b = .ok (.Err (numeric p.program.origin.span op code msg), slots) →
    ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧ reject d) ∧
  (∀ n q slots, result compute p op a b = .ok (.Ok (.Number n), slots) → Holds (stored n) q →
    (WideReads ∨ IsNarrow n) →
    Published p i op q accept reject)

def Full (compute : Calculation) (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (out : StackDelivery.Returned) : Prop :=
  Delivers compute p i op a b (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (compute : Calculation) (p : Program) (i : Inputs p) (op : Str) (a b : Number) : Prop :=
  Delivers compute p i op a b
    (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
      Program.evaluate_value p = .ok (.Ok (.Number n)))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

theorem numeric_pair_observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : Fold)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root left right : Expr)
    (a b : Number) (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (third : x = false → y = false → polls 2#u32 ctx = .ok z)
    (reads : x = false → y = false → z = false →
      (IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads)) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    if x || y || z then out = .ok (.Err .Cancelled) else Full compute p i (builtinName (builtin kind)) a b out := by
  obtain ⟨units, cost⟩ := ProgramProof.units
  let s := start i ctx units
  let fn := builtin kind
  obtain ⟨span, origin⟩ := pair_origin borrowed cloned lib p root left right fn a b compiled shape lhs rhs
  let run := AggregatePublic.observe_two borrowed cloned rangeClone asRef lib p i ctx units root left right fn a b
    compiled shape lhs rhs polls x y z first second third
  split
  · rename_i stop
    have impossible (hx : x = false) (hy : y = false) (hz : z = false) : False := by
      simp [hx, hy, hz] at stop
    have stopped := run (.Ok .Null) s (fun hx hy hz => (impossible hx hy hz).elim)
    rw [ite_eq_left stop] at stopped
    exact AggregatePublic.cancelled take cost stopped
  · rename_i proceed
    have finish (outcome : Outcome Value) (slots : WideSlots)
        (answer : result compute p (builtinName (builtin kind)) a b = .ok (outcome, slots)) := by
      have computed : compute s.wide_slots (pair a b) s.automatic_scale root.span
          (builtinName (builtin kind)) = .ok (outcome, slots) := by
        simpa only [result, span, s, start, initial] using answer
      have evaluated := run outcome {s with wide_slots := slots} (fun hx hy hz =>
        let access := reads hx hy hz
        compute_pair dispatch c fold s root.span (builtinName (builtin kind)) a b
          outcome slots access.1 access.2 computed)
      rwa [ite_eq_right proceed] at evaluated
    constructor
    · intro code msg slots bad
      have out := AggregatePublic.semantic_stop take cost rfl (StackDelivery.failed (finish _ slots bad))
      exact ⟨_, Reports.of_borrowed rfl, rfl, out⟩
    · intro n q slots good held reads
      have output := AggregatePublic.publish_number take cost (finish _ slots good) rfl origin c.text c.projection held reads
      exact ⟨fun fit => ⟨n, held, output.1 fit⟩, output.2⟩

theorem numeric_pair_context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : Fold)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root left right : Expr)
    (a b : Number) (reply : Bool)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (poll : EvaluationContext.is_cancelled ctx = .ok reply)
    (reads : reply = false → (IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads)) :
    let out := Program.evaluate_with_context p none ctx
    if reply then out = .ok (.Err .Cancelled) else Full compute p i (builtinName (builtin kind)) a b out := by
  have run := numeric_pair_observed borrowed cloned rangeClone asRef lib take dispatch c fold p i ctx root left right a b
    Polls.fixed reply reply reply compiled shape lhs rhs poll (fun _ => poll) (fun _ _ => poll) (fun hr _ _ => reads hr)
  rw [fixed_program] at run
  cases reply <;> exact run

theorem numeric_pair_basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : Fold)
    (p : Program) (i : Inputs p) (root left right : Expr)
    (a b : Number)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (reads : (IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads))
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage) :
    Both compute p i (builtinName (builtin kind)) a b := by
  obtain ⟨ctx, made, _, poll⟩ := fresh unset view heap
  have full : Full compute p i (builtinName (builtin kind)) a b (Program.evaluate p) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact numeric_pair_context borrowed cloned rangeClone asRef lib take dispatch c fold p i ctx root left right a b
      false compiled shape lhs rhs poll (fun _ => reads)
  have project := value_only p
  refine ⟨?_, ?_⟩
  · intro code msg slots bad
    obtain ⟨d, fields, message, out⟩ := full.1 code msg slots bad
    exact ⟨d, fields, message, out, project.2.1 d out⟩
  · intro n q slots good held reads
    have result := full.2 n q slots good held reads
    refine ⟨?_, ?_⟩
    · intro fit
      obtain ⟨m, holds, allowed, yes⟩ := result.1 fit
      exact ⟨m, holds, allowed, yes, project.1 _ yes⟩
    · intro large
      obtain ⟨d, fields, no⟩ := result.2 large
      exact ⟨d, fields, no, project.2.1 d no⟩

theorem numeric_one_observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : OneFold)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root child : Expr)
    (a : Number) (polls : Polls) (x y : Bool) (v : Value)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (unaryArgs child))
    (arg : child.kind = .Number a)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (reads : x = false → y = false → IsNarrow a ∨ WideReads)
    {slots : WideSlots}
    (computed : compute emptyWideSlots (single a) (scaleOf p.environment) p.program.origin.span
      (builtinName (builtin kind)) = .ok (.Ok v, slots))
    (valid : OutcomeCall.eval.publication.validate v p.program.origin.span (builtinName (builtin kind)) = .ok (.Ok ())) :
    Program.evaluate_with_context.observed polls p none ctx =
      if x || y then .ok (.Err .Cancelled) else .ok (.Ok (.Value v)) := by
  obtain ⟨units, cost⟩ := ProgramProof.units
  let s := start i ctx units
  obtain ⟨span, origin⟩ := one_origin borrowed cloned lib p root child (builtin kind) a compiled shape arg
  rw [span] at computed
  have run := AggregatePublic.observe_one borrowed cloned rangeClone asRef lib p i ctx units root child (builtin kind)
    a compiled shape arg polls x y first second (.Ok v) {s with wide_slots := slots} (fun hx hy => compute_one dispatch c fold s root.span (builtinName (builtin kind))
      a (.Ok v) slots (reads hx hy) computed)
  split
  · rename_i h
    rw [ite_eq_left h] at run
    exact AggregatePublic.cancelled take cost run
  · rename_i h
    rw [ite_eq_right h] at run
    exact AggregatePublic.accepted take cost run rfl origin valid

theorem numeric_one_context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : OneFold)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root child : Expr)
    (a : Number) (reply : Bool) (v : Value)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (unaryArgs child))
    (arg : child.kind = .Number a)
    (poll : EvaluationContext.is_cancelled ctx = .ok reply)
    (reads : reply = false → IsNarrow a ∨ WideReads)
    {slots : WideSlots}
    (computed : compute emptyWideSlots (single a) (scaleOf p.environment) p.program.origin.span
      (builtinName (builtin kind)) = .ok (.Ok v, slots))
    (valid : OutcomeCall.eval.publication.validate v p.program.origin.span (builtinName (builtin kind)) = .ok (.Ok ())) :
    Program.evaluate_with_context p none ctx =
      if reply then .ok (.Err .Cancelled) else .ok (.Ok (.Value v)) := by
  have run := numeric_one_observed borrowed cloned rangeClone asRef lib take dispatch c fold p i ctx root child a
    Polls.fixed reply reply v compiled shape arg poll (fun _ => poll) (fun hr _ => reads hr) computed valid
  rw [fixed_program] at run
  cases reply <;> exact run

theorem numeric_one_basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : OneFold)
    (p : Program) (i : Inputs p) (root child : Expr)
    (a : Number) (v : Value)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (unaryArgs child))
    (arg : child.kind = .Number a)
    (reads : IsNarrow a ∨ WideReads)
    {slots : WideSlots}
    (computed : compute emptyWideSlots (single a) (scaleOf p.environment) p.program.origin.span
      (builtinName (builtin kind)) = .ok (.Ok v, slots))
    (valid : OutcomeCall.eval.publication.validate v p.program.origin.span (builtinName (builtin kind)) = .ok (.Ok ()))
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage) :
    Program.evaluate p = .ok (.Ok (.Value v)) ∧ Program.evaluate_value p = .ok (.Ok v) := by
  obtain ⟨ctx, made, _, poll⟩ := fresh unset view heap
  have full : Program.evaluate p = .ok (.Ok (.Value v)) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact numeric_one_context borrowed cloned rangeClone asRef lib take dispatch c fold p i ctx root child a false v
      compiled shape arg poll (fun _ => reads) computed valid
  exact ⟨full, (value_only p).1 _ full⟩

end
end Feelite.AggregateSum
