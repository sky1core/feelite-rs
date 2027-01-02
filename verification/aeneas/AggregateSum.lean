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
open AggregateRun (RefusesOne RefusesTwo OneSteps TwoSteps)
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
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b) :
    p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok (builtinName fn) := by
  have model := Result.ok_injective (compiled.symm.trans
    (lower_builtin_two borrowed cloned lib root left right fn a b shape lhs rhs))
  rw [model]
  exact ⟨rfl, rfl⟩

theorem one_origin (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (lib : Library)
    (p : Program) (root child : Expr) (fn : Builtin) (a : Number)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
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

def Guarded (refuses : feelite.eval.failure.EvaluationFailure → Prop)
    (entered : Prop) (source : Option (feelite.alloc.rcs.arc.Arc Str))
    (out : StackDelivery.Returned) (delivered : Prop) : Prop :=
  (refuses (.Runtime .Cancelled) ∧ out = .ok (.Err .Cancelled)) ∨
  (∃ d, refuses (.Failure d) ∧ out = .ok (.Err (.Diagnostic (mark source d)))) ∨ (entered ∧ delivered)

theorem Guarded.map {refuses entered source out α β}
    (value : Guarded refuses entered source out α) (f : entered → α → β) :
    Guarded refuses entered source out β :=
  value.elim Or.inl (fun tail => .inr (tail.imp_right (fun ⟨ready, delivered⟩ => ⟨ready, f ready delivered⟩)))

def WithSteps (p : Program) (enough : Usize → Prop) (premises : Prop) : Prop :=
  ∀ limits, limitsOf p.environment = .ok limits → enough limits.steps → premises

private theorem cancelled_one (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (lib : Library) (take : ProgramTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : ProgramExtract.environment.EvaluationLimits)
    (config : limitsOf p.environment = .ok limits)
    (root child : Expr) (fn : Builtin) (a : Number) (polls : Polls)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (unaryArgs child)) (arg : child.kind = .Number a)
    (refusal : RefusesOne polls (start i ctx limits) limits.steps root child fn a (.Runtime .Cancelled)) :
    Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
  have lowered := lower_builtin_one borrowed cloned lib root child fn a shape arg
  have model := Result.ok_injective (compiled.symm.trans lowered)
  exact AggregatePublic.cancelled take config (model ▸ AggregateRun.refuse_one lib polls (start i ctx limits)
    limits.steps root child fn a _ refusal)

private theorem cancelled_two (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (lib : Library) (take : ProgramTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : ProgramExtract.environment.EvaluationLimits)
    (config : limitsOf p.environment = .ok limits)
    (root left right : Expr) (fn : Builtin) (a b : Number) (polls : Polls)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (refusal : RefusesTwo polls (start i ctx limits) limits.steps root left right fn a b (.Runtime .Cancelled)) :
    Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
  have lowered := lower_builtin_two borrowed cloned lib root left right fn a b shape lhs rhs
  have model := Result.ok_injective (compiled.symm.trans lowered)
  exact AggregatePublic.cancelled take config (model ▸ AggregateRun.refuse_two lib polls (start i ctx limits)
    limits.steps root left right fn a b _ refusal)

theorem numeric_pair_observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : Fold)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root left right : Expr)
    (a b : Number) (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (third : x = false → y = false → polls 2#u32 ctx = .ok z)
    (reads : x = false → y = false → z = false →
      WithSteps p TwoSteps ((IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads))) :
    ∃ limits, limitsOf p.environment = .ok limits ∧
      let out := Program.evaluate_with_context.observed polls p none ctx
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps root left right (builtin kind) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps)
        i.source.source_id out (x = false ∧ y = false ∧ z = false ∧
          Full compute p i (builtinName (builtin kind)) a b out) := by
  obtain ⟨limits, config⟩ := limits_available p.environment
  let s := start i ctx limits
  let fn := builtin kind
  refine ⟨limits, config, ?_⟩
  have probes := AggregateRun.observe_two_guards c.text polls s limits.steps root left right fn a b x y z
    first second third
  rcases probes with cancelled | ⟨d, limited⟩ | ⟨hx, hy, hz, afterLeft, afterRight, afterCall, payL, payR, payC⟩
  · exact .inl ⟨cancelled, cancelled_two borrowed cloned lib take p i ctx limits config
      root left right fn a b polls compiled shape lhs rhs cancelled⟩
  · exact .inr (.inl ⟨d, limited, AggregatePublic.refused_two borrowed cloned lib take p i ctx limits config
      root left right fn a b polls compiled shape lhs rhs d limited⟩)
  · refine .inr (.inr ⟨AggregateRun.enters_two first second third hx hy hz ⟨afterLeft, afterRight, afterCall, payL, payR, payC⟩, hx, hy, hz, ?_⟩)
    obtain ⟨span, origin⟩ := pair_origin borrowed cloned lib p root left right fn a b compiled shape lhs rhs
    have finish (outcome : Outcome Value) (slots : WideSlots)
        (answer : result compute p (builtinName fn) a b = .ok (outcome, slots)) := by
      have computed : compute s.wide_slots (pair a b) s.automatic_scale root.span
          (builtinName fn) = .ok (outcome, slots) := by
        simpa only [result, span, s, start, initial] using answer
      have evaluated := AggregatePublic.observe_two borrowed cloned rangeClone asRef lib p i ctx limits
        root left right fn a b afterLeft afterRight afterCall payL payR payC compiled shape lhs rhs polls x y z first second third
        outcome {s with wide_slots := slots} (fun hx hy hz =>
          let access := reads hx hy hz limits config ⟨afterLeft, afterRight, afterCall, payL, payR, payC⟩
          compute_pair dispatch c fold s root.span (builtinName fn) a b outcome slots access.1 access.2 computed)
      simpa only [hx, hy, hz, Bool.false_or, Bool.false_eq_true, ↓reduceIte] using evaluated
    constructor
    · intro code msg slots bad
      have out := AggregatePublic.semantic_stop take config rfl (StackDelivery.failed (finish _ slots bad))
      exact ⟨_, Reports.of_borrowed rfl, rfl, out⟩
    · intro n q slots good held reads
      have output := AggregatePublic.publish_number take config (finish _ slots good) rfl origin c.text c.projection held reads
      exact ⟨fun fit => ⟨n, held, output.1 fit⟩, output.2⟩

theorem numeric_pair_context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : Fold)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root left right : Expr)
    (a b : Number) (reply : Bool)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (poll : EvaluationContext.is_cancelled ctx = .ok reply)
    (reads : reply = false → WithSteps p TwoSteps ((IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads))) :
    ∃ limits, limitsOf p.environment = .ok limits ∧
      let out := Program.evaluate_with_context p none ctx
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps root left right (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out (reply = false ∧ Full compute p i (builtinName (builtin kind)) a b out) := by
  have run := numeric_pair_observed borrowed cloned rangeClone asRef lib take dispatch c fold p i ctx root left right a b
    Polls.fixed reply reply reply compiled shape lhs rhs poll (fun _ => poll) (fun _ _ => poll) (fun hr _ _ => reads hr)
  obtain ⟨limits, config, result⟩ := run
  rw [fixed_program] at result
  refine ⟨limits, config, ?_⟩
  rcases result with cancelled | limited | ⟨entered, active, _, _, full⟩
  · exact .inl cancelled
  · exact .inr (.inl limited)
  · exact .inr (.inr ⟨entered, active, full⟩)

theorem numeric_pair_basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : Fold)
    (p : Program) (i : Inputs p) (root left right : Expr)
    (a b : Number)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (reads : WithSteps p TwoSteps ((IsNarrow a ∨ WideReads) ∧ (IsNarrow b ∨ WideReads)))
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage) :
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps root left right (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p) (Both compute p i (builtinName (builtin kind)) a b) := by
  obtain ⟨ctx, made, _, poll⟩ := fresh unset view heap
  obtain ⟨limits, config, evaluated⟩ := numeric_pair_context borrowed cloned rangeClone asRef lib take dispatch c fold
    p i ctx root left right a b false compiled shape lhs rhs poll (fun _ => reads)
  have h : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, made, Std.bind_ok]
  rw [← h] at evaluated
  refine ⟨ctx, limits, made, config, value_only p, ?_⟩
  rcases evaluated with cancelled | limited | ⟨entered, _, full⟩
  · exact .inl cancelled
  · exact .inr (.inl limited)
  refine .inr (.inr ⟨entered, ?_⟩)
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
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (unaryArgs child))
    (arg : child.kind = .Number a)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (reads : x = false → y = false → WithSteps p OneSteps (IsNarrow a ∨ WideReads))
    {slots : WideSlots}
    (computed : WithSteps p OneSteps (compute emptyWideSlots (single a) (scaleOf p.environment) p.program.origin.span
      (builtinName (builtin kind)) = .ok (.Ok v, slots)))
    (valid : WithSteps p OneSteps (OutcomeCall.eval.publication.validate v p.program.origin.span (builtinName (builtin kind)) = .ok (.Ok ()))) :
    ∃ limits, limitsOf p.environment = .ok limits ∧
      let out := Program.evaluate_with_context.observed polls p none ctx
      Guarded (RefusesOne polls (start i ctx limits) limits.steps root child (builtin kind) a)
        (AggregateRun.EntersOne polls (start i ctx limits) limits.steps)
        i.source.source_id out (out = .ok (.Ok (.Value v))) := by
  obtain ⟨limits, config⟩ := limits_available p.environment
  let s := start i ctx limits
  let fn := builtin kind
  refine ⟨limits, config, ?_⟩
  have checks := AggregateRun.observe_one_guards c.text polls s limits.steps root child fn a x y first second
  rcases checks with cancelled | ⟨d, limited⟩ | ⟨hx, hy, afterLoad, afterCall, paidLoad, paidCall⟩
  · exact .inl ⟨cancelled, cancelled_one borrowed cloned lib take p i ctx limits config root child fn a polls
      compiled shape arg cancelled⟩
  · exact .inr (.inl ⟨d, limited, AggregatePublic.refused_one borrowed cloned lib take p i ctx limits config
      root child fn a polls compiled shape arg d limited⟩)
  · obtain ⟨span, origin⟩ := one_origin borrowed cloned lib p root child fn a compiled shape arg
    have paid : OneSteps limits.steps := ⟨afterLoad, afterCall, paidLoad, paidCall⟩
    have calculation := computed limits config paid
    rw [span] at calculation
    have run := AggregatePublic.observe_one borrowed cloned rangeClone asRef lib p i ctx limits root child fn a
      afterLoad afterCall paidLoad paidCall compiled shape arg polls x y first second (.Ok v)
      {s with wide_slots := slots} (fun hx hy => compute_one dispatch c fold s root.span (builtinName fn)
        a (.Ok v) slots (reads hx hy limits config ⟨afterLoad, afterCall, paidLoad, paidCall⟩) calculation)
    simp only [hx, hy, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
    exact .inr (.inr ⟨AggregateRun.enters_one first second hx hy ⟨afterLoad, afterCall, paidLoad, paidCall⟩,
      AggregatePublic.accepted take config run rfl origin (valid limits config paid)⟩)

theorem numeric_one_context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : OneFold)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root child : Expr)
    (a : Number) (reply : Bool) (v : Value)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (unaryArgs child))
    (arg : child.kind = .Number a)
    (poll : EvaluationContext.is_cancelled ctx = .ok reply)
    (reads : reply = false → WithSteps p OneSteps (IsNarrow a ∨ WideReads))
    {slots : WideSlots}
    (computed : WithSteps p OneSteps (compute emptyWideSlots (single a) (scaleOf p.environment) p.program.origin.span
      (builtinName (builtin kind)) = .ok (.Ok v, slots)))
    (valid : WithSteps p OneSteps (OutcomeCall.eval.publication.validate v p.program.origin.span (builtinName (builtin kind)) = .ok (.Ok ()))) :
    ∃ limits, limitsOf p.environment = .ok limits ∧
      let out := Program.evaluate_with_context p none ctx
      Guarded (RefusesOne Polls.fixed (start i ctx limits) limits.steps root child (builtin kind) a)
        (AggregateRun.EntersOne Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out (out = .ok (.Ok (.Value v))) := by
  have run := numeric_one_observed borrowed cloned rangeClone asRef lib take dispatch c fold p i ctx root child a
    Polls.fixed reply reply v compiled shape arg poll (fun _ => poll) (fun hr _ => reads hr) computed valid
  simpa only [fixed_program] using run

theorem numeric_one_basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) {kind : NumericAggregate} {compute : Calculation}
    (lib : Library)
    (take : ProgramTake)
    (dispatch : Dispatch kind compute) (c : DispatchContracts) (fold : OneFold)
    (p : Program) (i : Inputs p) (root child : Expr)
    (a : Number) (v : Value)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (builtin kind) (unaryArgs child))
    (arg : child.kind = .Number a)
    (reads : WithSteps p OneSteps (IsNarrow a ∨ WideReads))
    {slots : WideSlots}
    (computed : WithSteps p OneSteps (compute emptyWideSlots (single a) (scaleOf p.environment) p.program.origin.span
      (builtinName (builtin kind)) = .ok (.Ok v, slots)))
    (valid : WithSteps p OneSteps (OutcomeCall.eval.publication.validate v p.program.origin.span (builtinName (builtin kind)) = .ok (.Ok ())))
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage) :
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesOne Polls.fixed (start i ctx limits) limits.steps root child (builtin kind) a)
        (AggregateRun.EntersOne Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (Program.evaluate p = .ok (.Ok (.Value v)) ∧ Program.evaluate_value p = .ok (.Ok v)) := by
  obtain ⟨ctx, made, _, poll⟩ := fresh unset view heap
  obtain ⟨limits, config, evaluated⟩ := numeric_one_context borrowed cloned rangeClone asRef lib take dispatch c fold
    p i ctx root child a false v compiled shape arg poll (fun _ => reads) computed valid
  have h : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, made, Std.bind_ok]
  rw [← h] at evaluated
  refine ⟨ctx, limits, made, config, value_only p, ?_⟩
  rcases evaluated with cancelled | limited | ⟨entered, full⟩
  · exact .inl cancelled
  · exact .inr (.inl limited)
  · exact .inr (.inr ⟨entered, full, (value_only p).1 _ full⟩)

end
end Feelite.AggregateSum
