import RankEvaluation
import RankPair
import AggregateSum
import CProgramEntry
import NumberStorageProof
import MedianRank
import CallLowering
import AggregatePublic

namespace Feelite.RankSingle

open Aeneas Aeneas.Std RestatementView
open BoundarySpec (Span Classified)
open AggregateRestatement (toRational)
open OperandCall.value (Value)
open OutcomeCall.«syntax».names (Aggregate Builtin)
open PowerBudgetExtract.eval.state (Evaluation)
open feelite.number (Number)
open feelite.feelite_decnum (DecimalScale)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open CallLowering (unaryArgs binaryArgs builtinName BorrowedNone ClonedNone)
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open LinearAggregateExtract.eval.linear (LinearProgram)
open AggregatePublic (firstReply)
open SumCost (single OneFold)

noncomputable section

private abbrev returnedAs (run expected : Result α) : Prop :=
  ∀ r, run = .ok r → run = expected

private abbrev constantReturns (p : Program) (index : Nat) : Prop :=
  ∀ n, p.program.constants.val[index]? = some (.Number n) → RestatementView.NumberCloneReturns n

structure Ready : Prop where
  fold : OneFold
  filter : SumReader.Filter
  compare : NumberMagnitude.Contracts

def singleResult (kind : Aggregate) (a : Number) (v : Value) : Prop :=
  RankPublication.Contains v [a] ∧
    match kind with
    | .Numeric .Mode => ∃ c, v = .List c
    | _ => v = .Number a

noncomputable abbrev run (s : Evaluation) (kind : Aggregate) (span : Span) (op : Str) (a : Number) :=
  StackExtract.eval.eval_builtin_values s span (RankPair.builtin kind) op ⟨single a, 4#u8, none⟩

def Checks.ranked : Prop :=
  ProgramSum.Contracts → OneFold → SumReader.Filter →
  ∀ (kind : Aggregate), RankPair.Ready kind →
    ∀ (_scale : DecimalScale) span op a,
    (kind = .Numeric .Median → MedianPair.SelectionContracts) →
    (kind = .Numeric .Mode → WideReads) → (IsNarrow a ∨ WideReads) →
    (¬ IsNarrow a → WideCopyValue) →
    ∀ (s : Evaluation),
      Run (RestatementView.NumberCloneReturns a) (run s kind span op a)
        (fun (out, t) => t = s ∧ ∃ v, out = .Ok v ∧ singleResult kind a v)

def Checks.calculated : Prop :=
  ProgramSum.Contracts → Ready → MedianPair.SelectionContracts →
  ∀ (s : Evaluation) span op (a : Number),
    match a with
    | .Narrow _ => run s (.Numeric .Median) span op a = .ok (.Ok (.Number a), s)
    | .Wide p => WideReads → WideCopyValue →
        Run (RestatementView.CloneReturns p) (run s (.Numeric .Median) span op a)
          (· = (.Ok (.Number a), s))

def domainError (v : StoredValue) :=
  match v.2 with
  | .Ok _ => none
  | .Err d => some d

def Publishes (xs : List StoredValue) (v : Value) (op : Str) (p : Program) (i : Inputs p)
    (accept : Value → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  match xs.findSome? domainError with
  | none => accept v
  | some why =>
    ((∀ x ∈ xs, Classified x) →
      ∃ x ∈ xs, PublicClassificationSpecIndependent.Allowed (toRational x) (.Err why)) ∧
    ∃ d, RangeReport d op i.source.source_id p.program.origin.span why ∧ reject d

def Full (kind : Aggregate) (p : Program) (i : Inputs p)
    (op : Str) (a : Number) (av : StoredValue) (out : StackDelivery.Returned) : Prop :=
  (∃ r, out = .ok r) →
    ∃ v, singleResult kind a v ∧ Publishes [av] v op p i
      (fun y => returnedAs out (.ok (.Ok (.Value y))))
      (fun d => returnedAs out (.ok (.Ok (.NullWithError d))))

def Both (kind : Aggregate) (p : Program) (i : Inputs p)
    (op : Str) (a : Number) (av : StoredValue) : Prop :=
  ((∃ r, Program.evaluate p = .ok r) ∨ (∃ r, Program.evaluate_value p = .ok r)) →
    ∃ v, singleResult kind a v ∧ Publishes [av] v op p i
      (fun y => returnedAs (Program.evaluate p) (.ok (.Ok (.Value y))) ∧
        returnedAs (Program.evaluate_value p) (.ok (.Ok y)))
      (fun d => returnedAs (Program.evaluate p) (.ok (.Ok (.NullWithError d))) ∧
        returnedAs (Program.evaluate_value p) (.ok (.Err (.Diagnostic d))))

def ObservedWide (kind : Aggregate) : Prop :=
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l : Expr) (a : Number) (av : StoredValue) (polls : Polls) (x y : Bool),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (RankPair.builtin kind) (unaryArgs l) →
    l.kind = .Number a → stored a = av →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    if x then out = .ok (.Err .Cancelled)
    else if y then Run (constantReturns p 0) out (· = .Err .Cancelled)
    else
      (kind = .Numeric .Median → MedianPair.SelectionContracts) →
      (kind = .Numeric .Mode → WideReads) → (IsNarrow a ∨ WideReads) → (¬ IsNarrow a → WideCopyValue) →
      Full kind p i (builtinName (RankPair.builtin kind)) a av out ∧
        (constantReturns p 0 ∧ RestatementView.NumberCloneReturns a → ∃ r, out = .ok r)

def observedWide : Prop :=
  ProgramSum.Contracts → Ready → ObservedWide (.Numeric .Median)

def Checks.observed : Prop := observedWide

def rankObservedWide : Prop :=
  ProgramSum.Contracts → OneFold → SumReader.Filter → ∀ (kind : Aggregate), RankPair.Ready kind → ObservedWide kind

def Checks.rankObserved : Prop := rankObservedWide

def ContextResultWide (kind : Aggregate) : Prop :=
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l : Expr) (a : Number) (av : StoredValue),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (RankPair.builtin kind) (unaryArgs l) →
    l.kind = .Number a → stored a = av →  EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    if reply then out = .ok (.Err .Cancelled)
    else (kind = .Numeric .Median → MedianPair.SelectionContracts) →
      (kind = .Numeric .Mode → WideReads) → (IsNarrow a ∨ WideReads) → (¬ IsNarrow a → WideCopyValue) →
      Full kind p i (builtinName (RankPair.builtin kind)) a av out ∧
        (constantReturns p 0 ∧ RestatementView.NumberCloneReturns a → ∃ r, out = .ok r)

def contextWide : Prop :=
  ProgramSum.Contracts → Ready → ContextResultWide (.Numeric .Median)

def Checks.context : Prop := contextWide

def rankContextWide : Prop :=
  ProgramSum.Contracts → OneFold → SumReader.Filter → ∀ (kind : Aggregate), RankPair.Ready kind → ContextResultWide kind

def Checks.rankContext : Prop := rankContextWide

def BasicWide (kind : Aggregate) : Prop :=
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l : Expr) (a : Number) (av : StoredValue),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (RankPair.builtin kind) (unaryArgs l) →
    l.kind = .Number a → stored a = av →
    (kind = .Numeric .Median → MedianPair.SelectionContracts) →
    (kind = .Numeric .Mode → WideReads) → (IsNarrow a ∨ WideReads) → (¬ IsNarrow a → WideCopyValue) →
    Both kind p i (builtinName (RankPair.builtin kind)) a av ∧
      (constantReturns p 0 ∧ RestatementView.NumberCloneReturns a →
        (∃ r, Program.evaluate p = .ok r) ∧ (∃ r, Program.evaluate_value p = .ok r))

def basicWide : Prop :=
  ProgramSum.Contracts → Ready → BasicWide (.Numeric .Median)

def Checks.basic : Prop := basicWide

def rankBasicWide : Prop :=
  ProgramSum.Contracts → OneFold → SumReader.Filter → ∀ (kind : Aggregate), RankPair.Ready kind → BasicWide kind

def Checks.rankBasic : Prop := rankBasicWide

private theorem oneMode {a : Number} {out : List Number} (h : ModeRuns.Modes [a] out) : out = [a] := by
  have sub := (RankPublication.selected _ _ h).1
  obtain ⟨_, n, _, attains, reps⟩ := h
  obtain ⟨pos, q, len⟩ := attains (by simp)
  have freq : n = 1 := by
    by_cases eq : BoundarySpec.value (stored a) = q
    · simpa [ModeRuns.bucket, eq] using len.symm
    · simp [ModeRuns.bucket, eq] at len
      omega
  have first := reps (BoundarySpec.value (stored a))
  simp [freq, ModeRuns.bucket] at first
  have size := sub.length_le
  have member : a ∈ out := (List.mem_filter.mp (by rw [first]; simp)).1
  cases out with
  | nil => contradiction
  | cons x xs =>
    simp only [List.length_cons, List.length_nil] at size
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rw [List.mem_singleton.mp member]


theorem ranked : Checks.ranked := by
  intro c fold filter kind ready scale span op a med sortReads reads copy s
  have access : (∀ n ∈ [a], IsNarrow n) ∨ WideReads ∧ WideCopyValue := by
    by_cases narrow : IsNarrow a
    · left
      simpa only [List.mem_singleton, forall_eq] using narrow
    · exact .inr ⟨reads.resolve_left narrow, copy narrow⟩
  have selected := RankPair.select c filter kind ready s span op a [] (single a)
    rfl (show 1 ≤ ModeLayout.capacity by decide) (SumCost.oneBound span op a)
    (SumCost.oneCharge c.projection fold a reads) sortReads access
  refine ⟨?_, ?_⟩
  · intro r returned
    obtain ⟨v, xs, answer, eq⟩ := selected.1 r returned
    refine ⟨congrArg Prod.snd eq, v, congrArg Prod.fst eq, ?_⟩
    cases answer with
    | @extrema _ x best =>
      obtain ⟨before, after, cut, _⟩ := best
      have member : x ∈ [a] := by rw [cut]; simp
      have same := List.mem_singleton.mp member
      cases same
      exact ⟨rfl, rfl⟩
    | mode modes contains =>
      cases oneMode modes
      exact ⟨contains, _, rfl⟩
  · intro returns
    apply selected.2
    intro v xs answer n mem
    have same : n = a := by
      cases answer with
      | @extrema _ x best =>
        obtain ⟨before, after, cut, _⟩ := best
        have member : x ∈ [a] := by rw [cut]; simp
        exact (List.mem_singleton.mp mem).trans (List.mem_singleton.mp member)
      | mode modes _ => exact List.mem_singleton.mp (oneMode modes ▸ mem)
    subst n
    exact returns

private theorem medianPair (selection : MedianPair.SelectionContracts) (a : Number)
    (reads : IsNarrow a ∨ WideReads) :
    StackExtract.eval.builtin_aggregate.median_pair (single a) = .ok (a, none) := by
  have input : AggregateRestatement.NumericSlice (single a) [a] := rfl
  have access : WideReads ∨ ∀ n ∈ [a], IsNarrow n := by
    simpa only [List.mem_singleton, forall_eq] using reads.symm
  obtain ⟨_, high, low, h, l, _, run, selected, _, _, _, _, odd⟩ :=
    MedianPair.central selection (single a) [a] input (show 0 < 1 by decide) (by simp) access
  have none := odd.mpr (show 1 % 2 = 1 by decide)
  obtain ⟨_, _, _, _, _, found, _⟩ := selected
  have member := List.mem_singleton.mp (List.mem_of_getElem? found)
  change RootCall.eval.builtin_aggregate.median_pair (single a) = _
  rw [run, member, none]

theorem calculated : Checks.calculated := by
  intro c ready selection s span op a
  have result (reads : IsNarrow a ∨ WideReads)
      (copied : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a) :
      run s (.Numeric .Median) span op a = .ok (.Ok (.Number a), s) := by
    have computation : MeanDispatch.median s.wide_slots (single a) s.automatic_scale span op =
          .ok (.Ok (.Number a), s.wide_slots) := by
      have chosen := MeanDispatch.middle_selection s.wide_slots (single a) s.automatic_scale span op
      rw [ite_eq_right (show (single a).val.length ≠ 0 by simp [single])] at chosen
      rw [← chosen, RankDispatch.middle.2 _ _ _ _ _ _ (by simp [single])
        (medianPair selection a reads), copied]
      exact Std.bind_ok _ _
    have same : { s with wide_slots := s.wide_slots } = s := by cases s; rfl
    simpa only [same] using
      AggregateSum.compute_one RankDispatch.middle.1 c.dispatch ready.fold s span op a
        (.Ok (.Number a)) s.wide_slots reads computation
  cases a with
  | Narrow n => exact result (.inl trivial) (ExactStack.copy (.Narrow n))
  | Wide handle =>
    intro reads copy
    have cloned := ExactStack.copy (.Wide handle) copy
    have canReturn : RestatementView.CloneReturns handle := c.library.copyReturns handle
    obtain ⟨n, returned⟩ := cloned.2 canReturn
    rw [cloned.1 n returned] at returned
    have eq := result (.inr reads) returned
    exact ⟨fun _ observed => Result.ok_injective (observed.symm.trans eq), fun _ => ⟨_, eq⟩⟩

private theorem median_selected (c : ProgramSum.Contracts) (ready : Ready)
    (s : Evaluation) (span : Span) (op : Str) (a : Number)
    (selection : MedianPair.SelectionContracts) (reads : IsNarrow a ∨ WideReads)
    (copy : ¬ IsNarrow a → WideCopyValue) :
    Run (RestatementView.NumberCloneReturns a) (run s (.Numeric .Median) span op a)
      (fun (out, next) => next = s ∧ ∃ v, out = .Ok v ∧
        singleResult (.Numeric .Median) a v) := by
  have eq : run s (.Numeric .Median) span op a = .ok (.Ok (.Number a), s) := by
    have fact := calculated c ready selection s span op a
    cases a with
    | Narrow _ => exact fact
    | Wide handle =>
      obtain ⟨r, returned⟩ := (fact (reads.resolve_left (by simp [IsNarrow]))
        (copy (by simp [IsNarrow]))).2 (c.library.copyReturns handle)
      rw [(fact (reads.resolve_left (by simp [IsNarrow])) (copy (by simp [IsNarrow]))).1 r returned] at returned
      exact returned
  constructor
  · intro result ret
    cases Result.ok_injective (ret.symm.trans eq)
    exact ⟨rfl, _, rfl, rfl, rfl⟩
  · intro _
    exact ⟨_, eq⟩

abbrev Selects (kind : Aggregate) : Prop :=
  ∀ (s : Evaluation) span op a,
    (kind = .Numeric .Median → MedianPair.SelectionContracts) →
    RankPair.SortReads kind → (IsNarrow a ∨ WideReads) → (¬ IsNarrow a → WideCopyValue) →
    Run (RestatementView.NumberCloneReturns a) (run s kind span op a)
      (fun (out, t) => t = s ∧ ∃ v, out = .Ok v ∧ singleResult kind a v)

private theorem classified_single {a : Number} {why}
    (reason : ProgramProof.Explains [a] why) :
    (∀ x ∈ [stored a], Classified x) →
      ∃ x ∈ [stored a], PublicClassificationSpecIndependent.Allowed (toRational x) (.Err why) := by
  intro all
  obtain ⟨n, mem, domain⟩ := reason (by simpa using all)
  cases List.mem_singleton.mp mem
  refine ⟨stored a, by simp, ?_⟩
  unfold toRational
  rw [BoundaryFinalStatementTypes.storage_value_eq]
  exact domain

private theorem selection_contents {kind a v} (selected : singleResult kind a v) :
    RankPublication.Contains v [a] := selected.1

private theorem selectedFor {kind : Aggregate} (take : ProgramProof.SlotsTake)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    (c : ProgramSum.Contracts) (select : Selects kind) : ObservedWide kind := by
  intro p i ctx e l a av polls x y compiled shape lhs fields first second
  subst av
  dsimp only
  let fn := RankPair.builtin kind
  let op := builtinName fn
  obtain ⟨n, cost⟩ := units
  let s := start i ctx n
  have stopped (stop : (x || y) = true) :
      Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
    have body := AggregatePublic.observe_one borrowed cloned rangeClone asRef c.library p i ctx n
      e l fn a compiled shape lhs polls x y first second (.Ok .Null) s
      (fun hx hy => by simp [hx, hy] at stop)
    rw [ite_eq_left stop] at body
    exact AggregatePublic.cancelled (ProgramProof.program_take_of_slots take) cost body
  cases x with
  | true => exact stopped rfl
  | false =>
    cases y with
    | true =>
      have eq := stopped rfl
      exact ⟨fun _ ret => Result.ok_injective (ret.symm.trans eq), fun _ => ⟨_, eq⟩⟩
    | false =>
      intro median mode reads copy
      let selected := select s e.span op a median mode reads copy
      have copies : RestatementView.NumberCloneReturns a := by
        cases a with
        | Narrow _ => exact trivial
        | Wide handle => exact c.library.copyReturns handle
      obtain ⟨⟨reply, next⟩, ret⟩ := selected.2 copies
      obtain ⟨rfl, item, rfl, yes⟩ := selected.1 (reply, next) ret
      obtain ⟨_, origin⟩ := AggregateSum.one_origin borrowed cloned c.library p e l fn a compiled shape lhs
      have body := AggregatePublic.observe_one borrowed cloned rangeClone asRef c.library p i ctx n
        e l fn a compiled shape lhs polls false false first second (.Ok item) s (fun _ _ => ret)
      have itemReads (k : Number) (eq : item = .Number k) : IsNarrow k ∨ WideReads := by
        have := selection_contents yes
        rw [eq] at this
        change [a] = [k] at this
        cases (List.cons.inj this).1
        exact reads
      have full := RankEvaluation.delivered (ProgramProof.program_take_of_slots take) c p i ctx polls n cost s rfl op origin
        (fun v xs => singleResult kind a v ∧ xs = [a]) item [a] ⟨yes, rfl⟩
        (selection_contents yes) itemReads (by simpa only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] using body)
      obtain ⟨v, _, ⟨choice, rfl⟩, output⟩ := full
      unfold RankEvaluation.Published at output
      change (match [stored a].findSome? domainError with
        | none => _
        | some why => _) at output
      refine ⟨fun _ => ⟨v, choice, ?_⟩, fun _ => ?_⟩
      · unfold Publishes
        split at output
        · exact fun _ _ => output
        · obtain ⟨explains, d, fields, returned⟩ := output
          exact ⟨classified_single explains, d, fields, fun _ _ => returned⟩
      · split at output
        · exact ⟨_, output⟩
        · obtain ⟨_, _, _, returned⟩ := output
          exact ⟨_, returned⟩

private theorem contextFor {kind : Aggregate} (observed : ObservedWide kind) :
    ContextResultWide kind := by
  intro p i ctx reply e l a av compiled root lhs fields checked
  have out := observed p i ctx e l a av Polls.fixed reply reply compiled root lhs fields checked (fun _ => checked)
  rw [fixed_program] at out
  cases reply <;> exact out

private theorem basicFor {kind : Aggregate} (context : ContextResultWide kind) : BasicWide kind := by
  intro unset signal heap p i e l a av compiled root lhs fields median mode reads copy
  obtain ⟨ctx, made, _, check⟩ := fresh unset signal heap
  have full : Full kind p i (builtinName (RankPair.builtin kind)) a av (Program.evaluate p) ∧
      (constantReturns p 0 ∧ RestatementView.NumberCloneReturns a → ∃ r, Program.evaluate p = .ok r) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact context p i ctx false e l a av compiled root lhs fields check median mode reads copy
  refine ⟨?_, fun returns => ?_⟩
  · intro either
    have returned : ∃ r, Program.evaluate p = .ok r := by
      rcases either with full | ⟨r, value⟩
      · exact full
      · unfold Program.evaluate_value at value
        obtain ⟨r, returned, _⟩ := NumberStorageProof.bind_returned value
        exact ⟨r, returned⟩
    obtain ⟨r, returned⟩ := returned
    obtain ⟨v, correct, publication⟩ := full.1 ⟨r, returned⟩
    refine ⟨v, correct, ?_⟩
    unfold Publishes at publication ⊢
    split at publication
    · exact ⟨publication, fun _ _ => (value_only p).1 v (publication _ returned)⟩
    · obtain ⟨why, d, reports, err⟩ := publication
      exact ⟨why, d, reports, err, fun _ _ => (value_only p).2.1 d (err _ returned)⟩
  · obtain ⟨r, returned⟩ := full.2 returns
    refine ⟨⟨r, returned⟩, ?_⟩
    obtain ⟨v, _, publication⟩ := full.1 ⟨r, returned⟩
    unfold Publishes at publication
    split at publication
    · exact ⟨_, (value_only p).1 v (publication _ returned)⟩
    · obtain ⟨_, d, _, err⟩ := publication
      exact ⟨_, (value_only p).2.1 d (err _ returned)⟩

theorem observed (take : ProgramProof.SlotsTake)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro c ready
  apply selectedFor take borrowed cloned rangeClone asRef c
  intro s span op a selection _ reads copy
  exact median_selected c ready s span op a (selection rfl) reads copy

theorem context (take : ProgramProof.SlotsTake)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context :=
  fun c ready =>
    contextFor (observed take borrowed cloned rangeClone asRef c ready)

theorem basic (take : ProgramProof.SlotsTake)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic :=
  fun c ready =>
    basicFor (context take borrowed cloned rangeClone asRef c ready)

theorem rankObserved (take : ProgramProof.SlotsTake)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.rankObserved :=
  fun c fold filter kind ready =>
    selectedFor take borrowed cloned rangeClone asRef c
      (fun s span op a median mode reads copy => ranked c fold filter kind ready
        s.automatic_scale span op a median mode reads copy s)

theorem rankContext (take : ProgramProof.SlotsTake)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.rankContext :=
  fun c fold filter kind ready =>
    contextFor (rankObserved take borrowed cloned rangeClone asRef c fold filter kind ready)

theorem rankBasic (take : ProgramProof.SlotsTake)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.rankBasic :=
  fun c fold filter kind ready =>
    basicFor (rankContext take borrowed cloned rangeClone asRef c fold filter kind ready)

end
end Feelite.RankSingle

#print axioms Feelite.RankPublication.selected
#print axioms Feelite.RankPublication.validated
#print axioms Feelite.RankPair.calculated
#print axioms Feelite.RankEvaluation.observed
#print axioms Feelite.RankEvaluation.context
#print axioms Feelite.RankEvaluation.basic
#print axioms Feelite.RankSingle.calculated
#print axioms Feelite.RankSingle.observed
#print axioms Feelite.RankSingle.context
#print axioms Feelite.RankSingle.basic
#print axioms Feelite.RankSingle.ranked
#print axioms Feelite.RankSingle.rankObserved
#print axioms Feelite.RankSingle.rankContext
#print axioms Feelite.RankSingle.rankBasic
