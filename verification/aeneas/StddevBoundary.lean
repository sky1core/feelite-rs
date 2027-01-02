import PublicClassificationPremises
import StddevDispatch

import SumFinish

import VariancePlan

import AggregateArithmetic

import ExpLogShared

import OrderedTraversal

namespace Feelite.StddevBoundary

open Aeneas Aeneas.Std

open BoundarySpec (Number Span Outcome Holds value failed Classified)
open RestatementView (Run ValidSlots WideReads IsNarrow SelectsNarrow StoreValue)
open feelite.number (WideSlots)
open DecimalRootCaller (PublicationReturns)

open OperandCall.value (Value)

open PowerDiagnostics (Text overflow range_error)

open DivisionSpec (FixedExactDecimal exactValue)

open SampleVarianceMomentSpec (variance)

open SampleRatioCompose (Divisor)

open DecimalStorage (Fits)

open StackExtract.eval.builtin_aggregate (evaluate stddev)

open RootCall.eval.builtin_aggregate.variance (VarianceNumerator)

open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)

open SumReader (Numbers Filter raw Filtered reader)

open SumDispatch (adapter)
open private linked_items from StddevDispatch

open feelite.feelite_decnum (DecimalScale)

noncomputable section

structure Contracts : Prop where
  arithmetic : SampleRatioLeaves.Arithmetic
  mac : feelite_decnum.MulCarryContract
  combine : VarianceWords.Combine combine_ordered
  library : VariancePlan.Library
  digits : (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)

def Stored (span : Span) (op : Str) (q : FixedExactDecimal) (out : Outcome Value) : Prop :=
  (Fits 76 (exactValue q) → ∃ n, out = .Ok (.Number n) ∧ (RestatementView.stored n).1 = SumLink.fixed q ∧ Holds (RestatementView.stored n) (exactValue q)) ∧
  (¬ Fits 76 (exactValue q) → out = .Err (overflow span op))

def Returned (span : Span) (op : Str) (r : RootOutcome.Outcome) (out : Outcome Value) : Prop :=
  match r with
  | .Ok v => Stored span op v out
  | .Err .CoefficientOverflow => out = .Err (overflow span op)

def Computed (s : DecimalScale) (span : Span) (op : Str) (xs : List Number) (out : Outcome Value) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ (a : ℚ) / b * ((10 : ℚ) ^ (-(s.val : ℤ))) ^ 2 = variance (xs.map (fun n => SumLink.decimal (RestatementView.stored n).1)) ∧
    ∃ r, SampleRatioCompose.rangeCorrect a b (-(s.val : ℤ)) r ∧
      Returned span op r out

def ResultOf.stored : Prop :=
  Text → ∀ slots (v : VarianceNumerator) (n : Divisor) (scale : DecimalScale)
    (span : Span) (op : Str) (r : RootOutcome.Outcome), ValidSlots slots →
    feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice n v.exponent scale = .ok r →
    let run := stddev slots v n scale op span
    match r with
    | .Err .CoefficientOverflow => run = .ok (.Err (overflow span op), slots)
    | .Ok y =>
      (¬ Fits 76 (exactValue y) → run = .ok (.Err (overflow span op), slots)) ∧
      (Fits 76 (exactValue y) →
        (¬ SelectsNarrow (SumLink.fixed y) → StoreValue) →
        Run (PublicationReturns slots (SumLink.fixed y)) run
          (fun (out, next) => ValidSlots next ∧
            ((SelectsNarrow (SumLink.fixed y) ∨ StoreValue) → Returned span op r out)))

def Checks.stored : Prop :=
  (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → ResultOf.stored

theorem stored : Checks.stored := by
  intro digits text slots v n scale span op r valid returned
  have words : alloc.vec.Vec.deref v.words = v.words.slice := by
    apply Slice.ext
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  simp only [stddev, StackExtract.eval.builtin_aggregate.variance.VarianceNumerator.coefficient_words,
    StackExtract.eval.builtin_aggregate.variance.VarianceNumerator.exponent,
    VarianceNumerator.coefficient_words, VarianceNumerator.impl.exponent, words,
    SumLink.sample, returned, Std.bind_ok]
  cases r with
  | Err error =>
    cases error
    simp only [core.result.Result.map_err,
      stddev.closure.Insts.CoreOpsFunctionFnOnceTupleFixedSqrtErrorEvaluationFailure,
      stddev.closure.Insts.CoreOpsFunctionFnOnceTupleFixedSqrtErrorEvaluationFailure.call_once,
      range_error text, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
  | Ok d =>
    let f := SumLink.fixed d
    have val : PublicClassificationSpec.valueOf f = exactValue d := by rw [← SumBoundary.number_value]; rfl
    have lib : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf f)) :=
      ⟨digits.classification.contracts, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩
    obtain ⟨yes, no⟩ := DecimalRootCaller.build f lib
    simp only [core.result.Result.map_err, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    constructor
    · intro outside
      unfold RootCall.eval.numeric.store
      rw [no (by rwa [val]), Std.bind_ok]
      simp only [range_error text, Std.bind_ok, core.result.Result.map, Std.uncurry_apply_pair]
    · intro fit content
      have fits : Fits 76 (PublicClassificationSpec.valueOf f) := by rwa [val]
      have run := DecimalRootCaller.storage_run slots span op f valid lib fits content
      have mapped := NumberStorageProof.run_map run
        (f := fun (out, next) => (((match out with
          | .Ok n => .Ok (.Number n)
          | .Err failure => .Err failure) : Outcome Value), next))
        (out := fun (out, next) => ValidSlots next ∧
          ((SelectsNarrow f ∨ StoreValue) → Returned span op (.Ok d) out))
        (by
          rintro ⟨out, next⟩ ⟨valid', _, holds⟩
          refine ⟨valid', fun content' => ?_⟩
          obtain ⟨n, rfl, read, classified⟩ := holds content'
          exact ⟨fun _ => ⟨n, rfl, read, ⟨by rw [value, read, val], classified.1⟩⟩,
            fun reject => (reject fit).elim⟩)
      convert mapped using 2
      funext ⟨out, next⟩
      cases out <;> simp only [Std.uncurry_apply_pair, core.result.Result.map, Std.bind_ok,
        StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue,
        StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once,
        StackExtract.value.Value.Number.constructor, bind_tc_ok]

def ReportAt (s : DecimalScale) (xs : List Number) (r : RootOutcome.Outcome) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ (a : ℚ) / b * ((10 : ℚ) ^ (-(s.val : ℤ))) ^ 2 =
    variance (xs.map (fun n => SumLink.decimal (RestatementView.stored n).1)) ∧
    SampleRatioCompose.rangeCorrect a b (-(s.val : ℤ)) r

def ResultReturns (returns : feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal → Prop)
    (report : Result RootOutcome.Outcome) : Prop :=
  ∀ y, report = .ok (.Ok y) → Fits 76 (exactValue y) → returns (SumLink.fixed y)

def ResultStorageContent (report : Result RootOutcome.Outcome) : Prop :=
  StoreValue ∨ ∀ y, report = .ok (.Ok y) → Fits 76 (exactValue y) → SelectsNarrow (SumLink.fixed y)

def ResultContent (xs : List Number) (report : Result RootOutcome.Outcome) : Prop :=
  (WideReads ∨ ∀ n ∈ xs, IsNarrow n) ∧ ResultStorageContent report

def ResultOf.calculated : Prop :=
  Text → ∀ slots (n : Usize) (src : Filtered) (xs : List Number) (s : DecimalScale) (span : Span) (op : Str),
    AggregateTerms.Reads (SumLink.source (reader adapter)) src (xs.map SumLink.number) →
    n.val = xs.length → s.val ≤ 38 → 2 ≤ xs.length →
    (∀ x ∈ raw xs, Fits 76 (exactValue x)) →
    ValidSlots slots → (WideReads ∨ ∀ n ∈ xs, IsNarrow n) →
    let report := StddevDispatch.sampleReport n src s
    ResultStorageContent report →
    Run (ResultReturns (PublicationReturns slots) report) (StddevDispatch.sample slots n src s span op)
      (fun (out, next) => ValidSlots next ∧ (ResultStorageContent report → Computed s span op xs out))

def Checks.calculated : Prop :=
  Contracts → ResultOf.calculated

private theorem checked_sample (lib : Contracts) (n : Usize) (src : Filtered)
    (xs : List Number) (s : DecimalScale)
    (observed : AggregateTerms.Reads (SumLink.source (reader adapter)) src (xs.map SumLink.number))
    (len : n.val = xs.length) (hs : s.val ≤ 38) (two : 2 ≤ xs.length)
    (valid : ∀ x ∈ raw xs, Fits 76 (exactValue x)) (reads : WideReads ∨ ∀ n ∈ xs, IsNarrow n) :
    ∃ (v : VarianceNumerator) (d : Divisor) (r : RootOutcome.Outcome),
      StddevDispatch.sampleReport n src s = .ok r ∧
      feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice d v.exponent s = .ok r ∧
      ReportAt s xs r ∧
      ∀ slots span op, StddevDispatch.sample slots n src s span op = stddev slots v d s op span := by
  rw [show xs.map SumLink.number = xs from List.map_id xs] at observed
  obtain ⟨p, d, build, ready⟩ := VariancePlan.prepared lib.library lib.arithmetic
    observed n len two valid (Or.comm.mp reads)
  obtain ⟨v, run, encoded⟩ :=
    VarianceCaller.encoded lib.arithmetic lib.mac lib.combine lib.library.iter valid ready
  obtain ⟨pos, ratio, r, returned, correct⟩ := DecimalVariance.sample lib.arithmetic encoded s hs
  refine ⟨v, p.denominator, r, ?_, returned, ⟨_, _, pos, ratio, correct⟩, ?_⟩
  · simp only [StddevDispatch.sampleReport, StackExtract.eval.builtin_aggregate.variance.Plan.prepare,
      StackExtract.eval.builtin_aggregate.variance.Plan.calculate, SumLink.plan, build, run, Std.bind_ok,
      Std.uncurry_apply_pair, returned]
  · intro slots span op
    simp only [StddevDispatch.sample, StackExtract.eval.builtin_aggregate.variance.Plan.prepare,
      StackExtract.eval.builtin_aggregate.variance.Plan.calculate, SumLink.plan, build, run, Std.bind_tc_ok]

theorem calculated : Checks.calculated := by
  intro lib text slots n src xs s span op observed len hs two valid validSlots reads
  obtain ⟨v, d, r, report, returned, ⟨_, _, pos, ratio, correct⟩, eval⟩ :=
    checked_sample lib n src xs s observed len hs two valid reads
  dsimp only
  rw [report, eval slots span op]
  intro content
  have checked := stored lib.digits text slots v d s span op r validSlots returned
  cases r with
  | Err error =>
    cases error
    rw [checked]
    refine ⟨?_, fun _ => ⟨_, rfl⟩⟩
    intro out h
    cases Result.ok_injective h
    exact ⟨validSlots, fun _ => ⟨_, _, pos, ratio, _, correct, rfl⟩⟩
  | Ok y =>
    by_cases fit : Fits 76 (exactValue y)
    · have storage := checked.2 fit (fun notNarrow =>
        content.resolve_right (fun narrow => notNarrow (narrow y rfl fit)))
      exact ⟨fun out returned => by
        obtain ⟨valid', result⟩ := storage.1 out returned
        refine ⟨valid', fun _ => ⟨_, _, pos, ratio, _, correct, result ?_⟩⟩
        exact content.elim Or.inr (fun narrow => Or.inl (narrow y rfl fit)),
        fun returns => storage.2 (returns y rfl fit)⟩
    · rw [checked.1 fit]
      refine ⟨?_, fun _ => ⟨_, rfl⟩⟩
      intro out h
      cases Result.ok_injective h
      exact ⟨validSlots, fun _ => ⟨_, _, pos, ratio, _, correct, fun good => (fit good).elim, fun _ => rfl⟩⟩

def Answer (s : DecimalScale) (span : Span) (op : Str) (xs : List Number) (out : Outcome Value) : Prop :=
  if xs.length < 2 then out = .Ok .Null else Computed s span op xs out

theorem input_sample (lib : Contracts) (filter : Filter)
    (input : Slice Value) (xs : List Number) (s : DecimalScale)
    (nums : Numbers input xs) (hs : s.val ≤ 38) (many : 2 ≤ xs.length)
    (valid : ∀ n ∈ xs, Fits 76 (value (RestatementView.stored n)))
    (reads : WideReads ∨ ∀ n ∈ xs, IsNarrow n) :
    ∃ (v : VarianceNumerator) (d : Divisor) (r : RootOutcome.Outcome),
      StddevDispatch.inputReport input s = .ok r ∧
      feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice d v.exponent s = .ok r ∧
      ReportAt s xs r ∧
      ∀ slots span op, StddevDispatch.compute slots input s span op = stddev slots v d s op span := by
  have len : input.val.length = xs.length := by rw [nums, List.length_map]
  obtain ⟨src, it, made, started, items⟩ := SumReader.read filter input xs nums
  have read : AggregateTerms.Reads (SumLink.source (reader adapter)) src (xs.map SumLink.number) :=
    ⟨it, started, linked_items it xs items⟩
  have fit : ∀ x ∈ raw xs, Fits 76 (exactValue x) := by
    intro x member
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp member
    change Fits 76 (exactValue (SumLink.decimal (RestatementView.stored n).1))
    rw [SumBoundary.number_value]
    exact valid n hn
  obtain ⟨v, d, r, report, returned, observed, run⟩ :=
    checked_sample lib input.len src xs s read (by rw [Slice.len_val, Slice.length, len])
      hs many fit reads
  refine ⟨v, d, r, ?_, returned, observed, ?_⟩
  · simpa only [StddevDispatch.inputReport, core.slice.Slice.iter, made, Std.bind_ok] using report
  · intro slots span op
    have enough : ¬ input.val.length < 2 := by omega
    simpa only [StddevDispatch.compute, ite_eq_right enough, core.slice.Slice.iter, made, Std.bind_ok]
      using run slots span op

open PowerBudgetExtract.eval.state (Evaluation)

def Evaluated (state : Evaluation) (inputs : Slice Value) (span : Span) (op : Str)
    (xs : List Number) (run : Result (Outcome Value × Evaluation)) : Prop :=
  let report := StddevDispatch.inputReport inputs state.automatic_scale
  (xs.length < 2 → run = .ok (.Ok .Null, state)) ∧
  (2 ≤ xs.length → (WideReads ∨ ∀ n ∈ xs, IsNarrow n) →
    ResultStorageContent report →
    Run (ResultReturns (PublicationReturns state.wide_slots) report) run (fun (out, next) =>
      next = { state with wide_slots := next.wide_slots } ∧ ValidSlots next.wide_slots ∧
        (ResultStorageContent report → Answer state.automatic_scale span op xs out)))

def ResultOf.evaluated : Prop :=
  Text → Filter →
  ∀ (state : Evaluation) (input : Slice Value) (span : Span) (op : Str) (xs : List Number),
    Numbers input xs → state.automatic_scale.val ≤ 38 →
    (∀ n ∈ xs, Fits 76 (value (RestatementView.stored n))) → ValidSlots state.wide_slots →
    Evaluated state input span op xs (evaluate state (.Numeric .Stddev input) span op)

def Checks.evaluated : Prop :=
  Contracts → ResultOf.evaluated

theorem evaluated : Checks.evaluated := by
  intro lib text filter state input span op xs nums hs valid slotsValid
  let s := state.automatic_scale
  have len : input.val.length = xs.length := by rw [nums, List.length_map]
  constructor
  · intro few
    exact StddevDispatch.short state input span op (by rwa [len])
  · intro many readable content
    obtain ⟨src, it, made, started, items⟩ := SumReader.read filter input xs nums
    have read : AggregateTerms.Reads (SumLink.source (reader adapter)) src (xs.map SumLink.number) := by
      exact ⟨it, started, linked_items it xs items⟩
    have fit : ∀ x ∈ raw xs, Fits 76 (exactValue x) := by
      intro x member
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp member
      have eq := SumBoundary.number_value (RestatementView.stored n).1
      change Fits 76 (exactValue (SumLink.decimal (RestatementView.stored n).1))
      rw [eq]
      exact valid n hn
    have report : StddevDispatch.inputReport input s = StddevDispatch.sampleReport input.len src s := by
      simp only [StddevDispatch.inputReport, core.slice.Slice.iter, made, Std.bind_ok]
    have enough : ¬ input.val.length < 2 := by omega
    have run : evaluate state (.Numeric .Stddev input) span op =
        SumDispatch.with_slots state (StddevDispatch.sample state.wide_slots input.len src s span op) := by
      rw [StddevDispatch.selection state input span op, StddevDispatch.compute, ite_eq_right enough]
      simp only [core.slice.Slice.iter, Std.bind_ok, made, s]
    have call := calculated lib text state.wide_slots input.len src xs s span op read
      (by rw [Slice.len_val, Slice.length, len]) hs many fit slotsValid readable
    change ResultStorageContent (StddevDispatch.inputReport input s) at content
    rw [report] at content
    have mapped := NumberStorageProof.run_map (call content)
      (f := fun (out, slots) => (out, { state with wide_slots := slots }))
      (out := fun (out, next) => next = { state with wide_slots := next.wide_slots } ∧
        ValidSlots next.wide_slots ∧
        (ResultStorageContent (StddevDispatch.sampleReport input.len src s) → Answer s span op xs out))
      (by
        rintro ⟨out, next⟩ ⟨valid', result⟩
        exact ⟨rfl, valid', by simpa only [Answer, ite_eq_right (Nat.not_lt.mpr many)] using result⟩)
    change Run _ (evaluate state (.Numeric .Stddev input) span op) _
    rw [run]
    have written : SumDispatch.with_slots state
          (StddevDispatch.sample state.wide_slots input.len src s span op) =
        Std.bind (StddevDispatch.sample state.wide_slots input.len src s span op) (fun pair =>
          .ok (pair.1, { state with wide_slots := pair.2 })) := by
      unfold SumDispatch.with_slots
      apply congrArg (Std.bind _)
      funext pair
      cases pair
      rfl
    rw [written]
    simpa only [report, s] using mapped

open StackExtract.eval (BuiltinArguments eval_builtin_values)

open SumDispatch (Transpose cost charge)

open OutcomeCall.«syntax».names (Builtin)

def function : Builtin := .Regular (.Aggregate (.Numeric .Stddev))

def ResultOf.delivered : Prop :=
  Text → Filter → SumArguments.Backing → Transpose →
  ∀ (s t : Evaluation) (span : Span) (op : Str)
    (args : BuiltinArguments) (inputs : Slice Value) (xs : List Number) (units : Usize),
    SumArguments.request span op args = .Ok (some inputs) →
    cost args.values = .ok units →
    PowerBudgetExtract.eval.account_data s span op units = .ok (.Ok (), t) →
    Numbers inputs xs → t.automatic_scale.val ≤ 38 → (∀ n ∈ xs, Fits 76 (value (RestatementView.stored n))) →
    ValidSlots t.wide_slots →
    Evaluated t inputs span op xs (eval_builtin_values s span function op args)

def Checks.delivered : Prop :=
  Contracts → ResultOf.delivered

theorem delivered : Checks.delivered := by
  intro lib text filter access transpose s t span op args inputs xs units accepted count paid
    nums hs valid slotsValid
  have routed := StddevDispatch.dispatch text access transpose s span op args
  rw [accepted] at routed
  simp only [count, paid, Std.bind_ok, Std.uncurry_apply_pair] at routed
  have run : eval_builtin_values s span function op args = evaluate t (.Numeric .Stddev inputs) span op := by
    rw [function, routed, StddevDispatch.selection]
    rfl
  rw [run]
  exact evaluated lib text filter t inputs span op xs nums hs valid slotsValid

structure ArithmeticCalls : Prop where
  base : AggregateArithmetic.Calls
  nonzero : ExpLogShared.MulCarryNonzero
  library : VariancePlan.Library
  digits : (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)

def Checks.fromWords : Prop :=
  ArithmeticCalls → ResultOf.stored ∧ ResultOf.calculated ∧ ResultOf.evaluated ∧ ResultOf.delivered

theorem contracts (c : ArithmeticCalls) : Contracts := by
  let a := AggregateArithmetic.arithmetic c.base
  exact ⟨a, ExpLogShared.mulCarry a c.nonzero,
    OrderedTraversal.supplies c.base.mean.search a.carry a.borrow, c.library, c.digits⟩

theorem fromWords : Checks.fromWords := by
  intro c
  have lib := contracts c
  exact ⟨stored lib.digits, calculated lib, evaluated lib, delivered lib⟩

end

end Feelite.StddevBoundary

#print axioms Feelite.StddevBoundary.stored
#print axioms Feelite.StddevBoundary.calculated
#print axioms Feelite.StddevBoundary.evaluated
#print axioms Feelite.StddevBoundary.delivered
#print axioms Feelite.StddevBoundary.fromWords
