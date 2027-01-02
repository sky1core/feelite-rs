import CProgramEntry
import StddevBoundary

import PublicDeviation

import ProgramSum

import DivisionDelivery

import AggregatePublic

import CallLowering

import ProgramSource

namespace Feelite.StddevEvaluation

open Aeneas Aeneas.Std

open BoundarySpec

open DecimalStorage (Fits)

open PowerBudgetExtract (Polls)

open OutcomeCall.«syntax».ast (Expr)

open ProgramExtract

open program (Program)

open evaluation_context (EvaluationContext CancellationSignal)

open ProgramProof hiding ConstantReturns
open ProgramProof (SlotsTake)
open CProgramEntry (ConstantReturns)

open CallLowering (binaryArgs builtinName)

open LinearAggregateExtract.eval.linear (LinearProgram)

open AggregateSum (Guarded WithSteps)
open AggregateRun (TwoSteps)
open AggregateRun (RefusesTwo)

open SumCost (builtin pair)

open StddevDispatch (compute inputReport)

open SumReader (raw Filter)
open RestatementView (stored IsNarrow Run CloneReturns WideNewValue WideCopyValue WideReads ValidSlots SelectsNarrow StoreValue)
open DecimalRootCaller (PublicationReturns)
open feelite.number (WideSlots WideNumber NumberStorage)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open RestatementView (Pointer Reusable StoreReturnsAt newWide cloneWide)

open DivisionSpec (exactValue decimalValue)

open SampleVarianceMomentSpec (variance)

open SampleRatioCompose (outsideRange rangeCorrect)
open StackExtract.eval.builtin_aggregate (stddev)
open private valueEq mapDelivery from ProgramSum

noncomputable section

abbrev initialSlots := ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default

structure Contracts : Prop where
  calculation : StddevBoundary.Contracts
  filter : Filter

def calculation (slots : WideSlots) (xs : Slice OperandCall.value.Value) (scale : feelite.feelite_decnum.DecimalScale)
    (span : Span) (op : Str) :
    Result (Outcome OperandCall.value.Value) := do
  let (out, _) ← compute slots xs scale span op
  .ok out

private def publishesWith (slots : WideSlots) (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop)
    (storageContent publicationReads : Prop) : Prop :=
  let s := (scaleOf p.environment).val
  let overflow := ∃ d, RangeReport d op i.source.source_id p.program.origin.span .Overflow ∧ reject d
  let failed (computed : Outcome OperandCall.value.Value) :=
    ∃ d, RangeReport d op none p.program.origin.span .Overflow ∧ computed = .Err (.SemanticStop d)
  let run := calculation slots (pair a b) (scaleOf p.environment) p.program.origin.span op
  ∃ u v : ℕ, 0 < v ∧ (u : ℚ) / v * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 =
    (RestatementView.value (stored a).1 - RestatementView.value (stored b).1) ^ 2 / 2 ∧
    (s ≤ 37 → ¬ outsideRange u v) ∧
    ∃ r, inputReport (pair a b) (scaleOf p.environment) = .ok r ∧
      (match r with
      | .Ok y =>
        (Fits 76 (exactValue y) →
          (¬ SelectsNarrow (SumLink.fixed y) → storageContent) →
          Run (PublicationReturns slots (SumLink.fixed y)) run (fun computed =>
            ∃ n, computed = .Ok (.Number n) ∧
              ((SelectsNarrow (SumLink.fixed y) ∨ storageContent) →
                (stored n).1 = SumLink.fixed y ∧ RestatementView.value (stored n).1 = exactValue y ∧
                BoundarySpec.Classified (stored n)))) ∧
        (¬ Fits 76 (exactValue y) → ∃ computed, run = .ok computed ∧ failed computed)
      | .Err .CoefficientOverflow => ∃ computed, run = .ok computed ∧ failed computed) ∧
      rangeCorrect u v (-(s : ℤ)) r ∧
      (outsideRange u v → overflow) ∧
      (¬ outsideRange u v → ∃ y k, r = .Ok y ∧ SquareRootScaleGridSpec.Within u v k ∧
        exactValue y = decimalValue k (-(s : ℤ)) ∧
        (Fits 76 (exactValue y) ↔ k < 10 ^ 76 ∨ 10 ∣ k) ∧ (s ≤ 37 → Fits 76 (exactValue y)) ∧
        (Fits 76 (exactValue y) → (SelectsNarrow (SumLink.fixed y) ∨ (storageContent ∧ publicationReads)) →
          ∀ computed, run = .ok computed →
            ProgramSum.Publishes p i op (exactValue y) accept reject) ∧
        (¬ Fits 76 (exactValue y) → overflow))

def Publishes (slots : WideSlots) (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  publishesWith slots p i op a b accept reject StoreValue WideReads

private def publishesFromEmpty (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  publishesWith ProgramProof.emptyWideSlots p i op a b accept reject (WideNewValue ∧ WideCopyValue) True

def Checks.published : Prop :=
  Contracts → PowerDiagnostics.Text → ∀ (p : Program) (i : Inputs p) (op : Str) (a b : Number),
    Fits 38 (RestatementView.value (stored a).1) → Fits 38 (RestatementView.value (stored b).1) →
    (scaleOf p.environment).val ≤ 38 →
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    ∀ accept reject,
      ProgramSum.Delivers compute p i op a b accept reject →
      publishesFromEmpty p i op a b accept reject

private theorem stored_value (n : Number) :
    BoundarySpec.value (stored n) = RestatementView.value (stored n).1 :=
  valueEq (stored n)

private theorem pair_variance (a b : Number) :
    variance (SumReader.raw [a, b]) =
      (RestatementView.value (stored a).1 - RestatementView.value (stored b).1) ^ 2 / 2 := by
  rw [← stored_value a,
    ← stored_value b]
  norm_num [variance, SampleVarianceMomentSpec.squares, SampleVarianceMomentSpec.total, SumReader.raw, AggregateTerms.raw,
    SumLink.number, SumBoundary.number_value, BoundarySpec.value]
  ring

private theorem pair_fits (a b : Number)
    (ha : Fits 38 (RestatementView.value (stored a).1))
    (hb : Fits 38 (RestatementView.value (stored b).1)) :
    ∀ d ∈ SumReader.raw [a, b], Fits 38 (exactValue d) := by
  rw [← stored_value a] at ha
  rw [← stored_value b] at hb
  simpa [SumReader.raw, AggregateTerms.raw, SumLink.number, SumBoundary.number_value, BoundarySpec.value] using And.intro ha hb

private theorem empty_store (w : WideNumber) :
    WideSlots.store emptyWideSlots w = (do
      let p ← newWide w
      let q ← cloneWide p
      .ok (p, ⟨emptyWideSlots.slots.set 0#usize (some q), 1#usize⟩)) := by
  unfold WideSlots.store
  simp only [Std.lift, Std.bind_ok]
  have length : (Slice.len emptyWideSlots.slots.to_slice) = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, emptyWideSlots]
  rw [length, WideSlots.store_loop, Std.loop.eq_1]
  have empty : Array.index_mut_usize emptyWideSlots.slots 0#usize =
      .ok (none, emptyWideSlots.slots.set 0#usize) := by
    simp [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq, emptyWideSlots]
  have same : emptyWideSlots.slots.set 0#usize none = emptyWideSlots.slots := by
    apply Aeneas.Std.Array.ext
    rfl
  obtain ⟨added, add, addVal⟩ :=
    DivisionProof.checked (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have add_eq : added = 1#usize := UScalar.eq_of_val_eq (by simpa using addVal)
  obtain ⟨reduced, rem, remVal⟩ :=
    DivisionProof.checked (Usize.rem_spec (x := 1#usize) (y := 8#usize) (by decide))
  have rem_eq : reduced = 1#usize := UScalar.eq_of_val_eq (by simpa using remVal)
  have initial : emptyWideSlots.next = 0#usize := rfl
  rw [initial]
  simp only [WideSlots.store_loop.body, empty, Std.bind_ok, Std.uncurry_apply_pair, same,
    add, add_eq, rem, rem_eq, newWide, cloneWide,
    Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext p
  apply congrArg (Std.bind _)
  funext q
  have update : Array.update emptyWideSlots.slots 0#usize (some q) =
      .ok (emptyWideSlots.slots.set 0#usize (some q)) := by
    simp [Array.update, emptyWideSlots]
    apply Aeneas.Std.Array.ext
    rfl
  simp [massert, update]

private theorem empty_place (w : WideNumber)
    (newValue : WideNewValue) :
    Run (StoreReturnsAt emptyWideSlots w)
      (NumberStorage.place (.Wide w) emptyWideSlots)
      (fun (n, slots) => n = .Wide ⟨w⟩ ∧ ValidSlots slots) := by
  have noneReusable : ¬ Reusable emptyWideSlots := by
    rintro ⟨i, p, v, back, cell, _, _⟩
    change (List.replicate 8 (none : Option Pointer))[i]? = some (some p) at cell
    rw [List.getElem?_replicate] at cell
    split at cell <;> cases cell
  simp only [NumberStorage.place, empty_store, Std.bind_assoc]
  constructor
  · intro out run
    obtain ⟨p, hp, next⟩ := NumberStorageProof.bind_returned run
    obtain ⟨q, hq, result⟩ := NumberStorageProof.bind_returned next
    simp only [Std.bind_ok, Std.uncurry_apply_pair] at result
    cases Result.ok_injective result
    exact ⟨congrArg feelite.number.Repr.Wide (newValue w p hp), by change (1 : Nat) < 8; decide⟩
  · intro returns
    obtain ⟨p, hp⟩ := returns.2 noneReusable
    have canonical := newValue w p hp
    subst p
    obtain ⟨q, hq⟩ := returns.1
    refine ⟨(.Wide ⟨w⟩, ⟨emptyWideSlots.slots.set 0#usize (some q), 1#usize⟩), ?_⟩
    simp only [hp, hq, Std.bind_ok, Std.uncurry_apply_pair]

private theorem empty_publication (span : Span) (op : Str) (d : FixedExactDecimal)
    (contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf d)))
    (fit : Fits 76 (PublicClassificationSpec.valueOf d))
    (content : ¬ SelectsNarrow d → WideNewValue) :
    Run (PublicationReturns emptyWideSlots d) (RootCall.eval.numeric.store emptyWideSlots span op d)
      (fun (out, _) => ∃ n, out = .Ok n ∧ DecimalRootCaller.Stored d n ∧ (SelectsNarrow d → IsNarrow n)) := by
  have exponent := contracts.exponent fit
  rw [BoundaryCommon.valueOf_eq] at contracts fit
  change Fits 76 (DecimalStoredNumber.rational d) at fit
  obtain ⟨r, allowed, _, someCase, _⟩ := DecimalStoredNumber.storage_selected d contracts
  obtain ⟨choice, selected, _, selectRun⟩ := someCase fit
  obtain ⟨other, otherRun, encoded, fields, width⟩ :=
    NumberStorageProof.selected exponent d r
  have same := Result.ok_injective (otherRun.symm.trans selectRun)
  subst other
  change RootCall.number.decimal_text.stored_number d = .ok (some choice) at selected
  unfold RootCall.eval.numeric.store
  rw [selected, Std.bind_ok]
  have result (n : Number) (h : n = NumberStorageSpec.placeResult choice) :
      DecimalRootCaller.Stored d n := by
    rw [h, encoded]
    unfold DecimalRootCaller.Stored
    rw [NumberStorageProof.encoded_fields exponent]
    refine ⟨rfl, allowed, ?_⟩
    rw [BoundaryCommon.valueOf_eq]
    exact DecimalClassification.classification d.coefficient d.exponent d.negative r allowed
  change Run _ (Std.bind (NumberStorage.place choice emptyWideSlots)
    (fun (n, s) => .ok ((.Ok n : Outcome Number), s))) _
  cases choice with
  | Narrow n =>
    rw [NumberStorageProof.place.1, Std.bind_ok]
    exact ⟨fun out success => (Result.ok_injective success) ▸ ⟨.Narrow n, rfl, result (.Narrow n) rfl, fun _ => trivial⟩,
      fun _ => ⟨_, rfl⟩⟩
  | Wide w =>
    have wide : ¬ SelectsNarrow d := by
      intro narrow
      obtain ⟨n, h⟩ := width.1 narrow
      cases h
    have place := empty_place w (content wide)
    have run : Run (PublicationReturns emptyWideSlots d)
        (NumberStorage.place (.Wide w) emptyWideSlots)
        (fun (n, _) => n = .Wide ⟨w⟩) := by
      refine ⟨fun out h => (place.1 out h).1, ?_⟩
      rintro (narrow | ⟨w', chosen, returns⟩)
      · exact (wide narrow).elim
      · have eq := Result.ok_injective (selected.symm.trans chosen)
        cases eq
        exact place.2 returns
    exact NumberStorageProof.run_map run (f := fun (n, s) => ((.Ok n : Outcome Number), s))
      (out := fun (out, _) => ∃ n, out = .Ok n ∧ DecimalRootCaller.Stored d n ∧ (SelectsNarrow d → IsNarrow n))
      (by rintro ⟨n, _⟩ hn; exact ⟨n, rfl, result n hn, fun h => (wide h).elim⟩)

private theorem empty_sample_result (lib : StddevBoundary.Contracts)
    (s : feelite.feelite_decnum.DecimalScale) (span : Span) (op : Str)
    (v : RootCall.eval.builtin_aggregate.variance.VarianceNumerator)
    (d : SampleRatioCompose.Divisor) (y : DivisionSpec.FixedExactDecimal)
    (returned : feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice d v.exponent s = .ok (.Ok y))
    (fit : Fits 76 (exactValue y))
    (content : ¬ SelectsNarrow (SumLink.fixed y) → WideNewValue) :
    Run (PublicationReturns emptyWideSlots (SumLink.fixed y))
      (do let (out, _) ← stddev emptyWideSlots v d s op span; .ok out)
      (fun out => ∃ n, out = .Ok (.Number n) ∧ DecimalRootCaller.Stored (SumLink.fixed y) n ∧
        (SelectsNarrow (SumLink.fixed y) → IsNarrow n)) := by
  have words : alloc.vec.Vec.deref v.words = v.words.slice := by
    apply Slice.ext
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  simp only [stddev, StackExtract.eval.builtin_aggregate.variance.VarianceNumerator.coefficient_words,
    StackExtract.eval.builtin_aggregate.variance.VarianceNumerator.exponent,
    RootCall.eval.builtin_aggregate.variance.VarianceNumerator.coefficient_words,
    RootCall.eval.builtin_aggregate.variance.VarianceNumerator.impl.exponent,
    words, SumLink.sample, returned, Std.bind_ok, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc]
  let f := SumLink.fixed y
  have val : PublicClassificationSpec.valueOf f = exactValue y := by rw [← SumBoundary.number_value]; rfl
  have digits := lib.digits
  have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf f)) :=
    ⟨digits.classification.contracts, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩
  have storage := empty_publication span op f contracts (by rwa [val]) content
  have mapped := NumberStorageProof.run_map storage
    (f := fun x => match x.1 with | .Ok n => .Ok (.Number n) | .Err e => .Err e)
    (out := fun (out : Outcome OperandCall.value.Value) =>
      ∃ n, out = .Ok (.Number n) ∧ DecimalRootCaller.Stored f n ∧ (SelectsNarrow f → IsNarrow n))
    (by rintro ⟨out, _⟩ ⟨n, rfl, observed⟩; exact ⟨n, rfl, observed⟩)
  convert mapped using 2
  funext ⟨out, slots⟩
  cases out <;> simp only [Std.uncurry_apply_pair, core.result.Result.map, Std.bind_ok,
    StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue,
    StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once,
    StackExtract.value.Value.Number.constructor, bind_tc_ok]

theorem published : Checks.published := by
  intro lib text p i op a b ha hb hs reads accept reject deliver
  let slots := emptyWideSlots
  let scale := scaleOf p.environment
  let span := p.program.origin.span
  let run := calculation slots (pair a b) scale span op
  have validSlots : ValidSlots slots := by change (0 : Nat) < 8; decide
  have readable : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := by
    rcases reads with narrow | wide
    · exact Or.inr (by simpa using narrow)
    · exact Or.inl wide
  obtain ⟨nums, valid⟩ := SumCost.numbers a b
    ((stored_value a).symm ▸ ha) ((stored_value b).symm ▸ hb)
  obtain ⟨v, d, r, report, returned, ⟨u, v', pos, eq, correct⟩, computed⟩ :=
    StddevBoundary.input_sample lib.calculation lib.filter (pair a b) [a, b] scale nums hs
      (by simp) valid readable
  have computeEq :
      compute slots (pair a b) scale span op = stddev slots v d scale op span :=
    computed slots span op
  have base := StddevBoundary.stored lib.calculation.digits text slots v d scale span op r validSlots returned
  have limit := DeviationPrecision.high pos
    (PublicDeviation.bounded (by simp [SumReader.raw]) (pair_fits a b ha hb)) eq
  have failure (bad : compute slots (pair a b) scale span op = .ok (.Err (PowerDiagnostics.overflow span op), slots)) :
      ∃ z, RangeReport z op i.source.source_id span .Overflow ∧ reject z := by
    obtain ⟨z, fields, message, rejected⟩ := deliver.1 _ _ _ bad
    exact ⟨z, fields.range message, rejected⟩
  have internal (bad : compute slots (pair a b) scale span op = .ok (.Err (PowerDiagnostics.overflow span op), slots)) :
      ∃ out, run = .ok out ∧ ∃ z, RangeReport z op none span .Overflow ∧ out = .Err (.SemanticStop z) := by
    let z : feelite.diagnostic.Diagnostic :=
      ⟨span, .Borrowed (toStr "NUMBER_OVERFLOW"), op,
        toStr "the numeric value is outside the supported range", none, toStr "DMN-1.6/numeric-semantics"⟩
    refine ⟨.Err (.SemanticStop z), ?_, z, Reports.range ⟨rfl, rfl, rfl, rfl⟩ rfl, rfl⟩
    simp only [run, calculation, bad, Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  have publish (y : DivisionSpec.FixedExactDecimal)
      (raw : feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice d v.exponent scale = .ok (.Ok y))
      (fit : Fits 76 (exactValue y)) (content : ¬ SelectsNarrow (SumLink.fixed y) → WideNewValue) :
      Run (PublicationReturns slots (SumLink.fixed y)) run
        (fun out => ∃ n, out = .Ok (.Number n) ∧ DecimalRootCaller.Stored (SumLink.fixed y) n ∧
        (SelectsNarrow (SumLink.fixed y) → IsNarrow n)) := by
    simpa only [run, calculation, computeEq] using
      empty_sample_result lib.calculation scale span op v d y raw fit content
  let rejectsReport : RootOutcome.Outcome → Prop
    | .Err _ => True
    | .Ok y => ¬ Fits 76 (exactValue y)
  have rejected_computation (rejects : rejectsReport r) :
      compute slots (pair a b) scale span op = .ok (.Err (PowerDiagnostics.overflow span op), slots) := by
    rw [computeEq]
    cases r with
    | Err e => cases e; exact base
    | Ok y => exact base.1 rejects
  refine ⟨u, v', pos, eq.trans (pair_variance a b), ?_, r, report, ?_, correct, ?_, ?_⟩
  · intro small
    change scale.val ≤ 37 at small
    have low : 2 * 10 ^ (38 + scale.val) ≤ 10 ^ 76 - 1 :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide)
        (show 38 + scale.val ≤ 75 by omega))).trans (by decide)
    exact SampleRatioCompose.below_range (limit.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2))) pos
  · cases r with
    | Err e => cases e; exact internal (rejected_computation trivial)
    | Ok y =>
      refine ⟨?_, fun no => internal (rejected_computation no)⟩
      intro fit content
      have checked := publish y returned fit (fun wide => (content wide).1)
      refine ⟨?_, checked.2⟩
      intro out ran
      obtain ⟨n, ok, ⟨value, classified⟩, _⟩ := checked.1 out ran
      exact ⟨n, ok, fun _ => ⟨value, by rw [value, ← SumLink.decimal_value]; rfl,
        classified.1⟩⟩
  · intro outside
    have rejected : r = .Err .CoefficientOverflow := correct.1 outside
    apply failure (rejected_computation ?_)
    rw [rejected]
    trivial
  · intro below
    obtain ⟨y, k, rfl, close, result, criterion, small⟩ := PublicDeviation.candidates hs limit (correct.2 below)
    refine ⟨y, k, rfl, close, result, criterion, small, ?_, fun no => failure (rejected_computation no)⟩
    intro fit content out ran
    have checked := publish y returned fit (fun wide =>
      (content.resolve_left wide).1.1)
    obtain ⟨n, ok, ⟨value, classified⟩, _⟩ := checked.1 out ran
    obtain ⟨⟨_, next⟩, computed, same⟩ := NumberStorageProof.bind_returned ran
    simp only [Std.uncurry_apply_pair] at same
    cases Result.ok_injective same
    rw [ok] at computed
    have used := deliver.2 n next computed classified.1
    have eqValue : AggregateRestatement.toRational (stored n) = exactValue y := by
      rw [AggregateRestatement.toRational, value, ← SumLink.decimal_value]
      rfl
    rwa [eqValue] at used

def Full (p : Program) (i : Inputs p) (op : Str) (a b : Number) (out : StackDelivery.Returned) : Prop :=
  ∃ slots, initialSlots = .ok slots ∧ ValidSlots slots ∧ Publishes slots p i op a b
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (p : Program) (i : Inputs p) (op : Str) (a b : Number) : Prop :=
  ∃ slots, initialSlots = .ok slots ∧ ValidSlots slots ∧ Publishes slots p i op a b
    (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
      Program.evaluate_value p = .ok (.Ok (.Number n)))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

def ProgramReturns (p : Program) (a b : Number) : Prop :=
  ConstantReturns p.program.constants.val 0 ∧ ConstantReturns p.program.constants.val 1 ∧
    ∀ slots, initialSlots = .ok slots →
      StddevBoundary.ResultReturns (PublicationReturns slots) (inputReport (pair a b) (scaleOf p.environment))

def ProgramContent (p : Program) (a b : Number) : Prop :=
  let report := inputReport (pair a b) (scaleOf p.environment)
  ((IsNarrow a ∧ IsNarrow b) ∨ WideCopyValue) ∧
  StddevBoundary.ResultContent [a, b] report ∧
  ∀ y, report = .ok (.Ok y) → Fits 76 (exactValue y) →
    SelectsNarrow (SumLink.fixed y) ∨ WideReads

def BothRun (p : Program) (i : Inputs p) (op : Str) (a b : Number) : Prop :=
  Run (ProgramReturns p a b) (Program.evaluate p) (fun r => Full p i op a b (.ok r)) ∧
  Run (ProgramReturns p a b) (Program.evaluate_value p)
    (fun r => ∃ slots, initialSlots = .ok slots ∧ ValidSlots slots ∧ Publishes slots p i op a b
      (fun n => r = .Ok (.Number n)) (fun d => r = .Err (.Diagnostic d))) ∧
  (∀ r v, Program.evaluate p = .ok r → Program.evaluate_value p = .ok v → Both p i op a b)

def Checks.observed : Prop :=
  SlotsTake → Contracts → ProgramSum.Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → Fits 38 (BoundarySpec.value (stored a)) → Fits 38 (BoundarySpec.value (stored b)) →
    (scaleOf p.environment).val ≤ 38 →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (x = false → y = false → z = false → WithSteps p TwoSteps (ProgramContent p a b)) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin .Stddev) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ProgramReturns p a b) out (fun r => Full p i (builtinName (builtin .Stddev)) a b (.ok r)))

def Checks.context : Prop :=
  SlotsTake → Contracts → ProgramSum.Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → Fits 38 (BoundarySpec.value (stored a)) → Fits 38 (BoundarySpec.value (stored b)) →
    (scaleOf p.environment).val ≤ 38 → EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → WithSteps p TwoSteps (ProgramContent p a b)) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin .Stddev) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ProgramReturns p a b) out (fun r => Full p i (builtinName (builtin .Stddev)) a b (.ok r)))

def Checks.basic : Prop :=
  SlotsTake → Contracts → ProgramSum.Contracts → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → Fits 38 (BoundarySpec.value (stored a)) → Fits 38 (BoundarySpec.value (stored b)) →
    (scaleOf p.environment).val ≤ 38 →
    WithSteps p TwoSteps (ProgramContent p a b) →
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin .Stddev) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (BothRun p i (builtinName (builtin .Stddev)) a b)

private theorem initial_slots : initialSlots = .ok emptyWideSlots := by
  simp only [initialSlots, ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default,
    emptyWideSlots, List.replicate_succ, List.replicate_zero]

private theorem valid_initial : ValidSlots emptyWideSlots := by
  change (0 : Nat) < 8
  decide

private theorem input_content {p : Program} {a b : Number} (content : ProgramContent p a b) :
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) ∧
      (IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧ (IsNarrow b ∨ WideCopyValue ∧ WideReads) := by
  rcases content.1 with narrow | copy
  · exact ⟨Or.inl narrow, Or.inl narrow.1, Or.inl narrow.2⟩
  rcases content.2.1.1 with wide | narrow
  · exact ⟨Or.inr wide, Or.inr ⟨copy, wide⟩, Or.inr ⟨copy, wide⟩⟩
  · have ha := narrow a (by simp)
    have hb := narrow b (by simp)
    exact ⟨Or.inl ⟨ha, hb⟩, Or.inl ha, Or.inl hb⟩

private theorem wide_content {p : Program} {a b : Number} (content : ProgramContent p a b)
    {y : DivisionSpec.FixedExactDecimal}
    (report : inputReport (pair a b) (scaleOf p.environment) = .ok (.Ok y))
    (fit : Fits 76 (exactValue y)) (wide : ¬ SelectsNarrow (SumLink.fixed y)) : StoreValue :=
  content.2.1.2.resolve_right (fun selects => wide (selects y report fit))

private theorem computation_reads (lib : Contracts) (text : PowerDiagnostics.Text)
    (p : Program) (op : Str) (a b : Number)
    (ha : Fits 38 (BoundarySpec.value (stored a))) (hb : Fits 38 (BoundarySpec.value (stored b)))
    (hs : (scaleOf p.environment).val ≤ 38) (content : ProgramContent p a b) :
    ProgramSum.CalculationReads compute p op a b := by
  intro handle next run
  let scale := scaleOf p.environment
  let span := p.program.origin.span
  obtain ⟨nums, valid⟩ := SumCost.numbers a b ha hb
  obtain ⟨v, d, r, report, returned, _, computed⟩ :=
    StddevBoundary.input_sample lib.calculation lib.filter (pair a b) [a, b] scale nums hs
      (by simp) valid content.2.1.1
  have storedRun := StddevBoundary.stored lib.calculation.digits text emptyWideSlots v d scale span op r
    valid_initial returned
  rw [computed] at run
  cases r with
  | Err e =>
    cases e
    rw [storedRun] at run
    cases Result.ok_injective run
  | Ok y =>
    by_cases fit : Fits 76 (exactValue y)
    · rcases content.2.2 y report fit with narrow | wide
      · have out := empty_sample_result lib.calculation scale span op v d y returned fit (fun h => (h narrow).elim)
        have project :
            (do let (vv, _) ← stddev emptyWideSlots v d scale op span; .ok vv) =
              .ok (.Ok (.Number (.Wide handle))) := by
          rw [run]
          exact bind_tc_ok _ _
        obtain ⟨n, hn, _, selected⟩ := out.1 _ project
        cases hn
        exact (selected narrow).elim
      · exact wide
    · rw [storedRun.1 fit] at run
      cases Result.ok_injective run

private theorem lift_publication {p : Program} {i : Inputs p} {op : Str} {a b : Number}
    {accept : Number → Prop} {reject : feelite.diagnostic.Diagnostic → Prop}
    (h : publishesFromEmpty p i op a b accept reject) :
    Publishes emptyWideSlots p i op a b accept reject := by
  obtain ⟨u, v, pos, ratio, limited, r, report, outcome, correct, excess, within⟩ := h
  refine ⟨u, v, pos, ratio, limited, r, report, ?_, correct, excess, ?_⟩
  · cases r with
    | Err e => cases e; exact outcome
    | Ok y =>
      refine ⟨?_, outcome.2⟩
      intro fit content
      have checked := outcome.1 fit (fun wide => (content wide).2)
      refine ⟨?_, checked.2⟩
      intro out returned
      obtain ⟨n, result, storedResult⟩ := checked.1 out returned
      exact ⟨n, result, fun allowed => storedResult (allowed.imp_right And.right)⟩
  · intro withinRange
    obtain ⟨y, k, returned, close, result, criterion, small, publicationResult, refuses⟩ := within withinRange
    exact ⟨y, k, returned, close, result, criterion, small,
      fun fit content => publicationResult fit (content.imp_right (fun c => ⟨c.1.2, trivial⟩)), refuses⟩

private theorem exists_program_result {p : Program} {i : Inputs p} {op : Str} {a b : Number}
    {accept : Number → Prop} {reject : feelite.diagnostic.Diagnostic → Prop} {answer : Prop}
    (h : publishesFromEmpty p i op a b accept reject)
    (content : ProgramContent p a b) (returns : ProgramReturns p a b)
    (yes : ∀ n, accept n → answer) (no : ∀ d, reject d → answer) : answer := by
  obtain ⟨u, v, pos, ratio, limited, r, report, outcome, correct, excess, within⟩ := h
  by_cases outside : outsideRange u v
  · obtain ⟨d, _, rejected⟩ := excess outside
    exact no d rejected
  obtain ⟨y, k, rfl, close, result, criterion, small, publicationResult, refuses⟩ := within outside
  by_cases fit : Fits 76 (exactValue y)
  · have store := outcome.1 fit (fun wide => (wide_content content report fit wide).2)
    have returnAt := returns.2.2 _ initial_slots y report fit
    obtain ⟨out, returned⟩ := store.2 returnAt
    have available : SelectsNarrow (SumLink.fixed y) ∨ (WideNewValue ∧ WideCopyValue) ∧ True := by
      by_cases narrow : SelectsNarrow (SumLink.fixed y)
      · exact Or.inl narrow
      · exact Or.inr ⟨(wide_content content report fit narrow).2, trivial⟩
    obtain ⟨success, failure⟩ := publicationResult fit available out returned
    by_cases fitPublic : Fits 38 (exactValue y)
    · obtain ⟨n, _, _, _, _, _, accepted⟩ := success fitPublic
      exact yes n accepted
    · obtain ⟨d, _, rejected⟩ := failure fitPublic
      exact no d rejected
  · obtain ⟨d, _, rejected⟩ := refuses fit
    exact no d rejected

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro take lib c p i ctx e l r a b polls x y z compiled shape lhs rhs ha hb hs first second third inputs
  let op := builtinName (builtin .Stddev)
  obtain ⟨limits, cost, routed⟩ := ProgramSum.observedFor borrowed cloned rangeClone asRef StddevDispatch.selected_dispatch
    (ProgramProof.program_take_of_slots take) c p i ctx e l r a b polls x y z compiled shape lhs rhs first second third
    (fun hx hy hz lim configured paid => by
      have content := inputs hx hy hz lim configured paid
      have access := input_content content
      exact ⟨access.2.1, access.2.2, computation_reads lib c.text p op a b ha hb hs content⟩)
  refine ⟨limits, cost, ?_⟩
  rcases routed with stopped | limited | ⟨entered, hx, hy, hz, delivers⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  refine .inr (.inr ⟨entered, ?_⟩)
  have content := inputs hx hy hz limits cost entered.2.2.2
  have access := input_content content
  have publish := published lib c.text p i op a b (by rwa [← stored_value a])
    (by rwa [← stored_value b]) hs access.1
  refine ⟨?_, ?_⟩
  · intro out returned
    have observed := mapDelivery delivers
      (fun _ h => congrArg Result.ok (h.1 out returned)) (fun _ h => congrArg Result.ok (h.1 out returned))
    exact ⟨emptyWideSlots, initial_slots, valid_initial,
      lift_publication (publish _ _ observed)⟩
  · intro returns
    exact exists_program_result (publish _ _ delivers) content returns
      (fun _ h => h.2 ⟨returns.1, returns.2.1⟩) (fun _ h => h.2 ⟨returns.1, returns.2.1⟩)

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context := by
  intro take lib c p i ctx reply e l r a b compiled shape lhs rhs ha hb hs checked inputs
  have result := observed borrowed cloned rangeClone asRef take lib c p i ctx e l r a b
    Polls.fixed reply reply reply compiled shape lhs rhs ha hb hs
    checked (fun _ => checked) (fun _ _ => checked) (fun h _ _ => inputs h)
  rw [fixed_program] at result
  exact result

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic := by
  intro take lib c unset signal heap p i e l r a b compiled shape lhs rhs ha hb hs inputs
  let op := builtinName (builtin .Stddev)
  obtain ⟨ctx, limits, made, cost, projects, routed⟩ := ProgramSum.basicFor borrowed cloned rangeClone asRef
    StddevDispatch.selected_dispatch (ProgramProof.program_take_of_slots take) c
    unset signal heap p i e l r a b compiled shape lhs rhs (fun lim configured paid => by
      have content := inputs lim configured paid
      have access := input_content content
      exact ⟨access.2.1, access.2.2, computation_reads lib c.text p op a b ha hb hs content⟩)
  refine ⟨ctx, limits, made, cost, projects, ?_⟩
  rcases routed with stopped | limited | ⟨entered, delivers⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  refine .inr (.inr ⟨entered, ?_⟩)
  have content := inputs limits cost entered.2.2.2
  have access := input_content content
  have publish := published lib c.text p i op a b (by rwa [← stored_value a])
    (by rwa [← stored_value b]) hs access.1
  have publication := publish _ _ delivers
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro out returned
    have observed := mapDelivery delivers
      (fun _ h => congrArg Result.ok (h.1.1 out returned)) (fun _ h => congrArg Result.ok (h.1.1 out returned))
    exact ⟨emptyWideSlots, initial_slots, valid_initial,
      lift_publication (publish _ _ observed)⟩
  · intro returns
    exact exists_program_result publication content returns
      (fun _ h => h.1.2 ⟨returns.1, returns.2.1⟩) (fun _ h => h.1.2 ⟨returns.1, returns.2.1⟩)
  · intro out returned
    have observed := mapDelivery delivers (fun _ h => h.2.1 out returned) (fun _ h => h.2.1 out returned)
    exact ⟨emptyWideSlots, initial_slots, valid_initial,
      lift_publication (publish _ _ observed)⟩
  · intro returns
    exact exists_program_result publication content returns
      (fun _ h => h.2.2 ⟨returns.1, returns.2.1⟩) (fun _ h => h.2.2 ⟨returns.1, returns.2.1⟩)
  · intro out result returned projected
    have observed := mapDelivery delivers
      (accept' := fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
        Program.evaluate_value p = .ok (.Ok (.Number n)))
      (reject' := fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
        Program.evaluate_value p = .ok (.Err (.Diagnostic d)))
      (fun _ h => ⟨returned.trans (congrArg Result.ok (h.1.1 out returned)),
        projected.trans (congrArg Result.ok (h.2.1 result projected))⟩)
      (fun _ h => ⟨returned.trans (congrArg Result.ok (h.1.1 out returned)),
        projected.trans (congrArg Result.ok (h.2.1 result projected))⟩)
    exact ⟨emptyWideSlots, initial_slots, valid_initial,
      lift_publication (publish _ _ observed)⟩

def Checks.publishedFromWords : Prop :=
  StddevBoundary.ArithmeticCalls → Filter →
  PowerDiagnostics.Text → ∀ (p : Program) (i : Inputs p) (op : Str) (a b : Number),
    Fits 38 (RestatementView.value (stored a).1) → Fits 38 (RestatementView.value (stored b).1) →
    (scaleOf p.environment).val ≤ 38 →
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    ∀ accept reject,
      ProgramSum.Delivers compute p i op a b accept reject →
      publishesFromEmpty p i op a b accept reject

def Checks.observedFromWords : Prop :=
  SlotsTake → StddevBoundary.ArithmeticCalls → Filter →
  ProgramSum.Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → Fits 38 (BoundarySpec.value (stored a)) → Fits 38 (BoundarySpec.value (stored b)) →
    (scaleOf p.environment).val ≤ 38 →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (x = false → y = false → z = false → WithSteps p TwoSteps (ProgramContent p a b)) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin .Stddev) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ProgramReturns p a b) out (fun r => Full p i (builtinName (builtin .Stddev)) a b (.ok r)))

def Checks.contextFromWords : Prop :=
  SlotsTake → StddevBoundary.ArithmeticCalls → Filter →
  ProgramSum.Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → Fits 38 (BoundarySpec.value (stored a)) → Fits 38 (BoundarySpec.value (stored b)) →
    (scaleOf p.environment).val ≤ 38 → EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → WithSteps p TwoSteps (ProgramContent p a b)) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin .Stddev) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ProgramReturns p a b) out (fun r => Full p i (builtinName (builtin .Stddev)) a b (.ok r)))

def Checks.basicFromWords : Prop :=
  SlotsTake → StddevBoundary.ArithmeticCalls → Filter →
  ProgramSum.Contracts → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → Fits 38 (BoundarySpec.value (stored a)) → Fits 38 (BoundarySpec.value (stored b)) →
    (scaleOf p.environment).val ≤ 38 →
    WithSteps p TwoSteps (ProgramContent p a b) →
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin .Stddev) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (BothRun p i (builtinName (builtin .Stddev)) a b)

theorem publishedFromWords : Checks.publishedFromWords :=
  fun c filter => published ⟨StddevBoundary.contracts c, filter⟩

theorem observedFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords :=
  fun take c filter =>
    observed borrowed cloned rangeClone asRef take ⟨StddevBoundary.contracts c, filter⟩

theorem contextFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords :=
  fun take c filter =>
    context borrowed cloned rangeClone asRef take ⟨StddevBoundary.contracts c, filter⟩

theorem basicFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords :=
  fun take c filter =>
    basic borrowed cloned rangeClone asRef take ⟨StddevBoundary.contracts c, filter⟩

end
end Feelite.StddevEvaluation

#print axioms Feelite.StddevEvaluation.published
#print axioms Feelite.StddevEvaluation.observed
#print axioms Feelite.StddevEvaluation.context
#print axioms Feelite.StddevEvaluation.basic
#print axioms Feelite.StddevEvaluation.publishedFromWords
#print axioms Feelite.StddevEvaluation.observedFromWords
#print axioms Feelite.StddevEvaluation.contextFromWords
#print axioms Feelite.StddevEvaluation.basicFromWords
