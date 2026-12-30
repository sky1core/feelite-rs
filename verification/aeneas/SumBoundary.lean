import PublicClassificationPremises
import BoundaryCallerPremises
import BoundaryFinalStatementTypes
import AggregateRestatement
import ExactSum
import MeanFinish
import BandGuard
import SignedSumAccumulatorSpec
import SumDispatch
import SumReader
import AggregatePublication
import OperandSumView
import SumScalarFinish

namespace Feelite.SumBoundary

noncomputable section

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open RestatementView (IsNarrow WideReads StoreValue ValidSlots SelectsNarrow toFixed)
open AggregateRestatement (toRational)
open PowerDiagnostics (Text overflow range_error)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_aggregate (aggregate_sum)
open RestatementView (Run)
open BoundarySpec (Span SlotOutcome)
open OperandCall.value (Value)
open feelite.number (WideSlots Number)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)

private abbrev filterCopy :=
  StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreCloneClone
    (StackExtract.core.slice.iter.Iter.Insts.CoreCloneClone Value) core.clone.CloneUnit

private abbrev sumIterator := (SumReader.reader SumDispatch.adapter).iteratorInst

private abbrev mapCopy :=
  StackExtract.core.iter.adapters.map.Map.Insts.CoreCloneClone filterCopy
    (aggregate_sum.closure.Insts.CoreCloneClone sumIterator filterCopy)

def FilterCopies : Prop :=
  IteratorItems.CloneYields filterCopy (SumReader.reader SumDispatch.adapter)

private abbrev sumProjection :=
  aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef sumIterator filterCopy

abbrev mappedIterator :=
  StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator sumIterator sumProjection

def MapCopies : Prop :=
  IteratorItems.CloneYields mapCopy (core.iter.traits.collect.IntoIterator.Blanket mappedIterator)

def MapYields {V I : Type}
    (reader : core.iter.traits.collect.IntoIterator V Number I)
    (project : core.ops.function.FnMut Unit Number ExactDecimalRef) : Prop :=
  ∀ (source : I) (xs : List Number) (refs : List ExactDecimalRef),
    IteratorItems.Yields reader source xs →
    List.Forall₂ (fun n ref => project.call_mut () n = .ok (ref, ())) xs refs →
    ∃ operands, StackExtract.core.iter.traits.iterator.Iterator.map.default
      reader.iteratorInst project source () = .ok operands ∧
      IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket
        (StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          reader.iteratorInst project)) operands refs

def Maps : Prop :=
  MapYields (SumReader.reader SumDispatch.adapter) sumProjection

open StackExtract.feelite_decnum.fixed_exact.sum (Alignment sum_by_width)

private theorem inspect_same_items {I : Type}
    (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (refs : List ExactDecimalRef) (it copied : I)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (copiedItems : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) copied refs) :
    Alignment.inspect reader copied = Alignment.inspect reader it := by
  suffices ∀ lo hi bits count,
      Alignment.inspect_loop reader copied lo hi bits count =
        Alignment.inspect_loop reader it lo hi bits count by
    unfold Alignment.inspect
    rw [this]
  induction refs generalizing it copied with
  | nil =>
    intro lo hi bits count
    obtain ⟨it', first⟩ := items
    obtain ⟨copied', second⟩ := copiedItems
    change reader.next it = .ok (none, it') at first
    change reader.next copied = .ok (none, copied') at second
    rw [Alignment.inspect_loop, loop.eq_1]
    conv_rhs => rw [Alignment.inspect_loop, loop.eq_1]
    simp only [Alignment.inspect_loop.body, first, second, Std.bind_ok, Std.uncurry_apply_pair]
  | cons head tail ih =>
    intro lo hi bits count
    obtain ⟨it', first, rest⟩ := items
    obtain ⟨copied', second, copiedRest⟩ := copiedItems
    change reader.next it = .ok (some head, it') at first
    change reader.next copied = .ok (some head, copied') at second
    rw [Alignment.inspect_loop, loop.eq_1]
    conv_rhs => rw [Alignment.inspect_loop, loop.eq_1]
    simp only [Alignment.inspect_loop.body, first, second, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [Std.bind_assoc]
    apply congrArg (Std.bind _)
    funext isZero
    split
    · simpa only [Std.bind_ok, Alignment.inspect_loop, Alignment.inspect_loop.body] using
        ih it' copied' rest copiedRest lo hi bits count
    · simp only [Std.bind_assoc]
      apply congrArg (Std.bind _)
      funext ⟨words, exponent, negative⟩
      simp only [Std.lift, Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc]
      apply congrArg (Std.bind _)
      funext width
      simpa only [Alignment.inspect_loop, Alignment.inspect_loop.body, Std.bind_ok, Std.lift] using
        ih it' copied' rest copiedRest (core.cmp.impls.OrdI64.min lo exponent)
          (core.cmp.impls.OrdI64.max hi exponent) (core.cmp.impls.OrdU32.max bits width)
          (core.num.Usize.saturating_add count 1#usize)

theorem by_width {I : Type}
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef) (copy : core.clone.Clone I)
    (it : I) (ns : List Number) (refs : List ExactDecimalRef)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (copies : IteratorItems.CloneYields copy (core.iter.traits.collect.IntoIterator.Blanket reader))
    (relation : OperandSumView.Operands ns refs) (bounded : refs.length ≤ 2 ^ 20) :
    ∃ path, sum_by_width reader copy it = .ok path ∧
      match path with
      | .Scalar t => SumByWidth.value t = (ns.map (toRational ∘ RestatementView.stored)).sum
      | .Expanded => True := by
  obtain ⟨copied, copyRun, copiedItems⟩ := copies it refs items
  let identity : core.clone.Clone I := { clone := Result.ok }
  obtain ⟨path, run, value, _⟩ :=
    OperandSumView.by_width search reader identity it ns refs items rfl relation bounded
  refine ⟨path, ?_, ?_⟩
  · unfold sum_by_width at run ⊢
    simpa only [copyRun, identity, Std.bind_ok, inspect_same_items reader refs it copied items copiedItems] using run
  · cases path with
    | Scalar _ => exact value.2
    | Expanded => trivial

theorem total_raw (xs : List Number) :
    SumBandFoldSpec.total (SumReader.raw xs) = (xs.map (toRational ∘ RestatementView.stored)).sum := by
  simp only [SumBandFoldSpec.total, SumReader.raw, List.map_map]
  congr 1
  apply List.map_congr_left
  intro n _
  exact SumLink.decimal_value (RestatementView.stored n).1

theorem valid_raw (xs : List Number) (each : ∀ n ∈ xs, Fits 76 (toRational (RestatementView.stored n))) :
    ∀ d ∈ SumReader.raw xs, Fits 76 (DivisionSpec.exactValue d) := by
  intro d member
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp member
  simpa only [Function.comp_apply, SumLink.decimal_value, toRational] using each n hn

structure Contracts : Prop where
  filter : SumReader.Filter
  filterCopies : FilterCopies
  mapCopies : MapCopies
  maps : Maps
  operandSearch : BoundaryFinalStatementTypes.OperandSearch
  digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True
  order : AggregateTerms.Sorts AggregateTerms.sortBy
  abs : BandGuard.Abs
  arithmetic : SampleRatioLeaves.Arithmetic
  view : MeanFinish.Scratch
  fresh : SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty
  signedCast : feelite.Feelite.DecimalNormalization.NormalizeSignedCast
  unsignedCast : feelite.Feelite.DecimalNormalization.NormalizeUnsignedCast
  mul : feelite.Feelite.ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite.core.num.U64.carrying_mul_add
  first : feelite.Feelite.ExactDecimalArithmeticPremises.FirstMutPremise feelite.core.slice.Slice.first_mut

theorem mapped_operands {V I : Type}
    (reader : core.iter.traits.collect.IntoIterator V Number I) (copy : core.clone.Clone I)
    (search : BoundaryFinalStatementTypes.OperandSearch)
    (maps : MapYields reader
      (aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef
        reader.iteratorInst copy))
    {source : I} {ns : List Number}
    (input : IteratorItems.Yields reader source ns)
    (reads : WideReads ∨ ∀ n ∈ ns, IsNarrow n) :
    let project := aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef
      reader.iteratorInst copy
    let mapped := StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      reader.iteratorInst project
    ∃ operands refs,
      StackExtract.core.iter.traits.iterator.Iterator.map.default reader.iteratorInst project source () =
        .ok operands ∧
      IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket mapped) operands refs ∧
      OperandSumView.Operands ns refs := by
  let project := aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef
    reader.iteratorInst copy
  have each (n : Number) (member : n ∈ ns) :
      ∃ ref, project.call_mut () n = .ok (ref, ()) ∧
        RestatementView.operand (RestatementView.stored n).1 = .ok ref := by
    obtain ⟨ref, ret⟩ := BoundaryFinalStatementTypes.operand_returns search (RestatementView.stored n).1
    have call := BoundaryFinalStatementTypes.operand_of_search search n
      (fun narrow => reads.resolve_right (fun all => narrow (all n member)))
    refine ⟨ref, ?_, ret⟩
    simp only [project,
      aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef,
      aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef.call_mut,
      call, ret, Std.bind_ok]
  have operands (xs : List Number) (subset : ∀ n ∈ xs, n ∈ ns) :
      ∃ refs, List.Forall₂ (fun n ref => project.call_mut () n = .ok (ref, ())) xs refs ∧
        List.Forall₂ (fun n ref => RestatementView.operand (RestatementView.stored n).1 = .ok ref) xs refs := by
    induction xs with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons n tl ih =>
      obtain ⟨ref, step, ready⟩ := each n (subset n (List.mem_cons_self ..))
      obtain ⟨refs, call, related⟩ := ih fun x hx => subset x (List.mem_cons_of_mem n hx)
      exact ⟨ref :: refs, .cons step call, .cons ready related⟩
  obtain ⟨refs, calls, related⟩ := operands ns fun _ h => h
  obtain ⟨mapped, made, yields⟩ := maps source ns refs input calls
  exact ⟨mapped, refs, made, yields, related⟩

theorem mapped_reads (lib : Contracts) {source : SumReader.Filtered} {ns : List Number}
    (input : IteratorItems.Yields (SumReader.reader SumDispatch.adapter) source ns)
    (reads : WideReads ∨ ∀ n ∈ ns, IsNarrow n) :
    ∃ operands refs,
      StackExtract.core.iter.traits.iterator.Iterator.map.default sumIterator sumProjection source () =
        .ok operands ∧
      IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket mappedIterator) operands refs ∧
      List.Forall₂ (fun n ref => RestatementView.operand (RestatementView.stored n).1 = .ok ref) ns refs :=
  mapped_operands (SumReader.reader SumDispatch.adapter) filterCopy lib.operandSearch lib.maps input reads

def SumFor (post : WideSlots → Slice Value → DecimalScale → Span → Str → List Number → Prop) : Prop :=
  Text →
  ∀ (slots : WideSlots) (values : Slice Value) (scale : DecimalScale) (span : Span) (op : Str)
    (xs : List Number),
    SumReader.Numbers values xs → xs.length ≤ 2 ^ 20 →
    (∀ n ∈ xs, Fits 76 (toRational (RestatementView.stored n))) →
    post slots values scale span op xs

def SumReturn (slots : WideSlots) (xs : Slice Value) (scale : DecimalScale)
    (span : Span) (op : Str) (ns : List Number) (run : SlotOutcome Value) : Prop :=
  (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
  let q := (ns.map (toRational ∘ RestatementView.stored)).sum
  ((∃ d, SumDispatch.kernel xs .Exact scale = .ok (.Ok d)) →
    BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
  (¬ Fits 76 q → run = .ok (.Err (overflow span op), slots)) ∧
  (Fits 76 q →
    ∃ d, SumDispatch.kernel xs .Exact scale = .ok (.Ok d) ∧
      (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
        PublishedAt slots q (.Ok d) run))

def ResultOf.calculated : Prop :=
  SumFor fun slots xs scale span op ns =>
    SumReturn slots xs scale span op ns (SumDispatch.sum slots xs scale span op)

def EvalSum (slots : WideSlots) (xs : Slice Value) (scale : DecimalScale)
    (span : Span) (op : Str) : SlotOutcome Value :=
  StackExtract.eval.builtin_aggregate.evaluate slots (.Numeric .Sum xs) scale span op

def ResultOf.evaluate : Prop :=
  SumFor fun slots xs scale span op ns =>
    let run := EvalSum slots xs scale span op
    if ns.length = 0 then run = .ok (.Ok .Null, slots)
    else SumReturn slots xs scale span op ns run


def ResultOf.delivered : Prop :=
  Text → SumArguments.Backing → SumDispatch.Transpose →
  ∀ (s t : Evaluation) (span : Span) (op : Str)
    (args : BuiltinArguments) (inputs : Slice Value) (xs : List Number) (units : Usize),
    SumArguments.request span op args = .Ok inputs →
    SumDispatch.cost args.values = .ok units →
    PowerBudgetExtract.eval.account_data s span op units = .ok (.Ok (), t) →
    SumReader.Numbers inputs xs → xs.length ≤ 2 ^ 20 → (∀ n ∈ xs, Fits 76 (toRational (RestatementView.stored n))) →
    let run := eval_builtin_values s span SumDispatch.function op args
    if xs.length = 0 then run = .ok (.Ok .Null, t)
    else
      SumReturn t.wide_slots inputs t.automatic_scale span op xs
        (do let (out, next) ← run; .ok (out, next.wide_slots)) ∧
      (∀ out next, run = .ok (out, next) → next = { t with wide_slots := next.wide_slots })


def FromWords (goal : Prop) : Prop :=
  SumReader.Filter → FilterCopies → MapCopies → Maps → BoundaryFinalStatementTypes.OperandSearch →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → AggregateTerms.Sorts AggregateTerms.sortBy →
  BandGuard.Abs → AggregateArithmetic.Calls → MeanFinish.Scratch →
  SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty →
  feelite.Feelite.DecimalNormalization.NormalizeSignedCast →
  feelite.Feelite.DecimalNormalization.NormalizeUnsignedCast →
  feelite.Feelite.ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite.core.num.U64.carrying_mul_add →
  feelite.Feelite.ExactDecimalArithmeticPremises.FirstMutPremise feelite.core.slice.Slice.first_mut → goal


open SumReader (Numbers)

theorem evaluate_of_calculated (calculation : ResultOf.calculated) : ResultOf.evaluate := by
  intro text slots xs scale span op ns numbers size each
  have len : xs.val.length = ns.length := by rw [numbers, List.length_map]
  dsimp only
  rw [EvalSum, SumDispatch.selection, len]
  split
  · rfl
  · exact calculation text slots xs scale span op ns numbers size each

theorem delivered_of_calculated (calculation : ResultOf.calculated) : ResultOf.delivered := by
  intro text access transpose s t span op args inputs ns units accepted count paid numbers size each
  have len : inputs.val.length = ns.length := by rw [numbers, List.length_map]
  have run := SumDispatch.dispatch text access transpose s span op args
  rw [accepted] at run
  simp only [count, paid, Std.bind_ok, Std.uncurry_apply_pair, len] at run
  dsimp only
  simp only [SumDispatch.function, run]
  split
  · rfl
  · constructor
    · have projection :
        (do
          let (out, next) ← (do
            let (reply, slots) ← SumDispatch.sum t.wide_slots inputs t.automatic_scale span op
            .ok (reply, { t with wide_slots := slots }))
          .ok (out, next.wide_slots)) =
        SumDispatch.sum t.wide_slots inputs t.automatic_scale span op := by
        simp only [Std.bind_assoc]
        have identity : (fun (x : BoundarySpec.Outcome OperandCall.value.Value × feelite.number.WideSlots) => do
            let (out, next) ← (let (reply, slots) := x
              Result.ok (reply, { t with wide_slots := slots }))
            .ok (out, next.wide_slots)) = Result.ok := by
          funext ⟨out, slots⟩
          exact bind_tc_ok _ _
        exact (congrArg (Std.bind _) identity).trans (Std.bind_pure _)
      rw [projection]
      exact calculation text t.wide_slots inputs t.automatic_scale span op ns numbers size each
    · intro reply next returned
      obtain ⟨⟨out, slots⟩, _, h⟩ := NumberStorageProof.bind_returned returned
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rfl

theorem delivery_of_calculation (calculation : Contracts → ResultOf.calculated) :
    Contracts → ResultOf.calculated ∧ ResultOf.evaluate ∧ ResultOf.delivered :=
  fun lib => ⟨calculation lib, evaluate_of_calculated (calculation lib),
    delivered_of_calculated (calculation lib)⟩

theorem viaWords {goal : Prop} (body : Contracts → goal) : FromWords goal :=
  fun filter filterCopies mapCopies maps operandSearch digits order abs base view fresh signedCast unsignedCast mul first =>
    body ⟨filter, filterCopies, mapCopies, maps, operandSearch, digits, order, abs,
      AggregateArithmetic.arithmetic base, view, fresh, signedCast, unsignedCast, mul, first⟩

namespace Checks

def calculated : Prop := Contracts → ResultOf.calculated
def evaluate : Prop := Contracts → ResultOf.evaluate
def delivered : Prop := Contracts → ResultOf.delivered
def fromWords : Prop :=
  FromWords (ResultOf.calculated ∧ ResultOf.evaluate ∧ ResultOf.delivered)

end Checks

open private number_search from BoundaryFinalStatementTypes
open StackExtract.feelite_decnum.fixed_exact.sum (NarrowSum)

def ScalarExact : Prop :=
  ∀ {I : Type} (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
      (copy : core.clone.Clone I) (it : I) (t : NarrowSum),
    sum_by_width reader copy it = .ok (.Scalar t) →
    ∃ r, NarrowSum.exact t = .ok r ∧ StoredView (SumByWidth.value t) r

private theorem scalar_exact (lib : Contracts) : ScalarExact := by
  intro I reader copy it total selected
  exact SumScalarFinish.exact_stored
    ⟨lib.digits.classification.widening, lib.signedCast, lib.unsignedCast,
      lib.digits.classification.trailing, lib.mul, lib.first⟩ total

private theorem kernel_of_scalar (scalar : ScalarExact)
    (lib : Contracts) (xs : Slice Value) (ns : List Number) (scale : DecimalScale)
    (numbers : SumReader.Numbers xs ns) (size : ns.length ≤ 2 ^ 20)
    (each : ∀ n ∈ ns, Fits 76 (toRational (RestatementView.stored n)))
    (reads : WideReads ∨ ∀ n ∈ ns, IsNarrow n) :
    ∃ r, SumDispatch.kernel xs .Exact scale = .ok r ∧
      StoredView (ns.map (toRational ∘ RestatementView.stored)).sum r := by
  obtain ⟨source, it, start, iterator, yields⟩ := SumReader.read lib.filter xs ns numbers
  change Result.ok source = Result.ok it at iterator
  cases Result.ok_injective iterator
  obtain ⟨copied, copyRun, copiedItems⟩ := lib.filterCopies source ns yields
  obtain ⟨ops, refs, made, mapped, related⟩ := mapped_reads lib copiedItems reads
  obtain ⟨path, selected, correct⟩ := by_width (number_search lib.operandSearch) mappedIterator mapCopy ops ns refs mapped
    lib.mapCopies related (related.length_eq ▸ size)
  simp only [SumDispatch.kernel, core.slice.Slice.iter, Std.bind_ok, start, aggregate_sum,
    copyRun, made, selected]
  cases path with
  | Scalar t =>
    obtain ⟨r, call, result⟩ := scalar mappedIterator mapCopy ops t selected
    exact ⟨r, call, correct ▸ result⟩
  | Expanded =>
    obtain ⟨groups, premises⟩ := AggregateCalls.contracts lib.arithmetic lib.fresh
    obtain ⟨ys, v, prep, converted, ordered⟩ := SumReader.prepared lib.filter groups.1 lib.order xs ns numbers reads
    simp only [SumReader.prepare, core.slice.Slice.iter, bind_tc_eq, Std.bind_ok, start] at prep
    rw [prep, Std.bind_ok]
    have arranged : SumGroupsSpec.Arranged ys (alloc.vec.Vec.deref v).val := by
      rw [show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val _ _]
      simpa only [show SumLink.decimal = id from rfl, List.map_id] using ordered
    have valid := valid_raw ns each
    have len : (SumReader.raw ns).length ≤ 2 ^ 20 := by simpa only [SumReader.raw, List.length_map] using size
    rw [← total_raw]
    rcases ExactSum.paths groups lib.abs premises lib.view _ len valid converted arranged with
      ⟨last, expanded, _, raw, store, observation⟩ | ⟨stop, outside⟩
    · simp only [StackExtract.eval.builtin_aggregate.expanded_sum, SumLink.expand, expanded, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, StackExtract.feelite_decnum.wide.mean.store_sum,
        SumLink.store, store]
      cases raw with
      | Err err =>
        cases err
        exact ⟨_, rfl, observation⟩
      | Ok d =>
        obtain ⟨exact, returned, correct⟩ :=
          AggregatePublication.for_stored _ (.Ok (.Wide d)) observation _ (fun _ h => h)
        change StackExtract.aggregate_from_fixed (SumLink.fixed d) = .ok exact at returned
        exact ⟨_, by simp only [SumLink.convert, bind_tc_ok, core.result.Result.map,
          StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleFixedExactDecimalExactDecimal,
          StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleFixedExactDecimalExactDecimal.call_once,
          returned], correct⟩
    · refine ⟨.Err .Unrepresentable, ?_, outside⟩
      simp only [StackExtract.eval.builtin_aggregate.expanded_sum, SumLink.expand, stop,
        Std.bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem calculated : Checks.calculated := by
  intro lib text slots xs scale span op ns numbers size each reads
  dsimp only
  intro option
  obtain ⟨r, call, result⟩ := kernel_of_scalar (scalar_exact lib) lib xs ns scale numbers size each reads
  have run : SumDispatch.sum slots xs scale span op = publishSum slots span op r := by
    simp only [SumDispatch.sum, call, Std.bind_ok]
  rw [run]
  cases r with
  | Err e =>
    cases e
    refine ⟨fun _ => ?_, fun fits => False.elim (result (DecimalSum.machine_fits fits))⟩
    simp only [publishSum, range_error text, Std.bind_ok]
  | Ok d =>
    have storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
      ⟨fun _ => ⟨lib.digits.classification.contracts, fun _ => lib.digits.exponent trivial,
        lib.digits.branch, lib.digits.fromResidual⟩, option ⟨d, call⟩⟩
    obtain ⟨rejected, published⟩ := AggregatePublication.stored storage slots span op _ (.Ok d) result
    constructor
    · intro outside
      rw [rejected outside]
      simp only [publishSum, range_error text, Std.bind_ok]
    · intro fits
      refine ⟨d, call, fun valid value => ?_⟩
      exact published fits valid (fun a eq => by cases eq; exact value)

theorem evaluate : Checks.evaluate :=
  fun lib => evaluate_of_calculated (calculated lib)

theorem delivered : Checks.delivered :=
  fun lib => delivered_of_calculated (calculated lib)

theorem fromWords : Checks.fromWords :=
  viaWords (delivery_of_calculation calculated)


end
end Feelite.SumBoundary
