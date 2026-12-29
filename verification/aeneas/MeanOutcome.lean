import PublicClassificationPremises
import BoundaryCallerPremises
import SumBoundary
import MeanDispatch
import AggregatePublication
import SumScalarRounding
import BoundaryDigits

namespace Feelite.MeanBoundary

open Aeneas Aeneas.Std RestatementView
open BoundarySpec (Span SlotOutcome)
open DecimalStorage (Fits)
open OperandCall.value (Value)
open feelite.number (Number WideSlots)
open feelite.feelite_decnum (DecimalScale)
open SumGroupsSpec (Group Decimal Arranged Converted)
open SumBandFoldSpec (total)
open DivisionSpec (exactValue decimalValue)
open MeanQuotientRunSpec (Divisor)
open DecimalMean (Rounded withinRange)
open AggregateTerms (Denominator)
open AggregateRestatement (toRational)
open SumBoundary (publishSum)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open PowerDiagnostics (range_error)

noncomputable section

def WidensScale : Prop :=
  ∀ x : U8, ∃ y, feelite.I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : ℤ)

structure Contracts : Prop extends SumBoundary.Contracts where
  increment : MeanDispatch.Increment
  widen : WidensScale
  pow : ∀ base exp, base.val ^ exp.val < feelite.Feelite.DivisionCorePremises.radix →
    ∃ y, feelite.Feelite.DivisionCorePremises.extracted.pow base exp = .ok y ∧ y.val = base.val ^ exp.val
  divideBranch : ∀ value,
    feelite.Feelite.DivisionCorePremises.extracted.branch value = feelite.Feelite.DivisionCorePremises.branchModel value
  divideResidual : feelite.Feelite.DivisionCorePremises.extracted.fromResidual none = .ok none
  borrow : feelite.Feelite.RadixCombineChecked.BorrowWord feelite.core.num.U64.borrowing_sub
  workspaceFirst : feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut
  zeros128 : ∀ x, ∃ z, feelite.Feelite.DivisionCorePremises.extracted.trailingZeros128 x = .ok z ∧
    DivisionCorePremises.TrailingZeros 128 x.val z.val
  wrappingPow64 : ∀ x n, ∃ y, feelite.Feelite.DivisionCorePremises.extracted.wrappingPow64 x n = .ok y ∧
    y.val = x.val ^ n.val % 2 ^ 64
  wrappingPow128 : ∀ x n, ∃ y, feelite.Feelite.DivisionCorePremises.extracted.wrappingPow128 x n = .ok y ∧
    y.val = x.val ^ n.val % 2 ^ 128

private theorem division_contracts (lib : Contracts) : feelite.Feelite.DivisionCorePremises.Contracts := by
  let classification := lib.digits.classification
  have division : BoundaryDigits.DivisionPremises := {
    fromU32Holds := classification.widening
    fromU8Holds := lib.widen
    carryingMulAddHolds := lib.mul
    powHolds := lib.pow
    branchHolds := lib.divideBranch
    fromResidualHolds := lib.divideResidual
    borrowingSubHolds := lib.borrow
    trailingZerosHolds := classification.trailing
    toI64Holds := lib.signedCast
    toU64Holds := lib.unsignedCast
    firstMutHolds := lib.workspaceFirst
    trailingZeros128Holds := lib.zeros128
    wrappingPow64Holds := lib.wrappingPow64
    wrappingPow128Holds := lib.wrappingPow128 }
  exact division.contracts classification.iteratorCmp classification.referenceOrd lib.operandSearch
    classification.bitWidth

def Answer (slots : WideSlots) (span : Span) (op : Str) (q : ℚ) (n s : ℕ)
    (run : SlotOutcome Value) : Prop :=
  ∃ k, Rounded q n s k ∧
    (withinRange q n s k → SumBoundary.Produces span op (decimalValue k (-(s : ℤ))) run) ∧
    (¬ withinRange q n s k → run = .ok (.Err (PowerDiagnostics.overflow span op), slots))

def PublishedAt (slots : WideSlots) (q : ℚ)
    (r : core.result.Result ExactDecimal feelite.feelite_decnum.fixed_exact.normalized.FixedExactError)
    (run : SlotOutcome Value) : Prop :=
  ∃ d, r = .Ok d ∧
    let choice := match d with
      | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
      | .Wide f => feelite.number.decimal_text.stored_number f
    Run (SelectsNarrow (toFixed d) ∨
        ∀ w, choice = .ok (some (.Wide w)) → StoreReturnsAt slots w) run
      (fun (out, next) => ValidSlots next ∧
        ∃ n, out = .Ok (.Number n) ∧ toRational (stored n) = q ∧
          BoundarySpec.Classified (stored n) ∧
          DivisionNormalizeCanonical.Canonical (SumLink.decimal (stored n).1))

def ResultOf.data : Prop :=
  PowerDiagnostics.Text →
  ∀ slots (xs ys : Group) (v : alloc.vec.Vec Decimal)
    (n : Divisor) (scale : DecimalScale) (span : Span) (op : Str),
    xs.length ≤ 2 ^ 20 → (∀ x ∈ xs, Fits 76 (exactValue x)) →
    Converted xs ys → Arranged ys v.val → Denominator n xs.length →
    ∃ total r k,
      StackExtract.eval.builtin_aggregate.expanded_sum (alloc.vec.Vec.deref v) (.Rounded n) =
        .ok total ∧ SumBoundary.expandedResult (.Rounded n) scale total = .ok r ∧
      Rounded (SumBandFoldSpec.total xs) xs.length scale.val k ∧
      let q := decimalValue k (-(scale.val : ℤ))
      let run := SumBoundary.finish slots (.Rounded n) scale span op total
      (¬ withinRange (SumBandFoldSpec.total xs) xs.length scale.val k ∨ ¬ Fits 76 q →
        run = .ok (.Err (PowerDiagnostics.overflow span op), slots)) ∧
      (withinRange (SumBandFoldSpec.total xs) xs.length scale.val k → Fits 76 q → ValidSlots slots →
        (∀ d, r = .Ok d → ¬ SelectsNarrow (toFixed d) → StoreValue) → PublishedAt slots q r run)

def Checks.data : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  Contracts → ResultOf.data

private theorem expanded_rounded (lib : Contracts)
    (xs ys : Group) (v : alloc.vec.Vec Decimal) (n : Divisor) (scale : DecimalScale)
    (size : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (converted : Converted xs ys) (ordered : Arranged ys v.val) (count : Denominator n xs.length) :
    ∃ last r k,
      StackExtract.eval.builtin_aggregate.expanded_sum (alloc.vec.Vec.deref v) (.Rounded n) =
        .ok (.Ok last) ∧ SumBoundary.expandedResult (.Rounded n) scale (.Ok last) = .ok r ∧
      Rounded (total xs) xs.length scale.val k ∧
      AggregatePublication.MeanPublication (total xs) xs.length scale.val k (-(scale.val : ℤ)) r := by
  obtain ⟨groups, kernel⟩ := AggregateCalls.contracts lib.arithmetic lib.fresh
  have compare : DivisionLimbQuotientNarrow.IterCmpPremise := by
    intro x y hx hy lx ly
    exact lib.arithmetic.iterCmp x y hx hy (lx.trans ly.symm)
  have arranged : Arranged ys (alloc.vec.Vec.deref v).val := by
    rw [show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val _ _]
    exact ordered
  rcases ExpandedSum.evaluate groups lib.abs (alloc.vec.Vec.deref v) (.Rounded n)
      size valid converted arranged with ⟨last, expanded, gs, os, ready, path⟩ | ⟨bad, _⟩
  · have prepared : DecimalMean.Prepared xs last n := ⟨⟨ys, _, gs, os, ready, path⟩, count⟩
    obtain ⟨i, get, val⟩ := lib.widen scale
    have bound : i.val ≠ IScalar.min .I32 := by
      rw [IScalar.min_IScalarTy_I32_eq, I32.min_eq, val]
      omega
    obtain ⟨target, neg, eq⟩ := DivisionProof.checked (IScalar.neg_step i bound)
    have negated : (-. i : Result I32) = .ok target := neg
    have targetVal : target.val = -(scale.val : ℤ) := by rw [eq, val]
    obtain ⟨k, raw, divided, best, stored⟩ :=
      DecimalMean.calculate groups kernel lib.view compare size valid prepared target targetVal
    have expandedCall :
        StackExtract.eval.builtin_aggregate.expanded_sum (alloc.vec.Vec.deref v) (.Rounded n) =
          .ok (.Ok last) := by
      simp only [StackExtract.eval.builtin_aggregate.expanded_sum, SumLink.expand, expanded, Std.bind_ok]
    have result : ∃ r, SumBoundary.expandedResult (.Rounded n) scale (.Ok last) = .ok r ∧
        AggregatePublication.MeanPublication (total xs) xs.length scale.val k (-(scale.val : ℤ)) r := by
      cases raw with
      | Err e =>
        cases e
        refine ⟨.Err .Unrepresentable, ?_, ?_⟩
        · simp only [SumBoundary.expandedResult, Std.bind_ok, feelite.feelite_decnum.DecimalScale.get,
            get, negated, StackExtract.feelite_decnum.fixed_division.mean_quotient.calculate,
            SumLink.calculate, divided, SumLink.convert]
        · exact AggregatePublication.for_mean _ _ _ _ _ _ stored _ (fun _ h => h)
      | Ok d =>
        obtain ⟨r, converted, observed⟩ :=
          AggregatePublication.for_mean _ _ _ _ _ _ stored _ (fun _ h => h)
        change StackExtract.aggregate_from_fixed (SumLink.fixed d) = .ok r at converted
        refine ⟨.Ok r, ?_, observed⟩
        simp only [SumBoundary.expandedResult, Std.bind_ok, feelite.feelite_decnum.DecimalScale.get,
          get, negated, StackExtract.feelite_decnum.fixed_division.mean_quotient.calculate,
          SumLink.calculate, divided, SumLink.convert, converted]
    obtain ⟨r, returned, correct⟩ := result
    exact ⟨last, r, k, expandedCall, returned, best, correct⟩
  · cases bad


theorem data : Checks.data := by
  intro digits option lib text slots xs ys v n scale span op size valid converted ordered count
  obtain ⟨last, r, k, expanded, returned, best, correct⟩ :=
    expanded_rounded lib xs ys v n scale size valid converted ordered count
  have storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
    ⟨fun _ => ⟨digits.classification.contracts, fun _ => digits.exponent trivial,
      digits.branch, digits.fromResidual⟩, option⟩
  obtain ⟨no, yes⟩ := AggregatePublication.mean_stored storage slots span op _ _ _ _ _ _ correct
  have finish : SumBoundary.finish slots (.Rounded n) scale span op (.Ok last) = publishSum slots span op r := by
    simp only [SumBoundary.finish, returned, Std.bind_ok]
  refine ⟨.Ok last, r, k, expanded, returned, best, ?_, ?_⟩
  · intro outside
    rw [finish, no outside]
    simp only [publishSum, range_error text, Std.bind_ok]
  · intro inside fits validSlots content
    rw [finish]
    obtain ⟨⟨d, rfl⟩, safe, runs⟩ := yes inside fits validSlots content
    exact ⟨d, rfl, safe, fun ready => runs fun x equal => by
      cases equal
      exact ready⟩

def MeanReturn (slots : WideSlots) (xs : Slice Value) (ns : List Number) (scale : DecimalScale)
    (span : Span) (op : Str) (run : SlotOutcome Value) : Prop :=
  (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    let sum := (ns.map (toRational ∘ stored)).sum
    ∃ k r, MeanDispatch.kernelMean xs scale = .ok r ∧ Rounded sum ns.length scale.val k ∧
      let q := decimalValue k (-(scale.val : ℤ))
      (¬ withinRange sum ns.length scale.val k ∨ ¬ Fits 76 q →
        run = .ok (.Err (PowerDiagnostics.overflow span op), slots)) ∧
      (withinRange sum ns.length scale.val k → Fits 76 q → ValidSlots slots →
        (∀ d, r = .Ok d → ¬ SelectsNarrow (toFixed d) → StoreValue) → PublishedAt slots q r run)

def ResultOf.average : Prop :=
  PowerDiagnostics.Text →
  ∀ slots (xs : Slice Value) (scale : DecimalScale) (span : Span) (op : Str) (ns : List Number),
    SumReader.Numbers xs ns → 0 < ns.length → ns.length ≤ 2 ^ 20 → scale.val ≤ 38 →
    (∀ n ∈ ns, Fits 76 (toRational (stored n))) →
    MeanReturn slots xs ns scale span op (MeanDispatch.mean slots xs scale span op)

namespace Checks

def average : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  Contracts → ResultOf.average


end Checks

open PowerDiagnostics (range_error)
open SumBoundary (mapped_reads mappedIterator)
open StackExtract.eval.builtin_aggregate (aggregate_sum)
open StackExtract.feelite_decnum.fixed_exact.sum (NarrowSum sum_by_width)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open private sumIterator sumProjection filterCopy mapCopy from SumBoundary
open private number_search from BoundaryFinalStatementTypes

private def ScalarRounded : Prop :=
  ∀ {I : Type} (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
      (copy : core.clone.Clone I) (it : I) (t : NarrowSum)
      (n : MeanQuotientRunSpec.Divisor) (count : Nat) (scale : DecimalScale),
    sum_by_width reader copy it = .ok (.Scalar t) →
    AggregateTerms.Denominator n count → 0 < count → scale.val ≤ 38 →
    ∃ k r, NarrowSum.rounded t n scale = .ok r ∧
      Rounded (SumByWidth.value t) count scale.val k ∧
      AggregatePublication.MeanPublication
        (SumByWidth.value t) count scale.val k (-(scale.val : ℤ)) r

private theorem scalar_rounded (lib : Contracts) : ScalarRounded := by
  intro I reader copy it total divisor count scale selected denominator positive scaleBound
  obtain ⟨word, rfl, get⟩ := denominator
  exact SumScalarRounding.rounded_stored_of (number_search lib.operandSearch)
    total divisor scale word get positive
    (SumScalarFinish.checked_half_even (division_contracts lib) scale scaleBound)

theorem kernel_mean (lib : Contracts) (input : Slice Value) (scale : DecimalScale)
    (ns : List Number) (numbers : SumReader.Numbers input ns)
    (pos : 0 < ns.length) (size : ns.length ≤ 2 ^ 20) (scaleBound : scale.val ≤ 38)
    (valid : ∀ n ∈ ns, Fits 76 (toRational (stored n)))
    (reads : WideReads ∨ ∀ n ∈ ns, IsNarrow n) :
    let sum := (ns.map (toRational ∘ stored)).sum
    ∃ k r, MeanDispatch.kernelMean input scale = .ok r ∧ Rounded sum ns.length scale.val k ∧
      AggregatePublication.MeanPublication sum ns.length scale.val k (-(scale.val : ℤ)) r := by
  have length : input.val.length = ns.length := by rw [numbers, List.length_map]
  obtain ⟨n, divisor, count⟩ :=
    (MeanDispatch.divisors lib.increment).2 input (by rw [length]; exact pos)
  rw [length] at count
  obtain ⟨source, it, sourceCall, same, rows⟩ := SumReader.read lib.filter input ns numbers
  change Result.ok source = Result.ok it at same
  cases Result.ok_injective same
  obtain ⟨copied, copyRun, copiedItems⟩ := lib.filterCopies source ns rows
  obtain ⟨mapped, refs, mapping, items, related⟩ := mapped_reads lib.toContracts copiedItems reads
  have refsLength : refs.length ≤ 2 ^ 20 := related.length_eq ▸ size
  obtain ⟨path, select, value⟩ := SumBoundary.by_width (number_search lib.operandSearch) mappedIterator mapCopy mapped ns refs items
    lib.mapCopies related refsLength
  let sum := (ns.map (toRational ∘ stored)).sum
  have kernel_call :
      MeanDispatch.kernelMean input scale =
        aggregate_sum sumIterator filterCopy input.len source (.Rounded n) scale := by
    simp only [MeanDispatch.kernelMean, SumDispatch.kernel, divisor, core.slice.Slice.iter,
      sourceCall, bind_tc_ok, Std.bind_ok]
  cases path with
  | Scalar total =>
    obtain ⟨k, r, returned, rounded, normal⟩ :=
      scalar_rounded lib mappedIterator mapCopy mapped total n ns.length scale select count pos scaleBound
    rw [value] at rounded normal
    have kernelReturned : MeanDispatch.kernelMean input scale = .ok r := by
      simp only [kernel_call, aggregate_sum, copyRun, mapping, select,
        returned, Std.bind_ok]
    exact ⟨k, r, kernelReturned, rounded, normal⟩
  | Expanded =>
    obtain ⟨groups, _⟩ := AggregateCalls.contracts lib.arithmetic lib.fresh
    obtain ⟨ys, v, prepare, converted, ordered⟩ :=
      SumReader.prepared lib.filter groups.1 lib.order input ns numbers reads
    have arranged : SumGroupsSpec.Arranged ys v.val := by
      simpa only [show SumLink.decimal = id from rfl, List.map_id] using ordered
    have raw_length : (SumReader.raw ns).length = ns.length := List.length_map _
    obtain ⟨last, r, k, expanded, normalized, rounded, conditions⟩ :=
      expanded_rounded lib _ ys v n scale (raw_length.trans_le size)
        (SumBoundary.valid_raw ns valid) converted arranged (by rwa [raw_length])
    rw [SumBoundary.total_raw, raw_length] at rounded conditions
    simp only [SumReader.prepare, core.slice.Slice.iter, bind_tc_eq, sourceCall, Std.bind_ok] at prepare
    change RootCall.eval.builtin_aggregate.prepare_terms (SumReader.reader SumDispatch.adapter)
      (Slice.len input) source = .ok v at prepare
    have kernelReturned : MeanDispatch.kernelMean input scale = .ok r := by
      rw [kernel_call]
      simp only [aggregate_sum, copyRun, mapping, select, Std.bind_ok]
      change Std.bind (RootCall.eval.builtin_aggregate.prepare_terms (SumReader.reader SumDispatch.adapter)
        (Slice.len input) source) _ = _
      rw [prepare, Std.bind_ok, expanded, Std.bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      change Std.bind
        (do
          let t ← feelite.feelite_decnum.DecimalScale.get scale
          let target ← -. t
          StackExtract.feelite_decnum.fixed_division.mean_quotient.calculate last target n)
        (fun raw => _) = _
      simp only [SumBoundary.expandedResult] at normalized
      simp only [core.result.Result.map,
        StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleFixedExactDecimalExactDecimal,
        StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleFixedExactDecimalExactDecimal.call_once,
        bind_tc_eq]
      refine (congrArg (Std.bind _) (funext fun raw => ?_)).trans normalized
      cases raw with
      | Ok d => rfl
      | Err e => cases e; rfl
    exact ⟨k, r, kernelReturned, rounded, conditions⟩

theorem average : Checks.average := by
  intro digits option lib text slots input scale span op ns numbers pos size scaleBound valid reads
  obtain ⟨k, r, call, best, correct⟩ :=
    kernel_mean lib input scale ns numbers pos size scaleBound valid reads
  have run : MeanDispatch.mean slots input scale span op = SumBoundary.publishSum slots span op r := by
    simp only [MeanDispatch.mean, call, Std.bind_ok]
  have storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
    ⟨fun _ => ⟨digits.classification.contracts, fun _ => digits.exponent trivial,
      digits.branch, digits.fromResidual⟩, option⟩
  obtain ⟨rejected, publication⟩ := AggregatePublication.mean_stored storage slots span op _ _ _ _ _ _ correct
  refine ⟨k, r, call, best, ?_, ?_⟩
  · intro outside
    rw [run, rejected outside]
    simp only [SumBoundary.publishSum, range_error text, Std.bind_ok]
  · intro inside fits viable content
    rw [run]
    obtain ⟨⟨d, rfl⟩, safe, returns⟩ := publication inside fits viable content
    exact ⟨d, rfl, safe, fun p => returns fun x eq => by cases eq; exact p⟩

end
end Feelite.MeanBoundary
