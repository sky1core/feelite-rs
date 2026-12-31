import PublicClassificationPremises
import BoundaryCallerPremises
import MeanDispatch
import MeanBoundary
import MedianReader
import AggregatePublication
import ExactStack
import RoundedPowerDriverProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.MeanBoundary

noncomputable section

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open NumberStorageProof (bind_returned)
open private placed_slots from RoundedPowerDriverProof
open BoundarySpec (Span SlotOutcome)
open DecimalStorage (Fits)
open DivisionSpec (decimalValue)
open private arrayReader arrayCopy arrayMapped arrayMappedCopy from MeanBoundary
open private scalar_rounded expanded_rounded from MeanOutcome
open private number_search from BoundaryFinalStatementTypes
open StackExtract.eval.builtin_aggregate (aggregate_sum)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_aggregate (evaluate median_pair)
open feelite.number (WideSlots Number)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open SumBoundary (publishSum)
open AggregatePublication (MeanPublication)

structure DivisionCalls : Prop where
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

theorem DivisionCalls.contracts (division : DivisionCalls) (sum : SumBoundary.Contracts)
    (increment : MeanDispatch.Increment) (widen : WidensScale) : Contracts :=
  ⟨sum, increment, widen, division.pow, division.divideBranch, division.divideResidual,
    division.borrow, division.workspaceFirst, division.zeros128, division.wrappingPow64, division.wrappingPow128⟩

structure MedianContracts : Prop extends toMean : Contracts where
  compare : NumberMagnitude.Contracts
  array : MedianReader.ArrayRead
  arrayCopies : MedianReader.ArrayCopies
  arrayMaps : ArrayMaps
  arrayMapCopies : ArrayMapCopies

def CenterPublication (xs : Slice Value) (ns : List Number) (vs : List StoredValue)
    (scale : DecimalScale) (check : ℚ → Int → Prop → core.result.Result ExactDecimal FixedExactError → Prop) : Prop :=
  ∃ high low h l k r, median_pair xs = .ok (high, some low) ∧
    Selected ns vs high (some low) ∧ ReadPair high (some low) h (some l) ∧
    Middle (vs.map toRational) h (some l) ∧
    let q := toRational l + toRational h
    let target := -(scale.val : ℤ)
    MeanDispatch.medianEvenKernel low high scale = .ok r ∧
    DecimalMean.Rounded q 2 scale.val k ∧ MeanPublication q 2 scale.val k target r ∧
    check (decimalValue k target) k (DecimalMean.withinRange q 2 scale.val k) r

def EvenInputs (check : WideSlots → Slice Value → List Number → List StoredValue →
    DecimalScale → Span → Str → Prop) : Prop :=
  MedianContracts →
  ∀ slots (xs : Slice Value) ns vs scale span op,
    xs.val = ns.map Value.Number → vs = ns.map stored →
    0 < ns.length → ns.length % 2 = 0 → scale.val ≤ 38 → (∀ v ∈ vs, Fits 76 (toRational v)) →
    check slots xs ns vs scale span op

def Checks.even : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  EvenInputs fun slots xs ns vs scale span op =>
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    MedianPair.SelectionContracts → MedianPair.LeftMax →
    CenterPublication xs ns vs scale fun q _ within r =>
      let run := MeanDispatch.median slots xs scale span op
      (∀ state : Evaluation, state.wide_slots = slots → state.automatic_scale = scale →
        evaluate state (.Numeric .Median xs) span op = SumDispatch.with_slots state run) ∧
      (¬ within ∨ ¬ Fits 76 q → run = publishSum slots span op (.Err .Unrepresentable)) ∧
      (within → Fits 76 q → ValidSlots slots →
        (∀ d, r = .Ok d → ¬ SelectsNarrow (toFixed d) → StoreValue) → PublishedAt slots q r run)

def TracksMedianDelivery (xs : Slice Value) (scale : DecimalScale) (span : Span) (op : Str) : Prop :=
  ∀ (s t next : Evaluation) (args : BuiltinArguments) (units : Usize) out,
    SumArguments.Backing → SumDispatch.Transpose →
    SumArguments.request span op args = .Ok (some xs) →
    SumDispatch.cost args.values = .ok units →
    PowerBudgetExtract.eval.account_data s span op units = .ok (.Ok (), t) →
    t.automatic_scale = scale →
    evaluate t (.Numeric .Median xs) span op = .ok (out, next) →
    (eval_builtin_values s span (.Regular (.Aggregate (.Numeric .Median))) op args =
        .ok (out, next)) ∧
    (ValidSlots t.wide_slots → ValidSlots next.wide_slots)

def MedianDeliveryFor (check : WideSlots → Slice Value → List Number → List StoredValue →
    DecimalScale → Span → Str → Prop) : Prop :=
  MedianContracts → PowerDiagnostics.Text →
  ∀ (state : Evaluation) (xs : Slice Value) ns vs span op,
    xs.val = ns.map Value.Number → vs = ns.map stored →
    ns.length % 2 = 0 → (∀ v ∈ vs, Fits 76 (toRational v)) →
    let scale := state.automatic_scale
    TracksMedianDelivery xs scale span op ∧
    if ns.length = 0 then evaluate state (.Numeric .Median xs) span op = .ok (.Ok .Null, state)
    else evaluate state (.Numeric .Median xs) span op =
        SumDispatch.with_slots state (MeanDispatch.median state.wide_slots xs scale span op) ∧
      (scale.val ≤ 38 → check state.wide_slots xs ns vs scale span op)

def Checks.medianDelivered : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  MedianDeliveryFor fun slots xs ns vs scale span op =>
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    MedianPair.SelectionContracts → MedianPair.LeftMax →
    CenterPublication xs ns vs scale fun q _ within r =>
      let run := MeanDispatch.median slots xs scale span op
      (¬ within ∨ ¬ Fits 76 q → run = publishSum slots span op (.Err .Unrepresentable)) ∧
      (within → Fits 76 q → ValidSlots slots →
        (∀ d, r = .Ok d → ¬ SelectsNarrow (toFixed d) → StoreValue) → PublishedAt slots q r run)


private theorem publish_valid_slots {slots next : WideSlots} {span : Span} {op : Str}
    {r : core.result.Result ExactDecimal FixedExactError} {out : BoundarySpec.Outcome Value}
    (returned : publishSum slots span op r = .ok (out, next))
    (valid : ValidSlots slots) : ValidSlots next := by
  cases r with
  | Err e =>
    cases e
    simp only [publishSum] at returned
    obtain ⟨_, _, tail⟩ := bind_returned returned
    cases Result.ok_injective tail
    exact valid
  | Ok d =>
    simp only [publishSum] at returned
    obtain ⟨⟨result, after⟩, storedCall, tail⟩ := bind_returned returned
    simp only [Std.uncurry_apply_pair] at tail
    cases Result.ok_injective tail
    unfold feelite.eval.numeric.store_exact at storedCall
    obtain ⟨_, _, choice⟩ := bind_returned storedCall
    obtain ⟨r, _, afterOption⟩ := bind_returned choice
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at afterOption
      obtain ⟨_, _, tail⟩ := bind_returned afterOption
      cases Result.ok_injective tail
      exact valid
    | Ok storage =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at afterOption
      obtain ⟨⟨n, _⟩, placed, tail⟩ := bind_returned afterOption
      simp only [Std.uncurry_apply_pair] at tail
      cases Result.ok_injective tail
      exact placed_slots storage slots valid placed

private theorem median_valid_slots {slots next : WideSlots} {xs : Slice Value} {scale : DecimalScale}
    {span : Span} {op : Str} {out : BoundarySpec.Outcome Value}
    (returned : MeanDispatch.median slots xs scale span op = .ok (out, next))
    (valid : ValidSlots slots) : ValidSlots next := by
  unfold MeanDispatch.median at returned
  obtain ⟨⟨hi, lo⟩, _, tail⟩ := bind_returned returned
  simp only [Std.uncurry_apply_pair] at tail
  cases lo with
  | none =>
    obtain ⟨_, _, done⟩ := bind_returned tail
    cases Result.ok_injective done
    exact valid
  | some lo =>
    obtain ⟨_, _, done⟩ := bind_returned tail
    exact publish_valid_slots done valid

private theorem tracked_call {kind : OutcomeCall.syntax.names.NumericAggregate} {compute : SumDispatch.Calculation}
    (text : PowerDiagnostics.Text) (dispatch : MeanDispatch.Dispatch kind compute)
    (selected : MeanDispatch.Selected kind compute) (xs : Slice Value)
    (span : Span) (op : Str) (s t next : Evaluation)
    (args : BuiltinArguments) (units : Usize) (out : BoundarySpec.Outcome Value)
    (backing : SumArguments.Backing) (transpose : SumDispatch.Transpose)
    (bound : SumArguments.request span op args = .Ok (some xs))
    (cost : SumDispatch.cost args.values = .ok units)
    (paid : PowerBudgetExtract.eval.account_data s span op units = .ok (.Ok (), t))
    (returned : evaluate t (.Numeric kind xs) span op = .ok (out, next)) :
    eval_builtin_values s span (.Regular (.Aggregate (.Numeric kind))) op args = .ok (out, next) := by
  rw [dispatch text backing transpose s span op args, bound]
  simp only [cost, paid, Std.bind_ok, Std.uncurry_apply_pair]
  rw [selected t xs span op] at returned
  exact returned

private theorem tracksMedian (text : PowerDiagnostics.Text) (xs : Slice Value)
    (scale : DecimalScale) (span : Span) (op : Str) : TracksMedianDelivery xs scale span op := by
  intro s t next args units out backing transpose bound count paid _ returned
  refine ⟨tracked_call text MeanDispatch.medianDispatch MeanDispatch.middle_selection
    xs span op s t next args units out backing transpose bound count paid returned, ?_⟩
  intro valid
  rw [MeanDispatch.middle_selection] at returned
  by_cases empty : xs.val.length = 0
  · rw [ite_eq_left empty] at returned
    cases Result.ok_injective returned
    exact valid
  · rw [ite_eq_right empty, SumDispatch.with_slots] at returned
    obtain ⟨⟨_, slots⟩, calculated, built⟩ := bind_returned returned
    simp only [Std.uncurry_apply_pair] at built
    cases Result.ok_injective built
    exact median_valid_slots calculated valid

private theorem even_kernel (lib : MedianContracts) (low high : Number) (scale : DecimalScale)
    (scaleBound : scale.val ≤ 38) (loFit : Fits 76 (toRational (stored low)))
    (hiFit : Fits 76 (toRational (stored high))) (reads : WideReads ∨ IsNarrow low ∧ IsNarrow high) :
    ∃ k r, MeanDispatch.medianEvenKernel low high scale = .ok r ∧
      DecimalMean.Rounded (toRational (stored low) + toRational (stored high)) 2 scale.val k ∧
      MeanPublication (toRational (stored low) + toRational (stored high)) 2 scale.val k
        (-(scale.val : ℤ)) r := by
  let ns := [low, high]
  let numbers := Array.make 2#usize ns (by rfl)
  have input : AggregateTerms.Reads (SumLink.source MedianReader.array) numbers ns := lib.array numbers
  obtain ⟨rows, into, yields⟩ := input
  change MedianReader.array.into_iter numbers = .ok rows at into
  obtain ⟨copied, clone, copiedItems⟩ := lib.arrayCopies rows ns yields
  have reading : WideReads ∨ ∀ n ∈ ns, IsNarrow n := reads.imp_right (by
    intro widths n member
    rcases List.mem_pair.mp member with rfl | rfl
    · exact widths.1
    · exact widths.2)
  obtain ⟨operands, refs, mapping, items, related⟩ :=
    SumBoundary.mapped_operands MedianReader.array arrayCopy lib.operandSearch lib.arrayMaps copiedItems reading
  have size : refs.length ≤ 2 ^ 20 := related.length_eq ▸ (show 2 ≤ 2 ^ 20 by decide)
  obtain ⟨path, select, value⟩ := SumBoundary.by_width (number_search lib.operandSearch)
    arrayMapped arrayMappedCopy operands ns refs items lib.arrayMapCopies related size
  obtain ⟨divisor, countCall, count⟩ := (MeanDispatch.divisors lib.increment).1
  have run : MeanDispatch.medianEvenKernel low high scale =
      aggregate_sum arrayReader arrayCopy 2#usize rows (.Rounded divisor) scale := by
    unfold MeanDispatch.medianEvenKernel
    rw [show BinaryExtract.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 2#usize [low, high] (by rfl)) = .ok rows from into]
    simp only [Std.bind_ok]
    rw [← Std.bind_assoc]
    rw [show Std.bind StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN
      (fun n => StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add n 1#u64) =
        .ok divisor from countCall, Std.bind_ok]
  rw [run]
  simp only [aggregate_sum, clone, mapping, select, Std.bind_ok]
  have total : (ns.map (toRational ∘ stored)).sum =
      toRational (stored low) + toRational (stored high) := by simp [ns]
  cases path with
  | Scalar scalar =>
    obtain ⟨k, r, rounded, best, normal⟩ :=
      scalar_rounded lib.toMean arrayMapped arrayMappedCopy operands scalar divisor 2 scale select count (by decide) scaleBound
    exact ⟨k, r, rounded, (value.trans total) ▸ best, (value.trans total) ▸ normal⟩
  | Expanded =>
    have original : AggregateTerms.Reads (core.iter.traits.collect.IntoIterator.Blanket arrayReader) rows ns :=
      ⟨rows, rfl, yields⟩
    obtain ⟨ys, v, prepare, converted, ordered⟩ :=
      AggregateTerms.prepare_with_padding (MeanGrouping.padding lib.arithmetic.shared) lib.order original 2#usize rfl reading
    have valid : ∀ n ∈ ns, Fits 76 (toRational (stored n)) := by
      intro n member
      rcases List.mem_pair.mp member with rfl | rfl
      · exact loFit
      · exact hiFit
    have length : (SumReader.raw ns).length = 2 := rfl
    have rawValid : ∀ x ∈ AggregateTerms.raw ns, Fits 76 (DivisionSpec.exactValue x) := by
      exact SumBoundary.valid_raw ns valid
    obtain ⟨last, r, k, expanded, normalized, best, normal⟩ :=
      expanded_rounded lib.toMean (AggregateTerms.raw ns) ys v divisor scale (show 2 ≤ 2 ^ 20 by decide)
        rawValid converted ordered (by rwa [show (AggregateTerms.raw ns).length = 2 from rfl])
    change DecimalMean.Rounded (SumBandFoldSpec.total (SumReader.raw ns)) (SumReader.raw ns).length _ _ at best
    change AggregatePublication.MeanPublication (SumBandFoldSpec.total (SumReader.raw ns)) (SumReader.raw ns).length _ _ _ _ at normal
    rw [SumBoundary.total_raw, total, length] at best normal
    refine ⟨k, r, ?_, best, normal⟩
    change Std.bind (RootCall.eval.builtin_aggregate.prepare_terms
      (core.iter.traits.collect.IntoIterator.Blanket arrayReader) 2#usize rows) _ = _
    rw [prepare, Std.bind_ok, expanded, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    change Std.bind
      (do
        let t ← feelite.feelite_decnum.DecimalScale.get scale
        let target ← -. t
        StackExtract.feelite_decnum.fixed_division.mean_quotient.calculate last target divisor)
      (fun raw => _) = _
    simp only [SumBoundary.expandedResult] at normalized
    simp only [core.result.Result.map,
      StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleFixedExactDecimalExactDecimal,
      StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleFixedExactDecimalExactDecimal.call_once,
      bind_tc_eq]
    refine (congrArg (Std.bind _) (funext fun raw => ?_)).trans normalized
    cases raw with
    | Ok _ => rfl
    | Err e => cases e; rfl

theorem even : Checks.even := by
  intro digits option lib slots xs ns vs scale span op numeric fields pos parity scaleBound fits reads select max
  subst vs
  obtain ⟨_, high, lower, h, l, rfl, picked, selected, read, center, _, _, odd⟩ :=
    MedianPair.central select xs ns numeric pos (fun _ => max) reads
  cases lower with
  | none => have := odd.mp rfl; omega
  | some low =>
    cases l with
    | none => exact False.elim read.2
    | some l =>
      have lowEq : stored low = l := read.2
      have highEq : stored high = h := read.1
      have witness := selected
      obtain ⟨_, i, j, _, _, hi, lo⟩ := witness
      cases j with
      | none => exact False.elim lo
      | some j =>
        have hiMem := List.mem_of_getElem? hi
        have lowAt : ns[j]? = some low := lo
        have loMem := List.mem_of_getElem? lowAt
        obtain ⟨k, r, returned, best, result⟩ := even_kernel lib low high scale scaleBound
          (fits _ (List.mem_map_of_mem loMem)) (fits _ (List.mem_map_of_mem hiMem))
          (reads.imp_right (fun narrow => ⟨narrow low loMem, narrow high hiMem⟩))
        rw [lowEq, highEq] at best result
        refine ⟨high, low, h, l, k, r, picked, selected, read, center, returned, best, result, ?_⟩
        have computed : MeanDispatch.median slots xs scale span op = publishSum slots span op r := by
          change median_pair xs = .ok (high, some low) at picked
          simp only [MeanDispatch.median, picked, returned, Std.bind_ok, Std.uncurry_apply_pair]
        refine ⟨?_, ?_⟩
        · intro state sameSlots sameScale
          rw [MeanDispatch.middle_selection]
          have nonempty : xs.val.length ≠ 0 := by rw [numeric, List.length_map]; omega
          rw [ite_eq_right nonempty, sameSlots, sameScale]
        simp only [computed]
        have storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
          ⟨fun _ => ⟨digits.classification.contracts, fun _ => digits.exponent trivial,
            digits.branch, digits.fromResidual⟩, option⟩
        obtain ⟨reject, accept⟩ := AggregatePublication.mean_stored storage slots span op _ _ _ _ _ _ result
        refine ⟨reject, ?_⟩
        intro inside fitsResult valid content
        obtain ⟨⟨d, rfl⟩, observes, returns⟩ := accept inside fitsResult valid content
        exact ⟨d, rfl, observes, fun h => returns (fun _ eq => by cases eq; exact h)⟩

private theorem medianDelivered_of_even (even : Checks.even) : Checks.medianDelivered := by
  intro digits option lib text state xs ns vs span op numeric fields parity fits
  refine ⟨tracksMedian text xs state.automatic_scale span op, ?_⟩
  split
  · rename_i empty
    apply MeanDispatch.emptyMedian_holds
    rw [numeric, List.eq_nil_of_length_eq_zero empty]
    rfl
  · rename_i nonempty
    have length : xs.val.length ≠ 0 := by simpa [numeric] using nonempty
    refine ⟨by rw [MeanDispatch.middle_selection, ite_eq_right length], ?_⟩
    intro scaleBound reads selection max
    obtain ⟨hi, lo, h, l, k, r, picked, selected, pair, middle, returned, best, published, _, result⟩ :=
      even digits option lib state.wide_slots xs ns vs state.automatic_scale span op numeric fields
        (by omega) parity scaleBound fits reads selection max
    exact ⟨hi, lo, h, l, k, r, picked, selected, pair, middle, returned, best, published, result⟩

theorem medianDelivered : Checks.medianDelivered := medianDelivered_of_even even

end
end Feelite.MeanBoundary

namespace Feelite.MeanBoundary

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open BoundarySpec (Span SlotOutcome)
open OperandCall.value (Value)
open DecimalStorage (Fits)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (eval_builtin_values)
open StackExtract.eval.builtin_aggregate (evaluate median_pair)
open feelite.number (Number WideSlots)
open feelite.feelite_decnum (DecimalScale)

open Classical in
def TiedAtCenter (xs ys : List Number) (hi : Number) : Prop :=
  let same := fun n : Number => decide (toRational (stored n) = toRational (stored hi))
  ∃ before after : List Number, before.length = after.length ∧ ys = before ++ hi :: after ∧
    xs.filter same = before.filter same ++ hi :: after.filter same

def OddCenter (xs : Slice Value) (ns : List Number) (vs : List StoredValue)
    (high : Number) : Prop :=
  ∃ ys upper, Stable ns vs ys ∧ TiedAtCenter ns ys high ∧
    ReadPair high none upper none ∧ Middle (vs.map toRational) upper none ∧
    toRational upper ∈ vs.map toRational ∧ median_pair xs = .ok (high, none)

def Checks.oddDelivered : Prop :=
  PowerDiagnostics.Text →
  ∀ (state : Evaluation) (xs : Slice Value) ns span op,
    SumReader.Numbers xs ns → ns.length % 2 = 1 →
    TracksMedianDelivery xs state.automatic_scale span op ∧
    ((WideReads ∨ ∀ n ∈ ns, IsNarrow n) → MedianPair.SelectionContracts →
      ∃ high, OddCenter xs ns (ns.map stored) high ∧
        (match high with
         | .Narrow _ => evaluate state (.Numeric .Median xs) span op =
             .ok (.Ok (.Number high), state)
         | .Wide p => WideCopyValue →
             Run (CloneReturns p) (evaluate state (.Numeric .Median xs) span op)
               (· = (.Ok (.Number high), state))))

def ResultOf.meanDelivered : Prop :=
  PowerDiagnostics.Text →
  ∀ (state : Evaluation) (xs : Slice Value) (span : Span) (op : Str) (ns : List Number),
    SumReader.Numbers xs ns → ns.length ≤ 2 ^ 20 →
    (∀ n ∈ ns, Fits 76 (toRational (stored n))) →
    (∀ (s t next : Evaluation) args units out,
      SumArguments.Backing → SumDispatch.Transpose →
      SumArguments.request span op args = .Ok (some xs) → SumDispatch.cost args.values = .ok units →
      PowerBudgetExtract.eval.account_data s span op units = .ok (.Ok (), t) →
      t.automatic_scale = state.automatic_scale →
      evaluate t (.Numeric .Mean xs) span op = .ok (out, next) →
      eval_builtin_values s span (.Regular (.Aggregate (.Numeric .Mean))) op args = .ok (out, next)) ∧
    let run := evaluate state (.Numeric .Mean xs) span op
    let scale := state.automatic_scale
    let compute := MeanDispatch.mean state.wide_slots xs scale span op
    if ns.length = 0 then run = .ok (.Ok .Null, state)
    else run = SumDispatch.with_slots state compute ∧
      (scale.val ≤ 38 → MeanReturn state.wide_slots xs ns scale span op compute)

def Checks.meanDelivered : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  Contracts → ResultOf.meanDelivered

def Checks.fromWords : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  SumBoundary.FromWords (MeanDispatch.Increment →
    WidensScale → DivisionCalls →
    ResultOf.data ∧ ResultOf.average ∧ ResultOf.meanDelivered ∧
      (NumberMagnitude.Contracts → MedianReader.ArrayRead → MedianReader.ArrayCopies →
        ArrayMaps → ArrayMapCopies →
        Checks.even ∧ Checks.medianDelivered))

noncomputable section

private theorem meanDelivered_of_average (average : Checks.average) : Checks.meanDelivered := by
  intro digits option lib text state xs span op ns numeric size fits
  refine ⟨?_, ?_⟩
  · intro s t next args units out access transpose bound cost paid _ returned
    exact tracked_call text MeanDispatch.meanDispatch MeanDispatch.average xs span op
      s t next args units out access transpose bound cost paid returned
  dsimp only
  have length : xs.val.length = ns.length := by rw [numeric, List.length_map]
  rw [MeanDispatch.average, length]
  split
  · rfl
  · rename_i nonempty
    refine ⟨rfl, fun bounded => ?_⟩
    exact average digits option lib text state.wide_slots xs state.automatic_scale span op ns numeric
      (by omega) size bounded fits

private theorem tied {xs ys : List Number} {hi : Number}
    (stable : Stable xs (xs.map stored) ys) (cut : Balanced ys hi none) :
    TiedAtCenter xs ys hi := by
  classical
  let same : Number → Bool := fun n => decide (toRational (stored n) = toRational (stored hi))
  let kept : Nat → Bool := fun i => (xs[i]?).any same
  obtain ⟨positions, ⟨perm, sorted⟩, result⟩ := stable
  rw [List.length_map] at perm
  have project {ps : List Nat} {ns : List Number}
      (call : ps.mapM (fun i => xs[i]?) = some ns) :
      (ps.filter kept).mapM (fun i => xs[i]?) = some (ns.filter same) := by
    induction ps generalizing ns with
    | nil =>
      simp at call
      subst ns
      rfl
    | cons i ps ih =>
      cases found : xs[i]? with
      | none => simp [List.mapM_cons, found] at call
      | some n =>
        cases tail : ps.mapM (fun i => xs[i]?) with
        | none => simp [List.mapM_cons, found, tail] at call
        | some rest =>
          have equal : n :: rest = ns := by simpa [List.mapM_cons, found, tail] using call
          subst ns
          have test : kept i = same n := by simp [kept, found]
          simp only [List.filter_cons, test]
          cases same n <;> simp [List.mapM_cons, found, ih tail]
  have projectSource : (List.range xs.length).mapM (fun i => xs[i]?) = some xs := by
    suffices ∀ ps : List (Number × Nat), (∀ p ∈ ps, xs[p.2]? = some p.1) →
        (ps.map Prod.snd).mapM (fun i => xs[i]?) = some (ps.map Prod.fst) by
      simpa only [List.zipIdx_map_fst, List.zipIdx_map_snd, ← List.range_eq_range'] using
        this xs.zipIdx (fun p hp => List.mem_zipIdx_iff_getElem?.mp hp)
    intro ps valid
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp [List.mapM_cons, valid p List.mem_cons_self, ih (fun p hp => valid p (List.mem_cons_of_mem _ hp))]
  have orderedKept : (positions.filter kept).Pairwise (· ≤ ·) := by
    refine List.Pairwise.imp_of_mem ?_ (sorted.filter kept)
    intro a b ha hb ⟨va, vb, vaAt, vbAt, relation⟩
    have keyAt (i : Nat) (inFilter : i ∈ positions.filter kept) (v : StoredValue)
        (atIndex : (xs.map stored)[i]? = some v) : toRational v = toRational (stored hi) := by
      have matchKey := (List.mem_filter.mp inFilter).2
      rw [List.getElem?_map] at atIndex
      cases found : xs[i]? with
      | none => simp [kept, found] at matchKey
      | some n =>
        have eq : stored n = v := by simpa [found] using atIndex
        simpa [kept, same, found, ← eq] using matchKey
    have eq := (keyAt a ha va vaAt).trans (keyAt b hb vb vbAt).symm
    exact relation.elim (fun lt => False.elim (lt.ne eq)) (fun eqAndLess => eqAndLess.2.le)
  have indices := List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    orderedKept ((List.pairwise_lt_range.imp Nat.le_of_lt).filter kept) (perm.filter kept)
  have matchKeys := project result
  rw [indices, project projectSource] at matchKeys
  obtain ⟨before, after, len, shape⟩ := cut
  simp only [Option.toList_none, List.append_nil] at shape
  refine ⟨before, after, len, shape, ?_⟩
  have sameFilter := Option.some.inj matchKeys
  rw [shape, List.filter_append, List.filter_cons_of_pos (by simp [same])] at sameFilter
  exact sameFilter

theorem oddDelivered : Checks.oddDelivered := by
  intro text state xs ns span op numeric parity
  refine ⟨tracksMedian text xs state.automatic_scale span op, ?_⟩
  intro reads contracts
  obtain ⟨ys, high, lo, upper, low, order, picked, cut, read, mid, mem, _, odd⟩ :=
    MedianReader.ranked contracts xs ns numeric (by omega) (by omega) reads
  have none := odd.mpr parity
  subst lo
  cases low with
  | some low => exact False.elim read.2
  | none =>
    refine ⟨high, ⟨ys, upper, order, tied order cut, read, mid, mem, picked⟩, ?_⟩
    have notEmpty : xs.val ≠ [] := by
      rw [numeric]
      intro empty
      have := congrArg List.length empty
      simp only [List.length_map, List.length_nil] at this
      omega
    rw [MeanDispatch.middle_selectionOdd_holds state xs span op high notEmpty picked]
    cases high with
    | Narrow n => rw [ExactStack.copy (.Narrow n), Std.bind_ok]
    | Wide p =>
      intro content
      exact NumberStorageProof.run_map (ExactStack.copy (.Wide p) content)
        (fun _ eq => congrArg (fun n : Number => (core.result.Result.Ok (Value.Number n), state)) eq)

private theorem fromWords_of_average (avg : Checks.average) (even : Checks.even) : Checks.fromWords := by
  intro digits option
  apply SumBoundary.viaWords
  intro sum increment widen division
  let lib := DivisionCalls.contracts division sum increment widen
  exact ⟨data digits option lib, avg digits option lib,
    meanDelivered_of_average avg digits option lib,
    fun _ _ _ _ _ => ⟨even, medianDelivered_of_even even⟩⟩

theorem meanDelivered : Checks.meanDelivered := by
  exact meanDelivered_of_average average

theorem fromWords : Checks.fromWords := by
  exact fromWords_of_average average even

end
end Feelite.MeanBoundary

#print axioms Feelite.MeanBoundary.data
#print axioms Feelite.MeanBoundary.average
#print axioms Feelite.MedianReader.collect
#print axioms Feelite.MedianReader.selection
#print axioms Feelite.MedianReader.prepared
#print axioms Feelite.MedianReader.preparedFromWords
#print axioms Feelite.MeanBoundary.even
#print axioms Feelite.MeanBoundary.medianDelivered
#print axioms Feelite.MeanBoundary.meanDelivered
#print axioms Feelite.MeanBoundary.fromWords
#print axioms Feelite.MedianReader.stable
#print axioms Feelite.MedianReader.ordered
#print axioms Feelite.MedianReader.ranked
#print axioms Feelite.MeanBoundary.oddDelivered
