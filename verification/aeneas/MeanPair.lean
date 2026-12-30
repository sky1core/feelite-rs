import PublicClassificationPremises
import BoundaryCallerPremises
import MeanDelivery
import SumCost
import ProgramSource
import SumBoundary

namespace Feelite.MeanPair

open Aeneas Aeneas.Std RestatementView
open AggregateRestatement (toRational Selected)
open BoundarySpec (Span)
open DecimalStorage (Fits)
open ProgramExtract.program (Program)
open ProgramProof (scaleOf)
open feelite.number (Number WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open DivisionSpec (decimalValue)
open DecimalMean (Rounded withinRange)

open SumDispatch (Calculation Dispatch)
open OutcomeCall.syntax.names (NumericAggregate)
open MeanDispatch (mean median)

noncomputable section

inductive Operation : NumericAggregate → Calculation → Prop
  | average : MeanBoundary.Contracts → Operation .Mean mean
  | middle : MeanBoundary.MedianContracts → Operation .Median median

structure MeanCalls : Prop where
  filter : SumReader.Filter
  filterCopies : SumBoundary.FilterCopies
  mapCopies : SumBoundary.MapCopies
  maps : SumBoundary.Maps
  operandSearch : BoundaryFinalStatementTypes.OperandSearch
  digits : DecimalClassificationProved.Calls
  order : AggregateTerms.Sorts AggregateTerms.sortBy
  abs : BandGuard.Abs
  arithmetic : AggregateArithmetic.Calls
  view : MeanFinish.Scratch
  fresh : SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty
  increment : MeanDispatch.Increment
  widen : MeanBoundary.WidensScale
  signedCast : feelite.Feelite.DecimalNormalization.NormalizeSignedCast
  unsignedCast : feelite.Feelite.DecimalNormalization.NormalizeUnsignedCast
  mul : feelite.Feelite.ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite.core.num.U64.carrying_mul_add
  first : feelite.Feelite.ExactDecimalArithmeticPremises.FirstMutPremise feelite.core.slice.Slice.first_mut
  division : MeanBoundary.DivisionCalls

structure MedianCalls : Prop extends MeanCalls where
  compare : NumberMagnitude.Contracts
  array : MedianReader.ArrayRead
  arrayCopies : MedianReader.ArrayCopies
  arrayMaps : MeanBoundary.ArrayMaps
  arrayMapCopies : MeanBoundary.ArrayMapCopies

inductive OperationCalls : NumericAggregate → Calculation → Prop
  | average : MeanCalls → OperationCalls .Mean mean
  | middle : MedianCalls → OperationCalls .Median median

theorem dispatch {kind compute} (op : Operation kind compute) : Dispatch kind compute := by
  cases op with
  | average => exact MeanDispatch.meanDispatch
  | middle => exact MeanDispatch.medianDispatch

theorem MeanCalls.contracts (c : MeanCalls)
    (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) :
    MeanBoundary.Contracts :=
  c.division.contracts ⟨c.filter, c.filterCopies, c.mapCopies, c.maps, c.operandSearch, digits,
    c.order, c.abs, AggregateArithmetic.arithmetic c.arithmetic, c.view, c.fresh,
    c.signedCast, c.unsignedCast, c.mul, c.first⟩ c.increment c.widen

theorem MedianCalls.contracts (c : MedianCalls)
    (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) :
    MeanBoundary.MedianContracts :=
  ⟨c.toMeanCalls.contracts digits, c.compare, c.array, c.arrayCopies, c.arrayMaps, c.arrayMapCopies⟩

theorem OperationCalls.operation
    (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    {kind compute} : OperationCalls kind compute → Operation kind compute
  | .average c => .average (c.contracts digits)
  | .middle c => .middle (c.contracts digits)

theorem OperationCalls.dispatch {kind compute} (op : OperationCalls kind compute) : Dispatch kind compute := by
  cases op with
  | average => exact MeanDispatch.meanDispatch
  | middle => exact MeanDispatch.medianDispatch

noncomputable def pairResult (kind : NumericAggregate) (p : Program) (a b : Number) :=
  let scale := scaleOf p.environment
  match kind with
  | .Median =>
    if toRational (RestatementView.stored a) ≤ toRational (RestatementView.stored b) then MeanDispatch.medianEvenKernel a b scale
    else MeanDispatch.medianEvenKernel b a scale
  | _ => MeanDispatch.kernelMean (SumCost.pair a b) scale

def AnswerFor (kind : NumericAggregate) (compute : Calculation) (bounded : Bool) : Prop :=
  PowerDiagnostics.Text → (kind = .Median → MedianPair.SelectionContracts ∧ MedianPair.LeftMax) →
  ∀ (p : Program) slots op (a b : Number),
    Fits 38 (toRational (RestatementView.stored a)) → Fits 38 (toRational (RestatementView.stored b)) →
    (bounded = true → (scaleOf p.environment).val ≤ 38) →
    (kind = .Mean ∨ kind = .Median → (scaleOf p.environment).val ≤ 38) →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    let scale := scaleOf p.environment
    let q := toRational (RestatementView.stored a) + toRational (RestatementView.stored b)
    let span := p.program.origin.span
    let run := compute slots (SumCost.pair a b) scale span op
    ∃ k r, pairResult kind p a b = .ok r ∧ Rounded q 2 scale.val k ∧
      let expected := decimalValue k (-(scale.val : ℤ))
      (bounded = true → k.natAbs < 10 ^ 76) ∧
      (withinRange q 2 scale.val k → Fits 76 expected → ValidSlots slots →
        (∀ d, r = .Ok d → ¬ SelectsNarrow (toFixed d) → StoreValue) →
        MeanBoundary.PublishedAt slots expected r run) ∧
      ((¬ withinRange q 2 scale.val k ∨ ¬ Fits 76 expected) →
        run = .ok (.Err (PowerDiagnostics.overflow span op), slots))

def Checks.answer : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ∀ {kind compute}, Operation kind compute → AnswerFor kind compute false

def Checks.stored : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ∀ {kind compute}, Operation kind compute → AnswerFor kind compute true

def Checks.answerFromWords : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ∀ {kind compute}, OperationCalls kind compute → AnswerFor kind compute false

def Checks.storedFromWords : Prop :=
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ∀ {kind compute}, OperationCalls kind compute → AnswerFor kind compute true


private theorem ordered_pair {a b high low : Number}
    (selected : Selected [a, b] ([a, b].map RestatementView.stored) high (some low)) :
    (if toRational (RestatementView.stored a) ≤ toRational (RestatementView.stored b)
     then (a, b) else (b, a)) = (low, high) := by
  obtain ⟨positions, i, j, ⟨perm, order⟩, ⟨before, after, len, shape⟩, foundHigh, foundLow⟩ := selected
  cases j with
  | none => exact False.elim foundLow
  | some j =>
    have size : positions.length = 2 := by simpa using perm.length_eq
    rw [shape] at size
    simp only [Option.toList_some, List.append_assoc, List.singleton_append, List.length_append,
      List.length_cons] at size
    rw [List.eq_nil_of_length_eq_zero (l := before) (by omega),
      List.eq_nil_of_length_eq_zero (l := after) (by omega)] at shape
    have shape : positions = [j, i] := shape
    subst positions
    have foundLow : [a, b][j]? = some low := foundLow
    have hiMem := perm.mem_iff.mp (show i ∈ [j, i] by simp)
    have loMem := perm.mem_iff.mp (show j ∈ [j, i] by simp)
    have hiBound : i < 2 := by simpa using hiMem
    have loBound : j < 2 := by simpa using loMem
    have different : j ≠ i := by
      have unique := perm.nodup_iff.mpr List.nodup_range
      simpa using unique
    obtain ⟨l, h, lAt, hAt, ranks⟩ :=
      (List.pairwise_cons.mp order).1 i (by simp)
    rcases (show j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at foundLow foundHigh lAt hAt
      subst low; subst high; subst l; subst h
      have le := ranks.elim le_of_lt (fun h => le_of_eq h.1)
      simp [le]
    · simp at foundLow foundHigh lAt hAt
      subst low; subst high; subst l; subst h
      have lt := ranks.resolve_right (by omega)
      simp [not_le_of_gt lt]


theorem median_result (even : MeanBoundary.Checks.even)
    (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (lib : MeanBoundary.MedianContracts)
    (selection : MedianPair.SelectionContracts) (left : MedianPair.LeftMax)
    (p : Program) (slots : WideSlots) (span : Span) (op : Str) (a b : Number)
    (ha : Fits 38 (toRational (RestatementView.stored a))) (hb : Fits 38 (toRational (RestatementView.stored b)))
    (scaleBound : (scaleOf p.environment).val ≤ 38)
    (inputReads : WideReads ∨ IsNarrow a ∧ IsNarrow b) :
    let scale := scaleOf p.environment
    let q := toRational (RestatementView.stored a) + toRational (RestatementView.stored b)
    ∃ (k : ℤ) (r : core.result.Result ExactDecimal FixedExactError),
      pairResult .Median p a b = .ok r ∧ Rounded q 2 scale.val k ∧
      AggregatePublication.MeanPublication q 2 scale.val k (-(scale.val : ℤ)) r ∧
      median slots (SumCost.pair a b) scale span op = SumBoundary.publishSum slots span op r := by
  have numbers : SumReader.Numbers (SumCost.pair a b) [a, b] := rfl
  have values : ∀ v ∈ [RestatementView.stored a, RestatementView.stored b], Fits 76 (toRational v) := by
    intro v member
    rcases List.mem_pair.mp member with rfl | rfl
    · exact ha.widen (by decide)
    · exact hb.widen (by decide)
  have reading : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := inputReads.imp_right (by
    intro narrow n mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact narrow.1
    · exact narrow.2)
  let scale := scaleOf p.environment
  let q := toRational (RestatementView.stored a) + toRational (RestatementView.stored b)
  obtain ⟨high, low, h, l, k, r, picked, selected, read, _middle, ret, best, result, _, _⟩ :=
    even digits option lib slots (SumCost.pair a b) [a, b]
      [RestatementView.stored a, RestatementView.stored b] scale span op
      numbers rfl (show 0 < 2 by decide) (show 2 % 2 = 0 by decide) scaleBound values reading selection left
  have lEq : RestatementView.stored low = l := read.2
  have hEq := read.1
  have order := ordered_pair selected
  have call : pairResult .Median p a b = .ok r := by
    simp only [pairResult]
    by_cases le : toRational (RestatementView.stored a) ≤ toRational (RestatementView.stored b)
    · rw [ite_eq_left le] at order ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj order
      exact ret
    · rw [ite_eq_right le] at order ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj order
      exact ret
  have sum : toRational l + toRational h = q := by
    rw [← lEq, ← hEq]
    by_cases le : toRational (RestatementView.stored a) ≤ toRational (RestatementView.stored b)
    · simp only [le, ite_true, Prod.mk.injEq] at order
      simp [← order.1, ← order.2, q]
    · simp only [le, ite_false, Prod.mk.injEq] at order
      simp [← order.1, ← order.2, q, add_comm]
  rw [sum] at best result
  have evaluatePair :
      StackExtract.eval.builtin_aggregate.evaluate slots (.Numeric .Median (SumCost.pair a b)) scale span op =
      MeanDispatch.median slots (SumCost.pair a b) scale span op := by
    rw [MeanDispatch.middle_selection]
    rfl
  refine ⟨k, r, call, best, result, ?_⟩
  rw [← evaluatePair, MeanDispatch.middle_selectionEven_holds slots (SumCost.pair a b) scale span op high low
    (by simp [SumCost.pair, Slice.from_val]) picked, ret, Std.bind_ok]

private theorem pair_computes (average : MeanBoundary.Checks.average) (even : MeanBoundary.Checks.even)
    (digits : Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    {kind compute} (which : Operation kind compute) (bounded : Bool) : AnswerFor kind compute bounded := by
  intro text select p slots op a b ha hb scaleBound operationScale inputReads
  have numbers : SumReader.Numbers (SumCost.pair a b) [a, b] := rfl
  have valid (n : Number) (member : n ∈ [a, b]) : Fits 76 (toRational (RestatementView.stored n)) := by
    rcases List.mem_pair.mp member with rfl | rfl
    · exact ha.widen (by decide)
    · exact hb.widen (by decide)
  have reading : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := inputReads.imp_right (by
    intro narrow n mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact narrow.1
    · exact narrow.2)
  let scale := scaleOf p.environment
  let q := toRational (RestatementView.stored a) + toRational (RestatementView.stored b)
  let span := p.program.origin.span
  have limit {k : ℤ} (best : Rounded q 2 scale.val k) : bounded = true → k.natAbs < 10 ^ 76 := by
    intro bound
    have small : scale.val ≤ 38 := scaleBound bound
    have size : 38 + scale.val ≤ 76 := by omega
    have absolute : |q| ≤ (10 ^ 38 - 1 : ℚ) * (2 : ℕ) := by
      have estimate := (abs_add_le _ _).trans
        (add_le_add (DecimalStorage.magnitude_le ha) (DecimalStorage.magnitude_le hb))
      simpa only [Nat.cast_ofNat, mul_two] using estimate
    exact DecimalMean.rounded_magnitude best (by decide) size absolute
  cases which with
  | average lib =>
    obtain ⟨k, r, ret, best, rejected, published⟩ :=
      average digits option lib text slots (SumCost.pair a b) scale span op [a, b]
        numbers (show 0 < 2 by decide) (show 2 ≤ 2 ^ 20 by decide) (operationScale (Or.inl rfl)) valid reading
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_apply,
      List.length_cons, List.length_nil] at best rejected published
    exact ⟨k, r, ret, best, limit best, published, rejected⟩
  | middle lib =>
    obtain ⟨selection, left⟩ := select rfl
    obtain ⟨k, r, call, best, result, evaluated⟩ :=
      median_result even digits option lib selection left p slots span op a b ha hb
        (operationScale (Or.inr rfl)) inputReads
    have exactStorage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
      ⟨fun _ => ⟨digits.classification.contracts, fun _ => digits.exponent trivial,
        digits.branch, digits.fromResidual⟩, option⟩
    obtain ⟨rejected, published⟩ :=
      AggregatePublication.mean_stored exactStorage slots span op _ 2 scale.val k (-(scale.val : ℤ)) r result
    refine ⟨k, r, call, best, limit best, ?_, ?_⟩
    · intro inside fits valid content
      rw [evaluated]
      obtain ⟨⟨d, rfl⟩, observes, returns⟩ := published inside fits valid content
      exact ⟨d, rfl, observes, fun h => returns fun _ same => by cases same; exact h⟩
    · intro bad
      rw [evaluated, rejected bad]
      simp only [SumBoundary.publishSum, PowerDiagnostics.range_error text, Std.bind_ok, span]


private theorem answer_of_delivery (average : MeanBoundary.Checks.average) (even : MeanBoundary.Checks.even) :
    Checks.answer := by
  intro digits option kind compute op
  exact pair_computes average even digits option op false

private theorem stored_of_delivery (average : MeanBoundary.Checks.average) (even : MeanBoundary.Checks.even) :
    Checks.stored := by
  intro digits option kind compute op
  exact pair_computes average even digits option op true

theorem answer : Checks.answer :=
  answer_of_delivery MeanBoundary.average MeanBoundary.even

theorem stored : Checks.stored :=
  stored_of_delivery MeanBoundary.average MeanBoundary.even

theorem answerFromWords : Checks.answerFromWords := by
  intro digits option kind compute op
  exact answer digits option (op.operation digits)

theorem storedFromWords : Checks.storedFromWords := by
  intro digits option kind compute op
  exact stored digits option (op.operation digits)

end
end Feelite.MeanPair
