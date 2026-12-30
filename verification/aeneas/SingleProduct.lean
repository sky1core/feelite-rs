import SingleAggregate
import ProductBoundary
import CallLowering
import ExactPublication
import Batteries.Tactic.OpenPrivate

namespace Feelite.SingleProduct

open Aeneas Aeneas.Std
open SingleAggregate
open SumCost (single OneFold)

noncomputable section

section

open BoundarySpec (Classified)
open RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open feelite.number (WideSlots Number)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open OperandCall.value (Value)
open ProgramExtract.program (Program)

open private rational_eq_value from BoundaryCommon in
private theorem narrow_product_of_result (result : ProductReader.Checks.result)
    (lib : ProductBoundary.Contracts)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (slots : WideSlots) (p : Program) (op : Str) (a : Number)
    (valid : ValidSlots slots) (fit : Fits 38 (toRational (stored a)))
    (reads : IsNarrow a ∨ WideReads)
    (option : BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) :
    ∃ n next, ProductDispatch.compute slots (single a) (ProgramProof.scaleOf p.environment)
        p.program.origin.span op = .ok (.Ok (.Number n), next) ∧ ValidSlots next ∧ IsNarrow n ∧
      AggregateRestatement.StoredAs n (toRational (stored a))
        (fun d => DivisionNormalizeCanonical.Canonical (SumLink.decimal d)) := by
  let xs := single a
  have read : WideReads ∨ IsNarrow a ∧ ∀ n ∈ ([] : List Number), IsNarrow n :=
    reads.symm.imp id (fun narrow => ⟨narrow, by simp⟩)
  obtain ⟨src, _, _, r, start, _, returned, correct⟩ :=
    result storage.classification.search lib.mapping lib.copies lib.arithmetic xs a []
      (stored a) [] rfl rfl rfl read (by decide)
  have correct : SumBoundary.StoredView (toRational (stored a)) r := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using correct
  cases r with
  | Err e =>
    cases e
    exact (correct (DecimalSum.machine_fits (fit.widen (by decide)))).elim
  | Ok d =>
    let f := toFixed d
    have obs : DivisionSpec.exactValue (SumLink.decimal f) = toRational (stored a) ∧
        DivisionNormalizeCanonical.Canonical (SumLink.decimal f) := correct
    have value : RestatementView.value f = toRational (stored a) :=
      (SumLink.decimal_value _).symm.trans obs.1
    have fits : Fits 76 (RestatementView.value f) := value ▸ fit.widen (by decide)
    have narrow := canonical_narrow f obs.2 (value ▸ fit)
    let contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
        (Fits 76 (RestatementView.value f)) :=
      ⟨storage.classification.contracts, fun _ => storage.exponent trivial, storage.branch, storage.fromResidual⟩
    let span := p.program.origin.span
    have publication := (BoundaryCommon.store_exact option slots span op d contracts).1
      fits valid (fun notNarrow => (notNarrow narrow).elim)
    obtain ⟨⟨reply, next⟩, made⟩ := publication.2 (.inl narrow)
    obtain ⟨n, rfl, classification, encoded, nextValid, _, allowed⟩ := publication.1 _ made
    change n = encode (f, classification) at encoded
    have fields : stored n = (f, classification) := by
      rw [encoded, NumberStorageProof.encoded_fields (contracts.exponent fits)]
    have narrowNumber : IsNarrow n := by rw [encoded]; simp [encode, narrow, IsNarrow]
    refine ⟨n, next, ?_, nextValid, narrowNumber, (f, classification), fields, value, ?_, obs.2⟩
    · change ProductBoundary.ProductRun slots xs span op = _
      rw [ProductBoundary.run_of_kernel slots xs span op src (.Ok d) start returned]
      simp only [SumBoundary.publishSum, made, Std.bind_ok, Std.uncurry_apply_pair]
    · exact allowed

end

def Checks.product : Prop :=
  ProductBoundary.Contracts → PowerDiagnostics.Text →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  Calculated ProductDispatch.compute

private theorem product_of_result (result : ProductReader.Checks.result) : Checks.product := by
  intro library _ storage slots p op a valid fit reads option
  obtain ⟨n, next, run, nextValid, _, value⟩ :=
    narrow_product_of_result result library storage slots p op a valid fit reads option
  exact ⟨n, next, run, nextValid, value⟩

def Checks.productFromWords : Prop :=
  ProductBoundary.FromWords (PowerDiagnostics.Text →
      PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      Calculated ProductDispatch.compute)

private theorem product_from_words_of_result (result : ProductReader.Checks.result) :
    Checks.productFromWords :=
  ProductBoundary.viaWords (product_of_result result)

open CallLowering (BorrowedNone ClonedNone builtinName)
open ProgramProof (emptyWideSlots ConstantReturns)
open RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open PowerBudgetExtract (Polls)
open ProgramExtract.program (Program)

def Checks.observed : Prop :=
  ProgramSum.Contracts → OneFold → ProductBoundary.Contracts →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Observed .Product same

def Checks.context : Prop :=
  ProgramSum.Contracts → OneFold → ProductBoundary.Contracts →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → ContextResult .Product same

def Checks.basic : Prop :=
  ProgramSum.Contracts → OneFold → ProductBoundary.Contracts →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Basic .Product same

private theorem empty_valid : ValidSlots emptyWideSlots := by change (0 : Nat) < 8; decide

private theorem single_run_of_eq {α : Type} {condition : Prop} {run : Result α} {reply : α} {post : α → Prop}
    (eq : run = .ok reply) (verified : post reply) : Run condition run post :=
  ⟨fun _ h => (Result.ok_injective (eq.symm.trans h)) ▸ verified, fun _ => ⟨reply, eq⟩⟩

private theorem observed_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro c fold lib storage take p i ctx root child a polls x y
    compiled shape arg fit first second
  dsimp only
  have cancelled (stop : (x || y) = true) :
      Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
    obtain ⟨units, cost⟩ := ProgramProof.units
    have computed := AggregatePublic.observe_one borrowed cloned rangeClone asRef c.library
      p i ctx units root child (SumCost.builtin .Product) a compiled shape arg polls x y first second
      (.Ok .Null) (ProgramProof.start i ctx units) (fun hx hy => by rw [hx, hy] at stop; contradiction)
    rw [ite_eq_left stop] at computed
    exact AggregatePublic.cancelled take cost computed
  cases x with
  | true => exact cancelled rfl
  | false =>
    cases y with
    | true => exact single_run_of_eq (cancelled rfl) rfl
    | false =>
      intro reads option
      have read : IsNarrow a ∨ WideReads := reads.imp id And.right
      let op := builtinName (SumCost.builtin .Product)
      obtain ⟨n, slots, run, _, narrow, v, rfl, value, classification, canonical⟩ :=
        narrow_product_of_result result lib storage emptyWideSlots p op a empty_valid fit read option
      have held : BoundarySpec.Holds (stored n) (toRational (stored a)) := by
        refine ⟨?_, classification⟩
        rw [← value]
        unfold BoundarySpec.value toRational
        rw [BoundaryCommon.valueOf_eq]
        unfold RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
        cases (stored n).1.negative <;> simp
      have publication := (ExactOperators.publish c.projection c.text p.program.origin.span op n held (.inr narrow)).1 fit
      have execution := AggregateSum.numeric_one_observed borrowed cloned rangeClone asRef c.library
        take ProductDispatch.dispatch c.dispatch fold p i ctx root child a polls false false (.Number n)
        compiled shape arg first second (fun _ _ => read) run publication
      refine single_run_of_eq execution ⟨.Number n, ?_, rfl⟩
      exact ⟨n, rfl, ⟨stored n, rfl, value, classification, canonical⟩, (ExactStack.classifies held).mpr fit⟩

private theorem context_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context := by
  intro c fold lib storage take p i ctx root child a reply compiled shape arg fit poll
  have run := observed_of_result result borrowed cloned rangeClone asRef c fold lib storage take
    p i ctx root child a Polls.fixed reply reply compiled shape arg fit poll (fun _ => poll)
  dsimp only at run
  rw [ProgramProof.fixed_program] at run
  cases reply <;> exact run

private theorem basic_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic := by
  intro c fold lib storage take unset viewed heap
    p i root child a compiled shape arg fit reads option
  obtain ⟨ctx, created, _, poll⟩ := ProgramProof.fresh unset viewed heap
  have run := context_of_result result borrowed cloned rangeClone asRef c fold lib storage take
    p i ctx root child a false compiled shape arg fit poll reads option
  have evaluated : Run (ConstantReturns p 0) (Program.evaluate p) (fun r => Full same p a (.ok r)) := by
    simp only [Program.evaluate, created, Std.bind_ok]
    exact run
  have shortOfResult r (returned : Program.evaluate p = .ok r) :
      ∃ v, same p (stored a) v ∧ Program.evaluate p = .ok (.Ok (.Value v)) ∧
        Program.evaluate_value p = .ok (.Ok v) := by
    obtain ⟨v, correct, h⟩ := evaluated.1 r returned
    have eq := returned.trans h
    exact ⟨v, correct, eq, (ProgramProof.value_only p).1 v eq⟩
  have short : Run (ConstantReturns p 0) (Program.evaluate_value p)
      (fun r => ∃ v, same p (stored a) v ∧ r = .Ok v) := by
    constructor
    · intro r h
      unfold Program.evaluate_value at h
      obtain ⟨v, returned, _⟩ := NumberStorageProof.bind_returned h
      obtain ⟨value, correct, _, projected⟩ := shortOfResult v returned
      exact ⟨value, correct, Result.ok_injective (h.symm.trans projected)⟩
    · intro returns
      obtain ⟨r, returned⟩ := evaluated.2 returns
      obtain ⟨v, _, _, projected⟩ := shortOfResult r returned
      exact ⟨.Ok v, projected⟩
  exact ⟨evaluated, short, fun ⟨r, returned⟩ _ => shortOfResult r returned⟩

def Checks.observedFromWords : Prop :=
  ProgramSum.Contracts → OneFold →
  ProductBoundary.FromWords (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      Observed .Product same)

private theorem observed_from_words_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords :=
  fun c fold =>
    ProductBoundary.viaWords (observed_of_result result borrowed cloned rangeClone asRef c fold)

def Checks.contextFromWords : Prop :=
  ProgramSum.Contracts → OneFold →
  ProductBoundary.FromWords (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      ContextResult .Product same)

private theorem context_from_words_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords :=
  fun c fold =>
    ProductBoundary.viaWords (context_of_result result borrowed cloned rangeClone asRef c fold)

def Checks.basicFromWords : Prop :=
  ProgramSum.Contracts → OneFold →
  ProductBoundary.FromWords (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      Basic .Product same)

private theorem basic_from_words_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords :=
  fun c fold =>
    ProductBoundary.viaWords (basic_of_result result borrowed cloned rangeClone asRef c fold)

theorem product : Checks.product :=
  product_of_result ProductReader.result

theorem productFromWords : Checks.productFromWords :=
  product_from_words_of_result ProductReader.result

theorem observed (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed :=
  observed_of_result ProductReader.result borrowed cloned rangeClone asRef

theorem observedFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords :=
  observed_from_words_of_result ProductReader.result borrowed cloned rangeClone asRef

theorem context (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context :=
  context_of_result ProductReader.result borrowed cloned rangeClone asRef

theorem contextFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords :=
  context_from_words_of_result ProductReader.result borrowed cloned rangeClone asRef

theorem basic (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic :=
  basic_of_result ProductReader.result borrowed cloned rangeClone asRef

theorem basicFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords :=
  basic_from_words_of_result ProductReader.result borrowed cloned rangeClone asRef

end
end Feelite.SingleProduct

#print axioms Feelite.SingleProduct.product
#print axioms Feelite.SingleProduct.observed
#print axioms Feelite.SingleProduct.context
#print axioms Feelite.SingleProduct.basic
#print axioms Feelite.SingleProduct.productFromWords
#print axioms Feelite.SingleProduct.observedFromWords
#print axioms Feelite.SingleProduct.contextFromWords
#print axioms Feelite.SingleProduct.basicFromWords
