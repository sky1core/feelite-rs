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

open CallLowering (BorrowedNone ClonedNone)

def Checks.observed : Prop :=
  ProgramSum.Contracts → OneFold → ProductBoundary.Contracts →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Observed .Product same

def Checks.context : Prop :=
  ProgramSum.Contracts → OneFold → ProductBoundary.Contracts →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → ContextResult .Product same

def Checks.basic : Prop :=
  ProgramSum.Contracts → OneFold → ProductBoundary.Contracts →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Basic .Product same

private theorem observed_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro c fold lib storage
  apply observedWith borrowed cloned rangeClone asRef ProductDispatch.dispatch c fold
  intro slots p op a valid fit reads option
  obtain ⟨n, next, run, nextValid, narrow, fields⟩ :=
    narrow_product_of_result result lib storage slots p op a valid fit reads option
  obtain ⟨allowed, publication⟩ := published c p op n fields narrow fit
  exact ⟨.Number n, next, run, nextValid, ⟨n, rfl, fields, allowed⟩, publication⟩

private theorem context_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context :=
  fun c fold lib storage => contextFor (observed_of_result result borrowed cloned rangeClone asRef c fold lib storage)

private theorem basic_of_result (result : ProductReader.Checks.result)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic :=
  fun c fold lib storage => basicFor (context_of_result result borrowed cloned rangeClone asRef c fold lib storage)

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
