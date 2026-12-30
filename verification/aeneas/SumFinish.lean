import PublicClassificationPremises
import BoundaryCallerPremises
import AggregateCallDispatch
import DecimalClassificationProved
import AggregateRestatement
import StoredResultSpec
import BoundaryCommon
import PowerDiagnostics
import SumLink
import DecimalSumSpan
import Batteries.Tactic.OpenPrivate

namespace Feelite.SumBoundary

open Aeneas Aeneas.Std BoundarySpec AggregateRestatement
open DecimalStorage (Fits)
open OperandCall.value (Value)
open PowerDiagnostics (Text overflow range_error)
open SumLink (decimal)
open feelite_decnum.wide (Wide)
open feelite.number (WideSlots)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactDecimal FixedExactError)
open BandSplitExtract.eval.builtin_aggregate (SumPurpose)
open RestatementView (ValidSlots toFixed SelectsNarrow Run StoreValue StoreReturnsAt StoreReturnsFor)

noncomputable section

open private rational_eq_value from BoundaryCommon

def publishSum (slots : WideSlots) (span : Span) (op : Str)
    (result : core.result.Result ExactDecimal FixedExactError) : SlotOutcome Value := do
  match result with
  | .Err .Unrepresentable =>
    let err ← feelite.eval.numeric.range_overflow span op
    .ok (.Err err, slots)
  | .Ok d =>
    let (ret, next) ← feelite.eval.numeric.store_exact slots span op d
    .ok ((match ret with
      | .Ok n => .Ok (.Number n)
      | .Err e => .Err e), next)

def expandedResult (purpose : SumPurpose) (scale : DecimalScale)
    (total : core.result.Result Wide FixedExactError) :
    Result (core.result.Result ExactDecimal FixedExactError) := do
  match total with
  | .Err .Unrepresentable => .ok (.Err .Unrepresentable)
  | .Ok w =>
    let r ← match purpose with
      | .Exact => StackExtract.feelite_decnum.wide.mean.store_sum w
      | .Rounded n => do
        let t ← feelite.feelite_decnum.DecimalScale.get scale
        let target ← -. t
        StackExtract.feelite_decnum.fixed_division.mean_quotient.calculate w target n
    match r with
    | .Err .Unrepresentable => .ok (.Err .Unrepresentable)
    | .Ok d =>
      let exact ← StackExtract.aggregate_from_fixed d
      .ok (.Ok exact)

def finish (slots : WideSlots) (purpose : SumPurpose) (scale : DecimalScale)
    (span : Span) (op : Str) (total : core.result.Result Wide FixedExactError) : SlotOutcome Value := do
  let r ← expandedResult purpose scale total
  publishSum slots span op r

def StoredView (q : ℚ) (r : core.result.Result ExactDecimal FixedExactError) : Prop :=
  StoredResultSpec.Stored q (match RestatementView.resultView r with
    | .Ok v => .Ok (.Wide (decimal v))
    | .Err .Unrepresentable => .Err .Unrepresentable)

def Produces (span : Span) (op : Str) (q : ℚ) (run : SlotOutcome Value) : Prop :=
  (Fits 76 q → ∃ n next, run = .ok (.Ok (.Number n), next) ∧
      toRational (RestatementView.stored n) = q ∧
      BoundarySpec.Classified (RestatementView.stored n) ∧
      DivisionNormalizeCanonical.Canonical (decimal (RestatementView.stored n).1)) ∧
  (¬ Fits 76 q → ∃ next, run = .ok (.Err (overflow span op), next))

def ProducesRejected (span : Span) (op : Str) (run : SlotOutcome Value) : Prop :=
  ∃ next, run = .ok (.Err (overflow span op), next)

theorem number_value :
  ∀ v : FixedExactDecimal, DivisionSpec.exactValue (decimal v) = PublicClassificationSpec.valueOf v := by
  intro v
  rw [BoundaryCommon.valueOf_eq]
  let m : ℤ := if v.negative then -(PublicClassificationSpec.coefficientValue v.coefficient : ℤ) else PublicClassificationSpec.coefficientValue v.coefficient
  change DivisionSpec.decimalValue m v.exponent.val = (m : ℚ) * 10 ^ v.exponent.val
  by_cases h : m = 0 <;> simp [DivisionSpec.decimalValue, h]

theorem rejected :
  Text → ∀ slots purpose scale span op total,
    expandedResult purpose scale total = .ok (.Err .Unrepresentable) →
    finish slots purpose scale span op total = .ok (.Err (overflow span op), slots) := by
  intro text slots purpose scale span op total returned
  simp only [finish, returned, Std.bind_ok, publishSum, range_error text]

def StorageContractsFor (d : ExactDecimal) : Prop :=
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls
    (Fits 76 (RestatementView.value (toFixed d))) ∧
  BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else

def storageChoice (d : ExactDecimal) :=
  match d with
  | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
  | .Wide f => feelite.number.decimal_text.stored_number f

def StorageReturns (d : ExactDecimal) : Prop :=
  ∀ w, storageChoice d = .ok (some (.Wide w)) → StoreReturnsFor w

def StorageReturnsAt (s : WideSlots) (d : ExactDecimal) : Prop :=
  ∀ w, storageChoice d = .ok (some (.Wide w)) → StoreReturnsAt s w

def Published (q : ℚ) (r : core.result.Result ExactDecimal FixedExactError)
    (run : SlotOutcome Value) : Prop :=
  (∃ d, r = .Ok d) ∧
    Run (∀ d, r = .Ok d → SelectsNarrow (toFixed d) ∨ StorageReturns d) run
      (fun (out, next) => ValidSlots next ∧
        ∃ n, out = .Ok (.Number n) ∧
          toRational (RestatementView.stored n) = q ∧
          BoundarySpec.Classified (RestatementView.stored n) ∧
          DivisionNormalizeCanonical.Canonical (decimal (RestatementView.stored n).1))

def PublishedAt (s : WideSlots) (q : ℚ) (r : core.result.Result ExactDecimal FixedExactError)
    (run : SlotOutcome Value) : Prop :=
  (∃ d, r = .Ok d) ∧
    Run (∀ d, r = .Ok d → SelectsNarrow (toFixed d) ∨ StorageReturnsAt s d) run
      (fun (out, next) => ValidSlots next ∧
        ∃ n, out = .Ok (.Number n) ∧
          toRational (RestatementView.stored n) = q ∧
          BoundarySpec.Classified (RestatementView.stored n) ∧
          DivisionNormalizeCanonical.Canonical (decimal (RestatementView.stored n).1))

def StoredFor (purpose : SumPurpose) : Prop :=
  Text →
  ∀ slots scale span op total q r,
    expandedResult purpose scale total = .ok r → StoredView q r →
    (∀ d, r = .Ok d → StorageContractsFor d) →
    (¬ Fits 76 q → finish slots purpose scale span op total = .ok (.Err (overflow span op), slots)) ∧
    (Fits 76 q → ValidSlots slots →
      (∀ d, r = .Ok d → ¬ SelectsNarrow (toFixed d) → StoreValue) →
      PublishedAt slots q r (finish slots purpose scale span op total))

theorem stored_for (purpose : SumPurpose) : StoredFor purpose := by
  intro text slots scale span op total q r returned correct lib
  cases r with
  | Err error =>
    cases error
    exact ⟨fun _ => rejected text slots purpose scale span op total returned,
      fun fit => False.elim (correct (DecimalSum.machine_fits fit))⟩
  | Ok d =>
    let f := toFixed d
    have observed : DivisionSpec.exactValue (decimal f) = q ∧
        DivisionNormalizeCanonical.Canonical (decimal f) := correct
    obtain ⟨eq, canonical⟩ := observed
    have val : RestatementView.value f = q := by
      rw [number_value, BoundaryCommon.valueOf_eq] at eq
      rw [← rational_eq_value]
      exact eq
    obtain ⟨contracts, option⟩ := lib d rfl
    obtain ⟨success, outside⟩ :=
      BoundaryCommon.store_exact_of_classification DecimalClassificationProved.Calls.contracts
        option slots span op d contracts
    have finishEq : finish slots purpose scale span op total = publishSum slots span op (.Ok d) := by
      simp only [finish, returned, Std.bind_ok]
    constructor
    · intro bad
      rw [finishEq, publishSum, outside (by rwa [val]), range_error text, Std.bind_ok, Std.bind_ok]
      rfl
    · intro fit valid content
      rw [finishEq]
      have fits : Fits 76 (RestatementView.value f) := by rwa [val]
      have checked := success fits valid (content d rfl)
      have mapped := NumberStorageProof.run_map checked
        (f := fun (out, next) =>
          (((match out with | .Ok n => .Ok (.Number n) | .Err e => .Err e) : Outcome Value), next))
        (out := fun ((out, next) : Outcome Value × WideSlots) => ValidSlots next ∧
          ∃ n, out = .Ok (.Number n) ∧ toRational (RestatementView.stored n) = q ∧
            BoundarySpec.Classified (RestatementView.stored n) ∧
            DivisionNormalizeCanonical.Canonical (decimal (RestatementView.stored n).1))
        (by
          rintro ⟨out, next⟩ ⟨n, rfl, classification, encoded, valid', _, allowed⟩
          change n = RestatementView.encode (f, classification) at encoded
          have fields : RestatementView.stored n = (f, classification) := by
            rw [encoded, NumberStorageProof.encoded_fields (contracts.exponent fits)]
          refine ⟨valid', n, rfl, ?_, ?_, ?_⟩
          · rw [fields, toRational, val]
          · rw [fields]
            exact allowed
          · rwa [fields])
      refine ⟨⟨d, rfl⟩, mapped.1, fun returns => mapped.2 ?_⟩
      rcases returns d rfl with narrow | wide
      · exact Or.inl narrow
      · by_cases narrow : SelectsNarrow f
        · exact Or.inl narrow
        · have domain : Fits 76 (DecimalStoredNumber.rational f) := by
            rwa [rational_eq_value]
          have storageContracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
              (Fits 76 (DecimalStoredNumber.rational f)) := by
            rw [rational_eq_value]
            exact ⟨contracts.classification.contracts, contracts.exponent, contracts.branch, contracts.fromResidual⟩
          obtain ⟨classification, _, classified, selected, _⟩ :=
            DecimalStoredNumber.storage_selected f storageContracts
          obtain ⟨chosen, choice, fields, select⟩ := selected domain
          have storedChoice : storageChoice d = .ok (some chosen) :=
            (DecimalStoredNumber.stored_exact_eq d contracts.classification.contracts).trans choice
          obtain ⟨selected', computed, _, _, selects⟩ :=
            NumberStorageProof.selected (contracts.exponent fits) f classification
          have same := Result.ok_injective (select.symm.trans computed)
          rw [← same] at selects
          cases chosen with
          | Narrow n => exact (narrow (selects.mpr ⟨n, rfl⟩)).elim
          | Wide w =>
            have eq : w = ⟨f, classification⟩ := by
              rcases w with ⟨numeric, domain⟩
              change (numeric, domain) = (f, classification) at fields
              obtain ⟨numericEq, domainEq⟩ := Prod.mk.inj fields
              rw [numericEq, domainEq]
            exact Or.inr ⟨classification, classified, eq ▸ wide w storedChoice⟩

namespace Checks
def stored : Prop := StoredFor .Exact
end Checks

theorem stored : Checks.stored := stored_for .Exact

end
end Feelite.SumBoundary
