import PublicClassificationPremises
import BoundaryCallerPremises
import ProductReader
import ProductDispatch
import MeanOutcome
import NumberStorageProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.ProductBoundary

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open RestatementView (stored IsNarrow WideReads StoreValue ValidSlots SelectsNarrow toFixed)
open AggregateRestatement (toRational)
open PowerDiagnostics (Text)
open BoundarySpec (Span SlotOutcome)
open OperandCall.value (Value)
open feelite.number (WideSlots Number)
open feelite.feelite_decnum (DecimalScale)
open SumBoundary (publishSum StoredView)
open StackExtract.eval.builtin_aggregate (product)

structure Contracts : Prop where
  mapping : ProductReader.Mapping
  copies : ProductReader.Copies
  arithmetic : ExactProductSpec.Premises

def KernelReturns (xs : Slice Value) (r : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) : Prop :=
  ∃ it, ProductReader.operands xs = .ok it ∧
    StackExtract.feelite_decnum.fixed_exact.product.fixed_product
      ProductReader.reader ProductReader.copy it = .ok (.Ok r)

noncomputable def ProductRun (slots : WideSlots) (xs : Slice Value) (span : Span) (op : Str) :
    SlotOutcome Value := do
  let (out, next) ← product slots xs op span
  .ok ((match out with
    | .Ok n => .Ok (.Number n)
    | .Err e => .Err e), next)


theorem run_eq (slots : WideSlots) (xs : Slice Value) (span : Span) (op : Str) :
    ProductRun slots xs span op =
      Std.bind (Std.bind (ProductReader.operands xs)
        (StackExtract.feelite_decnum.fixed_exact.product.fixed_product
          ProductReader.reader ProductReader.copy)) (publishSum slots span op) := by
  unfold ProductRun product ProductReader.operands ProductDispatch.operands
  simp only [core.slice.Slice.iter, Std.bind_ok, bind_tc_eq, Std.bind_assoc,
    ProductDispatch.projection]
  apply congrArg (Std.bind _)
  funext src
  apply congrArg (Std.bind _)
  funext result
  cases result with
  | Ok d =>
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      Std.bind_ok, publishSum]
    rfl
  | Err error =>
    cases error
    simp only [core.result.Result.map_err,
      product.closure_1.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorEvaluationFailure,
      product.closure_1.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorEvaluationFailure.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.uncurry_apply_pair, bind_tc_ok, publishSum]
    simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]

theorem run_of_kernel (slots : WideSlots) (xs : Slice Value) (span : Span) (op : Str)
    (src : SumReader.Filtered)
    (result : core.result.Result feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite.feelite_decnum.fixed_exact.normalized.FixedExactError)
    (operands : ProductReader.operands xs = .ok src)
    (calculated : StackExtract.feelite_decnum.fixed_exact.product.fixed_product
      ProductReader.reader ProductReader.copy src = .ok result) :
    ProductRun slots xs span op = publishSum slots span op result := by
  rw [run_eq, operands]
  erw [Std.bind_ok, calculated, Std.bind_ok]

def ProductReturn (slots : WideSlots) (xs : Slice Value) (span : Span) (op : Str)
    (ns : List Number) (run : SlotOutcome Value) : Prop :=
  (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
  let q := (ns.map (toRational ∘ stored)).prod
  (¬ Fits 76 q → run = publishSum slots span op (.Err .Unrepresentable)) ∧
  (Fits 76 q → ValidSlots slots →
    ∃ d, KernelReturns xs d ∧
      ((¬ SelectsNarrow (toFixed d) → StoreValue) → MeanBoundary.PublishedAt slots q (.Ok d) run))

def ResultOf.calculated : Prop :=
  Text →
  ∀ slots (xs : Slice Value) span op first rest,
    SumReader.Numbers xs (first :: rest) → rest.length < 2 ^ 63 →
    ProductReturn slots xs span op (first :: rest) (ProductRun slots xs span op)

def ResultOf.evaluated : Prop :=
  Text →
  ∀ slots (xs : Slice Value) scale span op ns,
    SumReader.Numbers xs ns → ns.length ≤ 2 ^ 63 →
    let run := StackExtract.eval.builtin_aggregate.evaluate slots (.Numeric .Product xs) scale span op
    if ns.length = 0 then run = .ok (.Ok .Null, slots)
    else ProductReturn slots xs span op ns run

def ResultOf.delivered : Prop :=
  Text → SumArguments.Backing → SumDispatch.Transpose →
  ∀ (s t : PowerBudgetExtract.eval.state.Evaluation) (span : Span) (op : Str)
    (args : StackExtract.eval.BuiltinArguments) (xs : Slice Value) (ns : List Number) (units : Usize),
    SumArguments.request span op args = .Ok xs →
    SumDispatch.cost args.values = .ok units →
    PowerBudgetExtract.eval.account_data s span op units = .ok (.Ok (), t) →
    SumReader.Numbers xs ns → ns.length ≤ 2 ^ 63 →
    let run := StackExtract.eval.eval_builtin_values s span
      (.Regular (.Aggregate (.Numeric .Product))) op args
    if ns.length = 0 then run = .ok (.Ok .Null, t)
    else ProductReturn t.wide_slots xs span op ns
      (do let (out, next) ← run; .ok (out, next.wide_slots)) ∧
      (∀ out next, run = .ok (out, next) → next = { t with wide_slots := next.wide_slots })

private theorem evaluated_of_calculated (product : ResultOf.calculated) : ResultOf.evaluated := by
  intro text slots xs scale span op ns numbers size
  have len : xs.val.length = ns.length := by rw [numbers, List.length_map]
  dsimp only
  rw [ProductDispatch.selection, len]
  cases ns with
  | nil => rfl
  | cons first rest =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
    exact product text slots xs span op first rest numbers (by simp only [List.length_cons] at size; omega)

private theorem delivered_of_calculated (product : ResultOf.calculated) : ResultOf.delivered := by
  intro text access transpose s t span op args xs ns units accepted count paid numbers size
  have len : xs.val.length = ns.length := by rw [numbers, List.length_map]
  have run := ProductDispatch.dispatch text access transpose s span op args
  rw [accepted] at run
  simp only [count, paid, Std.bind_ok, Std.uncurry_apply_pair, len] at run
  dsimp only
  rw [run]
  split
  · rfl
  · rename_i nonempty
    cases ns with
    | nil => exact (nonempty rfl).elim
    | cons first rest =>
      constructor
      · have projection :
          (do
            let (out, next) ← (do
              let (reply, slots) ← ProductDispatch.compute t.wide_slots xs t.automatic_scale span op
              .ok (reply, { t with wide_slots := slots }))
            .ok (out, next.wide_slots)) =
          ProductDispatch.compute t.wide_slots xs t.automatic_scale span op := by
          simp only [Std.bind_assoc]
          have identity : (fun (x : BoundarySpec.Outcome Value × WideSlots) => do
              let (out, next) ← (let (reply, slots) := x
                Result.ok (reply, { t with wide_slots := slots }))
              .ok (out, next.wide_slots)) = Result.ok := by
            funext ⟨out, slots⟩
            exact bind_tc_ok _ _
          exact (congrArg (Std.bind _) identity).trans (Std.bind_pure _)
        rw [projection]
        exact product text t.wide_slots xs span op first rest numbers
          (by simp only [List.length_cons] at size; omega)
      · intro reply next returned
        obtain ⟨⟨out, slots⟩, _, h⟩ := NumberStorageProof.bind_returned returned
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rfl

open private rational_eq_value from BoundaryCommon in
theorem publication_of_stored (slots : WideSlots) (span : Span) (op : Str) (q : ℚ)
    (r : core.result.Result feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite.feelite_decnum.fixed_exact.normalized.FixedExactError)
    (correct : StoredView q r)
    (storage : ∀ d, r = .Ok d → PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (Fits 76 (RestatementView.value (toFixed d))))
    (option : ∀ d, r = .Ok d →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse) :
    (¬ Fits 76 q → publishSum slots span op r = publishSum slots span op (.Err .Unrepresentable)) ∧
    (Fits 76 q → ValidSlots slots →
      ∃ d, r = .Ok d ∧ ((¬ SelectsNarrow (toFixed d) → StoreValue) →
        MeanBoundary.PublishedAt slots q (.Ok d) (publishSum slots span op r))) := by
  cases r with
  | Err error =>
    cases error
    exact ⟨fun _ => rfl, fun fits => False.elim (correct (DecimalSum.machine_fits fits))⟩
  | Ok d =>
    let f := toFixed d
    have observed : DivisionSpec.exactValue (SumLink.decimal f) = q ∧
        DivisionNormalizeCanonical.Canonical (SumLink.decimal f) := correct
    have val : RestatementView.value f = q := (SumLink.decimal_value f).symm.trans observed.1
    have contracts := storage d rfl
    obtain ⟨success, outside⟩ := BoundaryCommon.store_exact (option d rfl) slots span op d contracts
    constructor
    · intro bad
      have rejected : ¬ Fits 76 (RestatementView.value f) := by rwa [val]
      simp only [publishSum, outside rejected, Std.bind_assoc, Std.bind_ok,
        Std.uncurry_apply_pair]
    · intro fit valid
      refine ⟨d, rfl, ?_⟩
      intro content
      have fits : Fits 76 (RestatementView.value f) := by rwa [val]
      have mapped := NumberStorageProof.run_map (success fits valid content)
        (f := fun (out, next) =>
          (((match out with | .Ok n => .Ok (.Number n) | .Err e => .Err e) : BoundarySpec.Outcome Value), next))
        (out := fun ((out, next) : BoundarySpec.Outcome Value × WideSlots) => ValidSlots next ∧
          ∃ n, out = .Ok (.Number n) ∧ toRational (stored n) = q ∧
            BoundarySpec.Classified (stored n) ∧
            DivisionNormalizeCanonical.Canonical (SumLink.decimal (stored n).1))
        (by
          rintro ⟨out, next⟩ ⟨n, rfl, classification, encoded, valid', _, allowed⟩
          change n = RestatementView.encode (f, classification) at encoded
          have fields : stored n = (f, classification) := by
            rw [encoded, NumberStorageProof.encoded_fields (contracts.exponent fits)]
          refine ⟨valid', n, rfl, ?_, ?_, ?_⟩
          · rw [fields, toRational, val]
          · rw [fields]
            exact allowed
          · simpa only [fields] using observed.2)
      refine ⟨d, rfl, mapped.1, fun returns => mapped.2 ?_⟩
      rcases returns with narrow | wide
      · exact Or.inl narrow
      · by_cases narrow : SelectsNarrow f
        · exact Or.inl narrow
        · have domain : Fits 76 (DecimalStoredNumber.rational f) := by rwa [rational_eq_value]
          have storageContracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
              (Fits 76 (DecimalStoredNumber.rational f)) := by
            rw [rational_eq_value]
            exact contracts
          obtain ⟨classification, _, classified, selected, _⟩ :=
            DecimalStoredNumber.storage_selected f storageContracts
          obtain ⟨chosen, choice, fields, select⟩ := selected domain
          have storedChoice : SumBoundary.storageChoice d = .ok (some chosen) :=
            (DecimalStoredNumber.stored_exact_eq d contracts.classification).trans choice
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
              simp only [numericEq, domainEq]
            exact Or.inr ⟨classification, classified, eq ▸ wide w storedChoice⟩

private theorem calculated_of_result
    (result : ProductReader.Checks.result)
    (lib : Contracts)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse) :
    ResultOf.calculated := by
  intro _text slots xs span op first rest numbers size reads
  have read : RestatementView.WideReads ∨ IsNarrow first ∧ ∀ n ∈ rest, IsNarrow n :=
    reads.imp id (fun h => ⟨h first List.mem_cons_self, fun n hn => h n (List.mem_cons_of_mem _ hn)⟩)
  obtain ⟨src, _, _, r, start, _, returned, correct⟩ :=
    result storage.classification.search lib.mapping lib.copies lib.arithmetic xs first rest
      (stored first) (rest.map stored) numbers rfl rfl read size
  rw [run_of_kernel slots xs span op src r start returned]
  let q := ((first :: rest).map (toRational ∘ stored)).prod
  have correct : StoredView q r := by
    simpa only [q, List.map_cons, List.map_map, Function.comp_def] using correct
  have output := publication_of_stored slots span op q r correct
    (fun _ _ => ⟨storage.classification.contracts, fun _ => storage.exponent trivial,
      storage.branch, storage.fromResidual⟩)
    (fun _ _ => option)
  refine ⟨output.1, ?_⟩
  intro fit valid
  obtain ⟨d, rfl, published⟩ := output.2 fit valid
  exact ⟨d, ⟨src, start, returned⟩, published⟩

def Checks.calculated : Prop :=
  Contracts → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ResultOf.calculated

def Checks.evaluated : Prop :=
  Contracts → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ResultOf.evaluated

def Checks.delivered : Prop :=
  Contracts → Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ResultOf.delivered

private theorem evaluated_of_result (result : ProductReader.Checks.result) : Checks.evaluated :=
  fun library storage option => evaluated_of_calculated (calculated_of_result result library storage option)

private theorem delivered_of_result (result : ProductReader.Checks.result) : Checks.delivered :=
  fun library storage option => delivered_of_calculated (calculated_of_result result library storage option)

def Checks.fromWords : Prop :=
  ProductReader.Mapping → ProductReader.Copies → ProductReader.Arithmetic →
  Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ProductReader.Checks.result ∧ ResultOf.calculated ∧ ResultOf.evaluated ∧ ResultOf.delivered

private theorem from_words_of_result (result : ProductReader.Checks.result) : Checks.fromWords := by
  intro mapping copies arithmetic storage option
  have calculated := calculated_of_result result
    ⟨mapping, copies, ProductReader.premises arithmetic⟩ storage option
  exact ⟨result, calculated, evaluated_of_calculated calculated, delivered_of_calculated calculated⟩

def FromWords (goal : Prop) : Prop :=
  ProductReader.Mapping → ProductReader.Copies → ProductReader.Arithmetic → goal

theorem viaWords {goal : Prop} (body : Contracts → goal) : FromWords goal :=
  fun mapping copies arithmetic => body ⟨mapping, copies, ProductReader.premises arithmetic⟩

theorem calculated : Checks.calculated := calculated_of_result ProductReader.result

theorem evaluated : Checks.evaluated := evaluated_of_result ProductReader.result

theorem delivered : Checks.delivered := delivered_of_result ProductReader.result

theorem fromWords : Checks.fromWords := from_words_of_result ProductReader.result

end Feelite.ProductBoundary

#print axioms Feelite.ProductReader.read
#print axioms Feelite.ProductReader.result
#print axioms Feelite.ProductBoundary.calculated
#print axioms Feelite.ProductBoundary.evaluated
#print axioms Feelite.ProductBoundary.delivered
#print axioms Feelite.ProductBoundary.fromWords
