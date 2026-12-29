import AggregateFields
import SumFinish
import AggregateCallDispatch
import DecimalMean
import MedianPair
import BoundaryCommon
import NumberStorageSpec
import AggregateTerms
import AggregateCalls
import ExactProductProof
import MedianSelection

namespace Feelite.AggregatePublication

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open BoundarySpec (Span SlotOutcome)
open feelite.number (WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open OperandCall.value (Value)
open DecimalStorage (Fits)
open SumBoundary (publishSum StoredView)
open DivisionSpec (decimalValue)

def Produces (span : Span) (op : Str) (q : ℚ) (run : SlotOutcome Value) : Prop :=
  (Fits 76 q → ∃ n next, run = .ok (.Ok (.Number n), next) ∧
      toRational (RestatementView.stored n) = q ∧
      DivisionNormalizeCanonical.Canonical (SumLink.decimal (RestatementView.stored n).1) ∧
      BoundarySpec.Classified (RestatementView.stored n)) ∧
  (¬ Fits 76 q → Std.bind run (fun (out, _) => .ok out) =
      Std.bind (feelite.eval.numeric.range_overflow span op) (fun err => .ok (.Err err)))

theorem success_iff {span op q run} (produces : Produces span op q run) :
    (∃ n next, run = .ok (.Ok (.Number n), next)) ↔ Fits 76 q := by
  constructor
  · rintro ⟨n, next, call⟩
    by_contra outside
    have impossible := produces.2 outside
    rw [call, Std.bind_ok] at impossible
    obtain ⟨err, _, eq⟩ := NumberStorageProof.bind_returned impossible.symm
    cases Result.ok_injective eq
  · intro fit
    obtain ⟨n, next, call, _⟩ := produces.1 fit
    exact ⟨n, next, call⟩

def meanResult (span : Span) (op : Str) (q : ℚ) (n s : Nat) (k t : Int)
    (run : SlotOutcome Value) : Prop :=
  (DecimalMean.withinRange q n s k → Produces span op (decimalValue k t) run) ∧
  (¬ DecimalMean.withinRange q n s k →
    Std.bind run (fun (out, _) => .ok out) =
      Std.bind (feelite.eval.numeric.range_overflow span op) (fun err => .ok (.Err err)))

theorem mean_success_iff {span op q n s k t run} (produces : meanResult span op q n s k t run) :
    (∃ v next, run = .ok (.Ok (.Number v), next)) ↔
      DecimalMean.withinRange q n s k ∧ Fits 76 (decimalValue k t) := by
  constructor
  · rintro ⟨v, next, call⟩
    have inside : DecimalMean.withinRange q n s k := by
      by_contra outside
      have impossible := produces.2 outside
      rw [call, Std.bind_ok] at impossible
      obtain ⟨err, _, eq⟩ := NumberStorageProof.bind_returned impossible.symm
      cases Result.ok_injective eq
    exact ⟨inside, (success_iff (produces.1 inside)).mp ⟨v, next, call⟩⟩
  · exact fun h => (success_iff (produces.1 h.1)).mpr h.2

def MeanPublication (q : ℚ) (n s : Nat) (k t : Int)
    (r : core.result.Result ExactDecimal FixedExactError) : Prop :=
  (DecimalMean.withinRange q n s k → StoredView (decimalValue k t) r) ∧
    (¬ DecimalMean.withinRange q n s k → r = .Err .Unrepresentable)

def PublicationContent (r : core.result.Result ExactDecimal FixedExactError) : Prop :=
  ∀ d, r = .Ok d → ¬ SelectsNarrow (toFixed d) → StoreValue

def PublishedAt (slots : WideSlots) (q : ℚ)
    (r : core.result.Result ExactDecimal FixedExactError) (run : SlotOutcome Value) : Prop :=
  (∃ d, r = .Ok d) ∧
    Run (∀ d, r = .Ok d → NumberStorageSpec.StorageReturnsAt slots d) run
      (fun (out, next) => ValidSlots next ∧
        ∃ n, out = .Ok (.Number n) ∧
          toRational (RestatementView.stored n) = q ∧
          BoundarySpec.Classified (RestatementView.stored n) ∧
          DivisionNormalizeCanonical.Canonical (SumLink.decimal (RestatementView.stored n).1))

theorem stored (lib : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (slots : WideSlots) (span : Span) (op : Str) (q : ℚ)
    (r : core.result.Result ExactDecimal FixedExactError) (h : StoredView q r) :
    (¬ Fits 76 q → publishSum slots span op r = publishSum slots span op (.Err .Unrepresentable)) ∧
    (Fits 76 q → ValidSlots slots → PublicationContent r → PublishedAt slots q r (publishSum slots span op r)) := by
  cases r with
  | Err err =>
    cases err
    exact ⟨fun _ => rfl, fun fit => False.elim (h (DecimalSum.machine_fits fit))⟩
  | Ok d =>
    let f := toFixed d
    have facts : DivisionSpec.exactValue (SumLink.decimal f) = q ∧
        DivisionNormalizeCanonical.Canonical (SumLink.decimal f) := h
    have valueEq : RestatementView.value f = q := (SumLink.decimal_value f).symm.trans facts.1
    have contracts := lib.1 f
    obtain ⟨success, rejected⟩ := BoundaryCommon.store_exact lib.2 slots span op d contracts
    refine ⟨?_, ?_⟩
    · intro outside
      have rejectedValue : ¬ Fits 76 (RestatementView.value f) := by rwa [valueEq]
      simp [publishSum, rejected rejectedValue, Std.bind_assoc, Std.bind_ok]
    · intro fit valid content
      have fitValue : Fits 76 (RestatementView.value f) := by rwa [valueEq]
      have evaluated := success fitValue valid (content d rfl)
      refine ⟨⟨d, rfl⟩, ?_, ?_⟩
      · rintro ⟨out, outSlots⟩ call
        change Aeneas.Std.bind (feelite.eval.numeric.store_exact slots span op d) _ = _ at call
        obtain ⟨⟨storedResult, next⟩, run, output⟩ := NumberStorageProof.bind_returned call
        obtain ⟨n, hn, classification, encoded, validNext, _, classified⟩ := evaluated.1 _ run
        subst storedResult
        have pair := Result.ok_injective output
        cases pair
        change n = encode (f, classification) at encoded
        have fields : RestatementView.stored n = (f, classification) := by
          rw [encoded, NumberStorageProof.encoded_fields (contracts.exponent fitValue)]
        exact ⟨validNext, n, rfl, by rwa [toRational, fields], fields.symm ▸ classified,
          by rw [fields]; exact facts.2⟩
      · intro returns
        have ready := returns d rfl
        have enough : NumberStorageSpec.ReturnsAt slots f := by
          rcases ready with narrow | wide
          · exact Or.inl narrow
          have rationalFit : Fits 76 (DecimalStoredNumber.rational f) := by
            rw [show DecimalStoredNumber.rational f = RestatementView.value f from by
              unfold DecimalStoredNumber.rational RestatementView.value
                RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
              cases f.negative <;> simp]
            exact fitValue
          have selectContracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
              (Fits 76 (DecimalStoredNumber.rational f)) :=
            ⟨contracts.classification, fun _ => contracts.exponent fitValue, contracts.branch, contracts.fromResidual⟩
          obtain ⟨classification, _, classify, selected, _⟩ :=
            DecimalStoredNumber.storage_selected f selectContracts
          obtain ⟨choice, computed, fields, select⟩ := selected rationalFit
          cases choice with
          | Narrow n =>
            obtain ⟨_, run, _, _, width⟩ := NumberStorageProof.selected (contracts.exponent fitValue)
              f classification
            exact Or.inl (width.mpr ⟨n, Result.ok_injective (run.symm.trans select)⟩)
          | Wide w =>
            have fieldsEq : w = ⟨f, classification⟩ := by
              cases w with
              | mk numeric publicDomain =>
                exact congrArg
                  (fun v : StoredValue => (⟨v.1, v.2⟩ : feelite.number.WideNumber)) fields
            exact Or.inr ⟨classification, classify, fieldsEq ▸ wide w
              ((DecimalStoredNumber.stored_exact_eq d contracts.classification).trans computed)⟩
        obtain ⟨⟨out, next⟩, call⟩ := evaluated.2 enough
        refine ⟨(match out with | .Ok n => .Ok (.Number n) | .Err e => .Err e, next), ?_⟩
        cases out <;> simp [publishSum, call, Std.bind_ok]

theorem mean_stored (lib : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (slots : WideSlots) (span : Span) (op : Str) (q : ℚ) (n s : Nat) (k t : Int)
    (r : core.result.Result ExactDecimal FixedExactError) (h : MeanPublication q n s k t r) :
    (¬ DecimalMean.withinRange q n s k ∨ ¬ Fits 76 (decimalValue k t) →
      publishSum slots span op r = publishSum slots span op (.Err .Unrepresentable)) ∧
    (DecimalMean.withinRange q n s k → Fits 76 (decimalValue k t) →
      ValidSlots slots → PublicationContent r → PublishedAt slots (decimalValue k t) r (publishSum slots span op r)) := by
  refine ⟨?_, fun inside => (stored lib slots span op _ _ (h.1 inside)).2⟩
  intro outside
  by_cases inside : DecimalMean.withinRange q n s k
  · exact (stored lib slots span op _ _ (h.1 inside)).1 (outside.resolve_left (not_not_intro inside))
  · rw [h.2 inside]

end Feelite.AggregatePublication

namespace Feelite.AggregatePublication

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open BoundarySpec (Span)
open feelite.number (Number WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open RootCall.value (Value)
open DecimalStorage (Fits)
open DivisionSpec (exactValue decimalValue)
open SumBoundary (publishSum StoredView)
open feelite_decnum.fixed_division.mean_quotient (calculate)
open DivisionSpec (FixedExactDecimal)
open DivisionCorePremises (NormalizeResult)

def ForExactReturn (r : DivisionCorePremises.NormalizeResult)
    (post : core.result.Result ExactDecimal FixedExactError → Prop) : Prop :=
  match r with
  | .Ok f => ∃ d, StackExtract.aggregate_from_fixed (SumLink.fixed (DivisionSpec.toFixed f)) = .ok d ∧ post (.Ok d)
  | .Err .Unrepresentable => post (.Err .Unrepresentable)

private theorem from_fixed_fields (f : DivisionSpec.FixedExactDecimal)
    (canonical : DivisionNormalizeCanonical.Canonical f) :
    ∃ d, StackExtract.aggregate_from_fixed (SumLink.fixed f) = .ok d ∧
      toFixed d = SumLink.fixed f := by
  open feelite.feelite_decnum.fixed_exact.normalized in
  obtain ⟨lo, hi, a, b, shape⟩ := List.length_eq_four.mp f.coefficient.property
  unfold StackExtract.aggregate_from_fixed SumLink.fixed
  simp only [feelite.feelite_decnum.fixed_exact.normalized.StoredCoefficient.from_wide,
    Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  split
  · rename_i first
    split
    · rename_i second
      obtain ⟨n, packed, packedValue⟩ := TrailingZeros.packed_value lo hi
      change feelite.feelite_decnum.decimal_limb.coefficient_u128 lo hi = .ok n at packed
      rw [packed, Std.bind_ok, Std.bind_ok]
      have loBound := U64.lt_succ_max lo
      have low : (⟨BitVec.ofNat 64 (n.val % 2^64)⟩ : U64) = lo := by
        apply UScalar.eq_of_val_eq
        have eq : n.val % 2 ^ 64 = lo.val := by
          change lo.val < 2 ^ 64 at loBound
          omega
        change (BitVec.ofNat 64 (n.val % 2 ^ 64)).toNat = lo.val
        simpa only [BitVec.toNat_ofNat, Nat.mod_mod] using eq
      have high : (⟨BitVec.ofNat 64 (n.val / 2^64)⟩ : U64) = hi := by
        apply UScalar.eq_of_val_eq
        have eq : n.val / 2 ^ 64 = hi.val := by
          change lo.val < 2 ^ 64 at loBound
          omega
        have hiBound := U64.lt_succ_max hi
        change (BitVec.ofNat 64 (n.val / 2 ^ 64)).toNat = hi.val
        rw [BitVec.toNat_ofNat, eq, Nat.mod_eq_of_lt hiBound]
      simp only [feelite.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal]
      split
      · change 0 = lo.val + 2 ^ 64 * hi.val at packedValue
        have loZero : lo = 0#u64 := UScalar.eq_of_val_eq (by change lo.val = 0; omega)
        have hiZero : hi = 0#u64 := UScalar.eq_of_val_eq (by change hi.val = 0; omega)
        rw [loZero, hiZero] at shape
        have zero : DivisionSpec.coefficientValue f.coefficient = 0 := by
          unfold DivisionSpec.coefficientValue
          rw [shape]
          rfl
        have zeroExp : f.exponent = 0#i64 :=
          (IScalar.eq_equiv ..).2 (canonical.zero zero).1
        refine ⟨_, rfl, ?_⟩
        rw [feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal.ZERO,
          RestatementView.toFixed, zeroExp, (canonical.zero zero).2]
        change (⟨Array.make 4#usize [0#u64, 0#u64, 0#u64, 0#u64], 0#i64, false⟩ :
          feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal) =
          ⟨f.coefficient, 0#i64, false⟩
        congr 1
        exact Aeneas.Std.Array.ext _ _ shape.symm
      · refine ⟨_, rfl, ?_⟩
        change (⟨Array.make 4#usize
          [⟨BitVec.ofNat 64 (n.val % 2 ^ 64)⟩, ⟨BitVec.ofNat 64 (n.val / 2 ^ 64)⟩, 0#u64, 0#u64],
          f.exponent, f.negative⟩ : feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal) =
          ⟨f.coefficient, f.exponent, f.negative⟩
        rw [low, high]
        congr 1
        exact Aeneas.Std.Array.ext _ _ shape.symm
    · exact ⟨.Wide (SumLink.fixed f), by simp only [Std.bind_ok, SumLink.fixed,
        feelite.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal], rfl⟩
  · exact ⟨.Wide (SumLink.fixed f), by simp only [Std.bind_ok, SumLink.fixed,
      feelite.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal], rfl⟩

theorem for_stored (q : ℚ) (r : DivisionCorePremises.NormalizeResult)
    (h : StoredResultSpec.Stored q r)
    (post : core.result.Result ExactDecimal FixedExactError → Prop)
    (use : ∀ result, StoredView q result → post result) : ForExactReturn r post := by
  cases r with
  | Ok f =>
    obtain ⟨d, call, fields⟩ := from_fixed_fields (DivisionSpec.toFixed f) h.2
    refine ⟨d, call, use (.Ok d) ?_⟩
    change StoredResultSpec.Stored q (.Ok (.Wide (SumLink.decimal (toFixed d))))
    rw [fields]
    exact h
  | Err e =>
    cases e
    exact use (.Err .Unrepresentable) h

theorem for_mean (q : ℚ) (n s : ℕ) (k t : ℤ) (r : NormalizeResult)
    (result : DecimalMean.storedAt q n s k t r)
    (post : core.result.Result ExactDecimal FixedExactError → Prop)
    (use : ∀ answer, MeanPublication q n s k t answer → post answer) : ForExactReturn r post := by
  by_cases inside : DecimalMean.withinRange q n s k
  · exact for_stored _ r (result.1 inside) post (fun answer h =>
      use answer ⟨fun _ => h, fun outside => False.elim (outside inside)⟩)
  · have no := result.2 inside
    subst r
    exact use (.Err .Unrepresentable) ⟨fun impossible => False.elim (inside impossible), fun _ => rfl⟩

def EvenResult (post : Span → ℚ → Prop →
    core.result.Result ExactDecimal FixedExactError → Prop) : Prop :=
  SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch →
  DivisionLimbQuotientNarrow.IterCmpPremise → MedianPair.SelectionContracts → MedianPair.LeftMax →
  ∀ (span : Span) (xs : Slice Value) (ns : List Number) (vs : List StoredValue),
    NumericSlice xs ns → vs = ns.map RestatementView.stored → 0 < ns.length → ns.length % 2 = 0 →
    (∀ v ∈ vs, Fits 76 (toRational v)) →
    (∀ n ∈ ns, IsNarrow n ∨ WideReads) → ∀ (t : I32) {s : ℕ}, t.val = -(s : ℤ) →
    ∃ high low h l, MedianPair.EvenPair xs ns vs high low h l ∧
      let pair := [SumLink.decimal l.1, SumLink.decimal h.1]
      let q := toRational l + toRational h
      (∃ last n, DecimalMean.Prepared pair last n) ∧
      ∀ last n, DecimalMean.Prepared pair last n →
        ∃ k r, calculate last t n = .ok r ∧ DecimalMean.Rounded q 2 s k ∧
          DecimalMean.storedAt q 2 s k t.val
            (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) ∧
          ForExactReturn (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) (post span (decimalValue k t.val) (DecimalMean.withinRange q 2 s k))

def EvenTarget (post : Span → ℚ → Prop →
    core.result.Result ExactDecimal FixedExactError → Prop) : Prop :=
  PublicClassificationPremises.Contracts → EvenResult post

def EvenPublicationTarget : Prop :=
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  EvenResult fun span q within r =>
    ∀ slots, ValidSlots slots →
      (¬ within ∨ ¬ Fits 76 q →
        publishSum slots span (toStr "median") r =
          publishSum slots span (toStr "median") (.Err .Unrepresentable)) ∧
      (within → Fits 76 q → PublicationContent r →
        PublishedAt slots q r (publishSum slots span (toStr "median") r))

theorem even : EvenPublicationTarget := by
  intro lib groups p view cmp choice left span xs ns vs nums fields pos even fits reads t s scale
  have read : WideReads ∨ ∀ n ∈ ns, IsNarrow n := by
    by_cases h : WideReads
    · exact Or.inl h
    · exact Or.inr (fun n mem => (reads n mem).resolve_right h)
  obtain ⟨hi, lo, h, l, call, chosen, pairFields, middle, allowed⟩ :=
    MedianPair.even choice left xs ns vs 76 nums fields pos even fits read
  let pair := [SumLink.decimal l.1, SumLink.decimal h.1]
  have valid : ∀ x ∈ pair, Fits 76 (exactValue x) := by
    simpa [pair, SumLink.decimal_value, toRational] using allowed
  have totalEq : SumBandFoldSpec.total pair = toRational l + toRational h := by
    simp [SumBandFoldSpec.total, pair, SumLink.decimal_value, toRational]
  refine ⟨hi, lo, h, l, ⟨call, chosen, pairFields, middle⟩,
    DecimalMean.possible groups p pair (by simp [pair]) (by simp [pair]) valid, ?_⟩
  intro last divisor prepared
  obtain ⟨k, r, computed, rounded, result⟩ :=
    DecimalMean.calculate groups p view cmp (by simp [pair]) valid prepared t scale
  rw [← scale, totalEq] at result
  simp only [pair, List.length_cons, List.length_nil] at rounded result
  rw [totalEq] at rounded
  refine ⟨k, r, computed, rounded, result, ?_⟩
  apply for_mean _ 2 s k t.val _ result
  intro answer post slots validSlots
  have h := mean_stored lib slots span (toStr "median") _ 2 s k t.val answer post
  exact ⟨h.1, fun within fit => h.2 within fit validSlots⟩

theorem sum_mean :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (span : Span) (_c : MeanKernelSpec.Extracted) (_view : MeanFinish.Scratch)
    (_cmp : DivisionLimbQuotientNarrow.IterCmpPremise) (_acc : SignedSumAccumulatorSpec.Operations)
    (xs : SumGroupsSpec.Group),
    0 < xs.length → xs.length ≤ 2 ^ 20 → (∀ x ∈ xs, Fits 76 (exactValue x)) →
    ∀ (t : I32) {s : ℕ}, t.val = -(s : ℤ) →
      (∃ last n, DecimalMean.Prepared xs last n) ∧
      ∀ last n, DecimalMean.Prepared xs last n →
        (∃ k r, calculate last t n = .ok r ∧
          DecimalMean.Rounded (SumBandFoldSpec.total xs) xs.length s k ∧
          ForExactReturn (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) (fun result =>
            ∀ slots,
              let op := toStr "mean"
              let q := decimalValue k t.val
              let within := DecimalMean.withinRange (SumBandFoldSpec.total xs) xs.length s k
              (¬ within ∨ ¬ Fits 76 q →
                publishSum slots span op result = publishSum slots span op (.Err .Unrepresentable)) ∧
              (within → Fits 76 q → ValidSlots slots → PublicationContent result →
                PublishedAt slots q result (publishSum slots span op result)))) ∧
        (∃ r, feelite_decnum.wide.mean.store_sum last = .ok r ∧
          ForExactReturn (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) (fun result =>
            ∀ slots,
              let op := toStr "sum"
              let q := SumBandFoldSpec.total xs
              (¬ Fits 76 q →
                publishSum slots span op result = publishSum slots span op (.Err .Unrepresentable)) ∧
              (Fits 76 q → ValidSlots slots → PublicationContent result →
                PublishedAt slots q result (publishSum slots span op result)))) := by
  intro lib span c view cmp acc xs pos size valid t s scale
  obtain ⟨ready, all⟩ := AggregateCalls.sum_mean c view cmp acc xs pos size valid t scale
  refine ⟨ready, ?_⟩
  intro last divisor prepared
  obtain ⟨sum, k, mean, added, calculated, rounded, exactSum, exactMean, _, _⟩ := all last divisor prepared
  refine ⟨⟨k, mean, calculated, rounded, ?_⟩, ⟨sum, added, ?_⟩⟩
  · exact for_mean _ _ _ _ _ _ exactMean _ (fun answer h slots =>
      mean_stored lib slots span (toStr "mean") _ _ _ _ _ answer h)
  · exact for_stored _ _ exactSum _ (fun answer h slots => stored lib slots span (toStr "sum") _ answer h)

theorem product :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts → ∀ (span : Span) (_p : ExactProductSpec.Premises)
    (first : FixedExactDecimal) (rest : SumGroupsSpec.Group), rest.length < 2 ^ 63 →
    ∃ r, ExactProductControl.fixedProduct first rest = .ok r ∧
      ForExactReturn (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) (fun result =>
        ∀ slots,
          let q := ((first :: rest).map exactValue).prod
          let op := toStr "product"
          (¬ Fits 76 q →
            publishSum slots span op result = publishSum slots span op (.Err .Unrepresentable)) ∧
          (Fits 76 q → ValidSlots slots → PublicationContent result → PublishedAt slots q result (publishSum slots span op result))) := by
  intro lib span p first rest size
  obtain ⟨r, call, result, _⟩ := DecimalAggregate.product_outcome p first rest size
  exact ⟨r, call, for_stored _ _ result _ (fun answer h slots => stored lib slots span (toStr "product") _ answer h)⟩

open AggregateTerms (Input Reads Sorts sortBy raw Denominator)
open SumGroupsSpec (kept)
open SumBandFoldSpec (total zero)
open DecimalMean (Rounded)
open RootCall.eval.builtin_aggregate (prepare_terms)
open feelite_decnum

theorem prepare :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ {V I : Type} (span : Span)
    (_groups : SumGroupsSpec.Contracts) (_p : MeanKernelSpec.Premises)
    (_view : MeanFinish.Scratch) (_cmp : DivisionLimbQuotientNarrow.IterCmpPremise) (_order : Sorts sortBy)
    {input : Input V I} {src : V} {xs : List Number}
    (_read : Reads input src xs) (count : Usize) (_length : count.val = xs.length)
    (_pos : 0 < xs.length) (_size : xs.length ≤ 2 ^ 20)
    (_valid : ∀ x ∈ raw xs, Fits 76 (exactValue x)),
    (WideReads ∨ ∀ n ∈ xs, IsNarrow n) →
    ∃ ys out, prepare_terms input count src = .ok out ∧
      (∃ gs os, SumSpanRejectionSpec.Ready (raw xs) ys out.val gs os) ∧
      ∀ gs os, SumSpanRejectionSpec.Ready (raw xs) ys out.val gs os →
        let live := kept os
        let q := total (raw xs)
        SumSpanRejectionSpec.PairCall out.val q ∧ SumSpanRejectionSpec.WideCall live q ∧
        (∃ last, SumAcrossBandsSpec.Run (live.headD zero) live.tail last) ∧
        (∃ n, Denominator n (raw xs).length) ∧
        ∀ last, SumAcrossBandsSpec.Run (live.headD zero) live.tail last →
          (∃ r, wide.mean.store_sum last = .ok r ∧
            ForExactReturn (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) (fun result => ∀ slots,
              let op := toStr "sum"
              let run := publishSum slots span op result
              (¬ Fits 76 q → run = publishSum slots span op (.Err .Unrepresentable)) ∧
              (Fits 76 q → ValidSlots slots → PublicationContent result → PublishedAt slots q result run))) ∧
          ∀ n, Denominator n (raw xs).length → ∀ (t : I32) (s : ℕ), t.val = -(s : ℤ) →
            ∃ k r, fixed_division.mean_quotient.calculate last t n = .ok r ∧
              Rounded q (raw xs).length s k ∧
              ForExactReturn (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) (fun result => ∀ slots,
                let op := toStr "mean"
                let v := decimalValue k t.val
                let within := DecimalMean.withinRange q (raw xs).length s k
                let run := publishSum slots span op result
                (¬ within ∨ ¬ Fits 76 v → run = publishSum slots span op (.Err .Unrepresentable)) ∧
                (within → Fits 76 v → ValidSlots slots → PublicationContent result → PublishedAt slots v result run)) := by
  intro lib V I span groups p view cmp order input src xs read count length pos size valid reads
  obtain ⟨ys, out, call, _, _, _, ready, all⟩ :=
    AggregateTerms.aggregate groups p view cmp order read count length pos size valid reads
  refine ⟨ys, out, call, ready, ?_⟩
  intro gs os prepared
  obtain ⟨⟨pair, bands, existsRun, sums⟩, _, existsCount, means⟩ := all gs os prepared
  refine ⟨pair, bands, existsRun, existsCount, ?_⟩
  intro last run
  obtain ⟨r, sum, result, _⟩ := sums last run
  refine ⟨⟨r, sum, for_stored _ _ result _ (fun answer h slots =>
    stored lib slots span (toStr "sum") _ answer h)⟩, ?_⟩
  intro n denominator t s scale
  obtain ⟨k, mean, quotient, rounded, exactMean, _⟩ := means last n run denominator t s scale
  exact ⟨k, mean, quotient, rounded, for_mean _ _ _ _ _ _ exactMean _ (fun answer h slots =>
    mean_stored lib slots span (toStr "mean") _ _ _ _ _ answer h)⟩

end Feelite.AggregatePublication

#print axioms Feelite.AggregatePublication.success_iff
#print axioms Feelite.AggregatePublication.stored
#print axioms Feelite.AggregatePublication.mean_success_iff
#print axioms Feelite.AggregatePublication.sum_mean
#print axioms Feelite.AggregatePublication.even
#print axioms Feelite.AggregatePublication.product
#print axioms Feelite.AggregatePublication.prepare
