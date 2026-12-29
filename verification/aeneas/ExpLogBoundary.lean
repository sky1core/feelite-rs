import PublicClassificationPremises
import BoundaryStore
import ExpLogDispatch
import ExpLogKernelCalls
import TranscendentalStorage

namespace Feelite.ExpLogBoundary

open Aeneas Aeneas.Std BoundarySpec
open DecimalStorage (Fits)
open PowerDiagnostics (Text overflow)
open TranscendentalIntervalKernelFinal (limit ticks)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open feelite.number (WideSlots)
open feelite_decnum.fixed_exp_log (decimal_exp decimal_log)
open ScalarArguments (single)
open OperandCall.value (Value)
open OutcomeCall.syntax.names (TranscendentalBuiltin)
open StackExtract.eval.builtin_transcendental (evaluate exp)
open ExpLogKernelCalls (Calls LogCalls)
open RestatementView (StoredValue stored IsNarrow WideReads ValidSlots SelectsNarrow StoreValue withSlots)
open RootDispatch (Returned RootReport SameBeforeStorage SameReturned RootResult)
open DecimalRootCaller (PublicationReturns)
open private storageValue sqrt_run rangeStorage same_rejected from RootDispatch

structure Contracts : Prop where
  digits : (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
  binding : NumericBinding.Library

structure ExpContracts : Prop extends Contracts where
  arithmetic : ExpLogScalarKernels.ExpPremises

structure LogContracts : Prop extends Contracts where
  arithmetic : ExpLogScalarKernels.LogPremises
  choose : TranscendentalCaller.ThenSome

abbrev Run := Result (Outcome Value × WideSlots)

def Delivered (run : Run) (v : FixedExactDecimal) : Prop :=
  ∃ r slots, run = .ok (r, slots) ∧ Returned r v

def ResultOf.stored : Prop :=
  ∀ slots span op v, ValidSlots slots → Fits 76 (PublicClassificationSpec.valueOf v) →
    RootResult slots (DecimalRootCaller.publishAs OperandCall.value.Value.Number slots span op v) v

def Checks.stored : Prop := (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → ResultOf.stored

theorem stored : Checks.stored := by
  intro digits slots span op v valid fits
  have classification := digits.classification.contracts
  exact RootDispatch.resultOfStorage
    (DecimalRootCaller.storage_run slots span op v valid
      ⟨classification, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩ fits)

def Logarithm (s : DecimalScale) (x v : FixedExactDecimal) : Prop :=
  ExpLogAccuracySpec.LogContract x s ∧ decimal_log x s = .ok v ∧ Fits 76 (PublicClassificationSpec.valueOf v)

def LogTarget (observes : WideSlots → Run → FixedExactDecimal → Prop) : Prop :=
  Text → ∀ slots (s : DecimalScale) op span a x, ValidSlots slots → RestatementView.stored a = x → (IsNarrow a ∨ WideReads) →
    s.val ≤ 38 → Fits 76 (RestatementView.value x.1) →
    let run := evaluate slots s .Log op span (single (.Number a))
    (RestatementView.value x.1 ≤ 0 → run = .ok (.Err (ExpLogDispatch.logError span op), slots)) ∧
    (0 < RestatementView.value x.1 → ∃ v, Logarithm s x.1 v ∧ observes slots run v)

def ResultOf.logarithm : Prop := LogTarget RootResult
def Checks.logarithm : Prop := LogContracts → ResultOf.logarithm

theorem logarithm : Checks.logarithm := by
  intro lib text slots s op span a x valid fields read hs fit
  dsimp only
  refine ⟨fun le => ExpLogDispatch.log_invalid lib.binding text lib.choose slots s op span a x valid fields
    (by change PublicClassificationSpec.valueOf x.1 ≤ 0; rwa [storageValue]) read, ?_⟩
  intro pos
  have positive := (TranscendentalCaller.positive_iff x.1).mp
    (by rwa [RootDispatch.operandValue])
  obtain ⟨spec, v, kernel, range⟩ :=
    TranscendentalStorage.log_result lib.arithmetic x.1 s hs
      (by rwa [RootDispatch.operandValue]) positive.1 positive.2
  refine ⟨v, ⟨spec, kernel, ?_⟩, ?_⟩
  · rwa [storageValue, ← RootDispatch.operandValue]
  · rw [ExpLogDispatch.logarithm lib.binding lib.choose slots s op span a x fields read
      (by change 0 < PublicClassificationSpec.valueOf x.1; rwa [storageValue]), kernel, Std.bind_ok]
    exact stored lib.digits slots span op v valid (by rwa [storageValue, ← RootDispatch.operandValue])

def High (s : DecimalScale) (x : FixedExactDecimal) : Prop := limit s.val ≤ ticks x s.val

def Exponential (s : DecimalScale) (x v : FixedExactDecimal) : Prop :=
  ExpLogAccuracySpec.ExpContract x s ∧ decimal_exp x s = .ok (.Ok v) ∧ Fits 76 (PublicClassificationSpec.valueOf v)

def ExpTarget (observes : WideSlots → Run → FixedExactDecimal → Prop) : Prop :=
  Text → ∀ slots (s : DecimalScale) op span a x, ValidSlots slots → RestatementView.stored a = x → (IsNarrow a ∨ WideReads) →
    s.val ≤ 38 → Fits 76 (value x) →
    let run := evaluate slots s .Exp op span (single (.Number a))
    ((∃ out, run = .ok (.Err (overflow span op), out)) → High s x.1) ∧
    (High s x.1 → run = .ok (.Err (overflow span op), slots)) ∧
    ((∃ m v out, run = .ok (.Ok (.Number m), out) ∧
      (RestatementView.stored m).1 = v ∧ Holds (RestatementView.stored m) (PublicClassificationSpec.valueOf v) ∧ Exponential s x.1 v) →
      ¬ High s x.1) ∧
    (¬ High s x.1 → ∃ v, Exponential s x.1 v ∧ observes slots run v) ∧ ExpLogAccuracySpec.ExpContract x.1 s

def ResultOf.exponential : Prop := ExpTarget RootResult
private theorem stored_success
    (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal)
    (fits : Fits 76 (PublicClassificationSpec.valueOf v)) (r : Outcome Value × WideSlots)
    (returned : DecimalRootCaller.publishAs Value.Number slots span op v = .ok r) :
    ∃ n, r.1 = .Ok (.Number n) := by
  have classification := digits.classification.contracts
  obtain ⟨_, _, _, someCase, _⟩ := DecimalStoredNumber.storage_selected v
    ⟨classification, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩
  rw [BoundaryCommon.valueOf_eq] at fits
  obtain ⟨storage, selected, _, _⟩ := someCase fits
  change RootCall.number.decimal_text.stored_number v = .ok (some storage) at selected
  simp only [DecimalRootCaller.publishAs, RootCall.eval.numeric.store, selected, Std.bind_ok,
    Std.bind_assoc] at returned
  obtain ⟨⟨n, out⟩, _, packed⟩ := NumberStorageProof.bind_returned returned
  change Std.bind (.ok (.Ok n, out) : Result (Outcome Number × WideSlots)) _ = .ok r at packed
  rw [Std.bind_ok] at packed
  exact ⟨n, (congrArg Prod.fst (Result.ok_injective packed)).symm⟩

def Checks.exponential : Prop := ExpContracts → ResultOf.exponential

theorem exponential : Checks.exponential := by
  intro lib text slots s op span a x valid fields read hs fit
  dsimp only
  have run := ExpLogDispatch.exponential lib.binding slots s op span a x fields read
  obtain ⟨spec, overflowSpec, goodSpec⟩ :=
    TranscendentalStorage.exp_result lib.arithmetic x.1 s hs
      (by rw [RootDispatch.operandValue, ← storageValue]; exact fit)
  have bad (h : High s x.1) :
      evaluate slots s .Exp op span (single (.Number a)) = .ok (.Err (overflow span op), slots) := by
    rw [run]
    simp only [exp, overflowSpec.mpr h, Std.bind_ok, core.result.Result.map_err]
    change Std.bind (Std.bind (feelite.eval.numeric.range_overflow span op)
      (fun f => .ok (.Err f : Outcome FixedExactDecimal))) _ = _
    rw [PowerDiagnostics.range_error text, Std.bind_ok, Std.bind_ok]
  have good (h : ¬ High s x.1) :
      ∃ v, Exponential s x.1 v ∧
        evaluate slots s .Exp op span (single (.Number a)) =
          DecimalRootCaller.publishAs Value.Number slots span op v := by
    obtain ⟨v, kernel, range⟩ := goodSpec.mpr (lt_of_not_ge h)
    refine ⟨v, ⟨spec, kernel, by rwa [storageValue, ← RootDispatch.operandValue]⟩, ?_⟩
    simp only [run, exp, kernel, Std.bind_ok, core.result.Result.map_err]
  refine ⟨?_, bad, ?_, ?_, spec⟩
  · rintro ⟨out, ret⟩
    by_contra high
    obtain ⟨v, ⟨_, _, range⟩, eq⟩ := good high
    rw [eq] at ret
    obtain ⟨n, impossible⟩ := stored_success lib.digits slots span op v range _ ret
    cases impossible
  · rintro ⟨m, v, out, ret, _⟩ high
    rw [bad high] at ret
    cases congrArg Prod.fst (Result.ok_injective ret)
  · intro high
    obtain ⟨v, spec, eq⟩ := good high
    exact ⟨v, spec, eq ▸ stored lib.digits slots span op v valid spec.2.2⟩


def InRange (action : TranscendentalBuiltin) (x : StoredValue) (s : DecimalScale) : Prop :=
  match action with
  | .Sqrt => 0 ≤ RestatementView.value x.1
  | .Log => 0 < RestatementView.value x.1
  | .Exp => ¬ High s x.1

def KernelReturns (action : TranscendentalBuiltin) (span : Span) (op : Str) (s : DecimalScale)
    (x v : FixedExactDecimal) : Prop :=
  match action with
  | .Sqrt => RootReport span op s x v
  | .Log => 0 < PublicClassificationSpec.valueOf x ∧ decimal_log x s = .ok v
  | .Exp => decimal_exp x s = .ok (.Ok v)

def OutcomeTarget (observes : WideSlots → Run → FixedExactDecimal → Prop) : Prop :=
  Text → ∀ slots (s : DecimalScale) action span op a x, ValidSlots slots → RestatementView.stored a = x → (IsNarrow a ∨ WideReads) →
    s.val ≤ 38 → Fits 76 (value x) →
    let run := evaluate slots s action op span (single (.Number a))
    ((∃ m v out, run = .ok (.Ok (.Number m), out) ∧
      (RestatementView.stored m).1 = v ∧ Holds (RestatementView.stored m) (PublicClassificationSpec.valueOf v) ∧ Fits 76 (PublicClassificationSpec.valueOf v)) →
      InRange action x s) ∧
    ((∃ e out, run = .ok (.Err e, out)) → ¬ InRange action x s) ∧
    (¬ InRange action x s → ∃ e, run = .ok (.Err e, slots)) ∧
    (InRange action x s → ∃ v, KernelReturns action span op s x.1 v ∧
      Fits 76 (PublicClassificationSpec.valueOf v) ∧ observes slots run v)

def ResultOf.outcomes : Prop := OutcomeTarget RootResult
def Checks.outcomes : Prop := RootDispatch.Contracts → ExpContracts → LogContracts → ResultOf.outcomes

theorem outcomes : Checks.outcomes := by
  intro rootLib expLib logLib text slots s action span op a x valid fields read hs fit
  subst x
  dsimp only
  cases action with
  | Log =>
    by_cases pos : 0 < RestatementView.value (RestatementView.stored a).1
    · have accepted : 0 < BoundarySpec.value (RestatementView.stored a) := by
        change 0 < PublicClassificationSpec.valueOf (RestatementView.stored a).1
        rwa [storageValue]
      obtain ⟨_, good⟩ := logarithm logLib text slots s op span a (RestatementView.stored a)
        valid rfl read hs (by unfold BoundarySpec.value at fit; rwa [storageValue] at fit)
      obtain ⟨v, result, obs⟩ := good pos
      have evaluation := ExpLogDispatch.logarithm logLib.binding logLib.choose slots s op span a
        (RestatementView.stored a) rfl read accepted
      rw [result.2.1, Std.bind_ok] at evaluation
      refine ⟨fun _ => pos, ?_, fun h => (h pos).elim, fun _ => ⟨v, ⟨accepted, result.2.1⟩, result.2.2, obs⟩⟩
      rintro ⟨f, out, returned⟩
      rw [evaluation] at returned
      obtain ⟨n, impossible⟩ := stored_success logLib.digits slots span op v result.2.2 _ returned
      cases impossible
    · have rejected := ExpLogDispatch.log_invalid logLib.binding text logLib.choose slots s op span a
        (RestatementView.stored a) valid rfl (by change PublicClassificationSpec.valueOf (RestatementView.stored a).1 ≤ 0; rwa [storageValue, ← not_lt]) read
      refine ⟨?_, fun _ => pos, fun _ => ⟨_, rejected⟩, fun h => (pos h).elim⟩
      rintro ⟨n, v, out, returned, _⟩
      rw [rejected] at returned
      cases congrArg Prod.fst (Result.ok_injective returned)
  | Sqrt =>
    by_cases pos : 0 ≤ RestatementView.value (RestatementView.stored a).1
    · obtain ⟨v, report, result, obs⟩ :=
        RootDispatch.nonnegative rootLib slots s op span a valid read hs fit
          (by change 0 ≤ PublicClassificationSpec.valueOf (RestatementView.stored a).1; rwa [storageValue])
      refine ⟨fun _ => pos, ?_, fun h => (h pos).elim, fun _ => ⟨v, report, result.1, obs⟩⟩
      obtain ⟨input, guard, kernel⟩ := report
      have evaluation := sqrt_run rootLib.binding slots s op span a _ _ read rfl guard
      rw [kernel, Std.bind_ok] at evaluation
      rintro ⟨f, out, returned⟩
      rw [evaluation] at returned
      obtain ⟨n, impossible⟩ := stored_success rootLib.digits slots span op v result.1 _ returned
      cases impossible
    · have rejected := RootDispatch.negative rootLib.binding text rootLib.choose
        slots s op span a (RestatementView.stored a) valid rfl (lt_of_not_ge pos) read
      refine ⟨?_, fun _ => pos, fun _ => ⟨_, rejected⟩, fun h => (pos h).elim⟩
      rintro ⟨n, v, out, returned, _⟩
      rw [rejected] at returned
      cases congrArg Prod.fst (Result.ok_injective returned)
  | Exp =>
    obtain ⟨_, bad, _, good, _⟩ :=
      exponential expLib text slots s op span a (RestatementView.stored a) valid rfl read hs fit
    by_cases high : High s (RestatementView.stored a).1
    · refine ⟨?_, fun _ h => h high, fun _ => ⟨_, bad high⟩, fun h => (h high).elim⟩
      rintro ⟨n, v, out, returned, _⟩
      rw [bad high] at returned
      cases congrArg Prod.fst (Result.ok_injective returned)
    · obtain ⟨v, result, obs⟩ := good high
      refine ⟨fun _ => high, ?_, fun h => (h high).elim, fun _ => ⟨v, result.2.1, result.2.2, obs⟩⟩
      have evaluation := ExpLogDispatch.exponential expLib.binding slots s op span a
        (RestatementView.stored a) rfl read
      simp only [exp, result.2.1, Std.bind_ok, core.result.Result.map_err] at evaluation
      rintro ⟨f, out, returned⟩
      rw [evaluation] at returned
      obtain ⟨n, impossible⟩ := stored_success expLib.digits slots span op v result.2.2 _ returned
      cases impossible


private abbrev NarrowStorage : Prop :=
  DecimalClassificationProved.Calls ∧ PublicClassificationSpec.I64ToI32Contract ∧
    (∀ value : Option RestatementView.Classification,
      feelite.core.option.Option.Insts.CoreOpsTry_traitTry.branch value =
        .ok (match value with | none => .Break none | some x => .Continue x))

def ResultOf.same : Prop :=
  Text → ∀ slots₁ slots₂ (s : DecimalScale) action span op a b,
    (IsNarrow a ∨ WideReads) → (IsNarrow b ∨ WideReads) →
    let x := RestatementView.stored a
    let y := RestatementView.stored b
    RestatementView.value x.1 = RestatementView.value y.1 →
    let left := evaluate slots₁ s action op span (single (.Number a))
    let right := evaluate slots₂ s action op span (single (.Number b))
    let narrowStorage := DecimalClassificationProved.Calls ∧ PublicClassificationSpec.I64ToI32Contract ∧
      (∀ value : Option RestatementView.Classification,
        feelite.core.option.Option.Insts.CoreOpsTry_traitTry.branch value =
          .ok (match value with | none => .Break none | some x => .Continue x))
    (slots₁ = slots₂ → left = right) ∧
    (((¬ ∃ v, KernelReturns action span op s x.1 v) ∧
        (¬ ∃ v, KernelReturns action span op s y.1 v)) → SameBeforeStorage slots₁ slots₂ left right) ∧
    (∀ r₁ r₂, left = .ok r₁ → right = .ok r₂ →
      (StoreValue ∨ (∀ n, r₁.1 = .Ok (.Number n) ∨ r₂.1 = .Ok (.Number n) → IsNarrow n)) →
      SameReturned r₁.1 r₂.1) ∧
    (∀ v, KernelReturns action span op s x.1 v →
      (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots₁ → (¬ SelectsNarrow v → StoreValue) →
        RestatementView.Run (PublicationReturns slots₁ v ∧
          (SelectsNarrow v → narrowStorage)) left (fun r => ValidSlots r.2)) ∧
      (¬ Fits 76 (PublicClassificationSpec.valueOf v) → left = DecimalRootCaller.overflowAs OperandCall.value.Value slots₁ span op)) ∧
    (∀ v, KernelReturns action span op s y.1 v →
      (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots₂ → (¬ SelectsNarrow v → StoreValue) →
        RestatementView.Run (PublicationReturns slots₂ v ∧
          (SelectsNarrow v → narrowStorage)) right (fun r => ValidSlots r.2)) ∧
      (¬ Fits 76 (PublicClassificationSpec.valueOf v) → right = DecimalRootCaller.overflowAs OperandCall.value.Value slots₂ span op))

def Checks.same : Prop :=
  SampleRatioLeaves.Arithmetic → LimbDigitCount.BitWidth LimbDigitsCall.core.num.U64.bit_width →
    ExpLogShared.MulCarryNonzero → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → NumericBinding.Library → TranscendentalCaller.ThenSome →
    ResultOf.same

def Checks.fromWords : Prop :=
  LogCalls → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → NumericBinding.Library → TranscendentalCaller.ThenSome →
    ResultOf.stored ∧ ResultOf.logarithm ∧ ResultOf.exponential ∧ ResultOf.outcomes ∧ ResultOf.same


theorem expContracts (c : Calls) (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (binding : NumericBinding.Library) : ExpContracts :=
  ⟨⟨digits, binding⟩,
    ⟨ExpLogKernelCalls.premises c, ExpLogShared.firstMut (AggregateArithmetic.arithmetic c.base)⟩⟩

theorem logContracts (c : LogCalls) (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (binding : NumericBinding.Library) (someFn : TranscendentalCaller.ThenSome) : LogContracts :=
  ⟨⟨digits, binding⟩,
    ⟨ExpLogKernelCalls.premises c.toCalls,
      ExpLogKernelCalls.countDigits (AggregateArithmetic.arithmetic c.base) c.bitWidth, c.absolute⟩,
    someFn⟩

theorem contracts (c : LogCalls) (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (binding : NumericBinding.Library) (someFn : TranscendentalCaller.ThenSome) :
    ExpContracts ∧ LogContracts :=
  ⟨expContracts c.toCalls digits binding, logContracts c digits binding someFn⟩

private theorem publication_run
    (digits : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
    (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal) :
    (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots → (¬ SelectsNarrow v → StoreValue) →
      RestatementView.Run (PublicationReturns slots v ∧ (SelectsNarrow v → NarrowStorage))
        (DecimalRootCaller.publishAs Value.Number slots span op v) (fun r => ValidSlots r.2)) ∧
    (¬ Fits 76 (PublicClassificationSpec.valueOf v) → DecimalRootCaller.publishAs Value.Number slots span op v =
      DecimalRootCaller.overflowAs Value slots span op) := by
  have range := rangeStorage digits slots span op v
  refine ⟨fun fit valid content => ?_, range.2⟩
  obtain ⟨post, returns⟩ := range.1 fit valid content
  exact ⟨post, fun h => returns h.1⟩

private theorem compared_run
    (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (slots₁ slots₂ : WideSlots) (span : Span) (op : Str)
    (report : Result (Outcome FixedExactDecimal))
    (before₁ before₂ : FixedExactDecimal → Prop)
    (ret₁ : ∀ v, before₁ v ↔ report = .ok (.Ok v))
    (ret₂ : ∀ v, before₂ v ↔ report = .ok (.Ok v)) :
    let run (slots : WideSlots) : Run := do
      let result ← report
      match result with
      | .Ok v => DecimalRootCaller.publishAs Value.Number slots span op v
      | .Err f => .ok (.Err f, slots)
    (slots₁ = slots₂ → run slots₁ = run slots₂) ∧
      (((¬ ∃ v, before₁ v) ∧ (¬ ∃ v, before₂ v)) →
        SameBeforeStorage slots₁ slots₂ (run slots₁) (run slots₂)) ∧
      (∀ r₁ r₂, run slots₁ = .ok r₁ → run slots₂ = .ok r₂ →
        (StoreValue ∨ (∀ n, r₁.1 = .Ok (.Number n) ∨ r₂.1 = .Ok (.Number n) → IsNarrow n)) →
        SameReturned r₁.1 r₂.1) ∧
      (∀ v, before₁ v →
        (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots₁ → (¬ SelectsNarrow v → StoreValue) →
          RestatementView.Run (PublicationReturns slots₁ v ∧
            (SelectsNarrow v → NarrowStorage)) (run slots₁) (fun r => ValidSlots r.2)) ∧
        (¬ Fits 76 (PublicClassificationSpec.valueOf v) → run slots₁ = DecimalRootCaller.overflowAs Value slots₁ span op)) ∧
      (∀ v, before₂ v →
        (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots₂ → (¬ SelectsNarrow v → StoreValue) →
          RestatementView.Run (PublicationReturns slots₂ v ∧
            (SelectsNarrow v → NarrowStorage)) (run slots₂) (fun r => ValidSlots r.2)) ∧
        (¬ Fits 76 (PublicClassificationSpec.valueOf v) → run slots₂ = DecimalRootCaller.overflowAs Value slots₂ span op)) := by
  dsimp only
  have classification : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
    DecimalClassificationProved.storageContracts digits
  cases report with
  | ret res =>
    cases res with
    | Ok v =>
      simp only [Std.bind_ok]
      refine ⟨fun e => by rw [e], ?_, RootDispatch.same_publication slots₁ slots₂ span op v, ?_, ?_⟩
      · rintro ⟨left, _⟩
        exact (left ⟨v, (ret₁ v).mpr rfl⟩).elim
      · intro w report
        cases core.result.Result.Ok.inj (Result.ok_injective ((ret₁ w).mp report))
        exact publication_run classification slots₁ span op v
      · intro w report
        cases core.result.Result.Ok.inj (Result.ok_injective ((ret₂ w).mp report))
        exact publication_run classification slots₂ span op v
    | Err f =>
      simp only [Std.bind_ok]
      refine ⟨fun e => by rw [e], fun _ => Or.inr (Or.inr ⟨f, rfl, rfl⟩), ?_, ?_, ?_⟩
      · exact fun r₁ r₂ left right _ => same_rejected _ _ _ r₁ r₂ left right ⟨f, rfl⟩
      · intro v report
        cases Result.ok_injective ((ret₁ v).mp report)
      · intro v report
        cases Result.ok_injective ((ret₂ v).mp report)
  | div =>
    simp only [Std.bind_div]
    exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩),
      fun _ _ h _ _ => (div_not_ok h).elim, fun v h => (div_not_ok ((ret₁ v).mp h)).elim,
      fun v h => (div_not_ok ((ret₂ v).mp h)).elim⟩
  | vis event k =>
    cases event with
    | fail error =>
      have failure : (Result.vis (.fail error) k : Result _) = .fail error := by
        rw [Result.fail_eq_vis]
        congr
        funext impossible
        exact PEmpty.elim impossible
      simp only [failure, Std.bind_fail]
      exact ⟨fun _ => trivial, fun _ => Or.inl ⟨error, rfl, rfl⟩,
        fun _ _ h _ _ => (fail_not_ok h).elim,
        fun v h => (fail_not_ok (failure ▸ (ret₁ v).mp h)).elim,
        fun v h => (fail_not_ok (failure ▸ (ret₂ v).mp h)).elim⟩

private theorem exp_before (span : Span) (op : Str) (x v : FixedExactDecimal) (s : DecimalScale) :
    decimal_exp x s = .ok (.Ok v) ↔ exp span op x s = .ok (.Ok v) := by
  constructor
  · intro h
    simp only [exp, h, Std.bind_ok, core.result.Result.map_err]
  · intro h
    unfold exp at h
    obtain ⟨r, returned, value⟩ := NumberStorageProof.bind_returned h
    cases r with
    | Ok w =>
      have eq := core.result.Result.Ok.inj (Result.ok_injective value)
      rw [eq] at returned
      exact returned
    | Err e =>
      simp only [core.result.Result.map_err] at value
      obtain ⟨_, _, out⟩ := NumberStorageProof.bind_returned value
      cases Result.ok_injective out

private theorem log_before (x v : FixedExactDecimal) (s : DecimalScale) :
    decimal_log x s = .ok v ↔
      (decimal_log x s >>= fun w => .ok (.Ok w : Outcome FixedExactDecimal)) = .ok (.Ok v) := by
  change _ ↔ Std.bind (decimal_log x s) (fun w => .ok (.Ok w : Outcome FixedExactDecimal)) = _
  constructor
  · intro h
    rw [h, Std.bind_ok]
  · intro h
    obtain ⟨w, returned, value⟩ := NumberStorageProof.bind_returned h
    rw [core.result.Result.Ok.inj (Result.ok_injective value)] at returned
    exact returned

theorem same : Checks.same := by
  intro a width nonzero digits binding choose text slots₁ slots₂ s action span op n m read₁ read₂
  dsimp only
  intro eq
  have exactEq : DivisionSpec.exactValue (RestatementView.stored n).1 = DivisionSpec.exactValue (RestatementView.stored m).1 := by
    rw [RootDispatch.operandValue, RootDispatch.operandValue]
    exact eq
  cases action with
  | Sqrt =>
    have root := RootDispatch.same a choose binding text digits slots₁ slots₂ s op span n m read₁ read₂ eq
    refine ⟨root.1, fun reason => root.2.1 (Or.inr reason), root.2.2.1, ?_, ?_⟩
    · intro v report
      obtain ⟨good, refused⟩ := root.2.2.2.1 v report
      refine ⟨fun fit valid content => ?_, refused⟩
      obtain ⟨post, returns⟩ := good fit valid content
      exact ⟨post, fun h => returns h.1⟩
    · intro v report
      obtain ⟨good, refused⟩ := root.2.2.2.2 v report
      refine ⟨fun fit valid content => ?_, refused⟩
      obtain ⟨post, returns⟩ := good fit valid content
      exact ⟨post, fun h => returns h.1⟩
  | Log =>
    by_cases pos : 0 < RestatementView.value (RestatementView.stored n).1
    · have pos₂ : 0 < RestatementView.value (RestatementView.stored m).1 := eq ▸ pos
      have ⟨nz, sign⟩ := (TranscendentalCaller.positive_iff (RestatementView.stored n).1).mp
        (by rwa [RootDispatch.operandValue])
      have sign₂ := ((TranscendentalCaller.positive_iff (RestatementView.stored m).1).mp
        (by rwa [RootDispatch.operandValue])).2
      have kernel := ExpLogShared.logSame a (ExpLogKernelCalls.countDigits a width)
        (RestatementView.stored n).1 (RestatementView.stored m).1 s nz sign sign₂ exactEq
      rw [ExpLogDispatch.logarithm binding choose slots₁ s op span n _ rfl read₁
            (by change 0 < PublicClassificationSpec.valueOf (RestatementView.stored n).1; rwa [storageValue]),
          ExpLogDispatch.logarithm binding choose slots₂ s op span m _ rfl read₂
            (by change 0 < PublicClassificationSpec.valueOf (RestatementView.stored m).1; rwa [storageValue]), ← kernel]
      have both := compared_run digits slots₁ slots₂ span op
        (decimal_log (RestatementView.stored n).1 s >>= fun v => .ok (.Ok v))
        (KernelReturns .Log span op s (RestatementView.stored n).1) (KernelReturns .Log span op s (RestatementView.stored m).1)
        (fun v => by
          change (0 < PublicClassificationSpec.valueOf (RestatementView.stored n).1 ∧ _) ↔ _
          rw [storageValue, and_iff_right pos]
          exact log_before (RestatementView.stored n).1 v s)
        (fun v => by
          change (0 < PublicClassificationSpec.valueOf (RestatementView.stored m).1 ∧ _) ↔ _
          rw [storageValue, and_iff_right pos₂, ← kernel]
          exact log_before (RestatementView.stored n).1 v s)
      simpa only [bind_tc_eq, Std.bind_assoc, Std.bind_ok] using both
    · have nonpos₂ : ¬ 0 < RestatementView.value (RestatementView.stored m).1 := fun h => pos (eq.symm ▸ h)
      have closure (slots : WideSlots) (n : Number) (read : IsNarrow n ∨ WideReads)
          (nonpos : ¬ 0 < RestatementView.value (RestatementView.stored n).1) :
          evaluate slots s .Log op span (single (.Number n)) =
            .ok (.Err (ExpLogDispatch.logError span op), slots) :=
        ExpLogDispatch.log_invalid_run binding text choose slots s op span n _ rfl
          (by change PublicClassificationSpec.valueOf (RestatementView.stored n).1 ≤ 0; rwa [storageValue, ← not_lt]) read
      rw [closure slots₁ n read₁ pos, closure slots₂ m read₂ nonpos₂]
      refine ⟨fun e => by rw [e], fun _ => Or.inr (Or.inr ⟨_, rfl, rfl⟩), ?_, ?_, ?_⟩
      · exact fun r₁ r₂ left right _ => same_rejected _ _ _ r₁ r₂ left right ⟨_, rfl⟩
      · intro v report
        exact (pos (by simpa only [storageValue] using report.1)).elim
      · intro v report
        exact (nonpos₂ (by simpa only [storageValue] using report.1)).elim
  | Exp =>
    have kernel := ExpLogShared.expSame a nonzero (RestatementView.stored n).1 (RestatementView.stored m).1 s exactEq
    rw [ExpLogDispatch.exponential binding slots₁ s op span n _ rfl read₁,
      ExpLogDispatch.exponential binding slots₂ s op span m _ rfl read₂]
    have eqEntry : exp span op (RestatementView.stored n).1 s = exp span op (RestatementView.stored m).1 s := by
      simp only [exp, kernel]
    rw [← eqEntry]
    exact compared_run digits slots₁ slots₂ span op (exp span op (RestatementView.stored n).1 s)
      (KernelReturns .Exp span op s (RestatementView.stored n).1) (KernelReturns .Exp span op s (RestatementView.stored m).1)
      (exp_before span op (RestatementView.stored n).1 · s)
      (fun v => by
        change decimal_exp (RestatementView.stored m).1 s = _ ↔ _
        rw [← kernel]
        exact exp_before span op (RestatementView.stored n).1 v s)

theorem fromWords : Checks.fromWords := by
  intro c digits binding choose
  let arith := AggregateArithmetic.arithmetic c.base
  let e := expContracts c.toCalls digits binding
  let l := logContracts c digits binding choose
  exact ⟨stored digits, logarithm l, exponential e,
    outcomes ⟨arith, choose, digits, binding⟩ e l,
    same arith c.bitWidth c.nonzero digits binding choose⟩

end Feelite.ExpLogBoundary

#print axioms Feelite.ExpLogBoundary.stored
#print axioms Feelite.ExpLogBoundary.logarithm
#print axioms Feelite.ExpLogBoundary.exponential
#print axioms Feelite.ExpLogBoundary.contracts
#print axioms Feelite.ExpLogBoundary.fromWords
#print axioms Feelite.ExpLogBoundary.outcomes
#print axioms Feelite.ExpLogBoundary.same
