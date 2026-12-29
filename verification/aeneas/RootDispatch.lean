import PublicClassificationPremises
import PowerDiagnostics
import DecimalTextRenderingHost
import ExpLogShared
import TranscendentalEquality
import DecimalRootCaller
import DecimalClassificationProved
import NumericBinding
import ScalarCallBindings
import ScalarRound
import AggregateArithmetic

namespace Feelite.RootDispatch

open Aeneas Aeneas.Std BoundarySpec
open private make from PowerDiagnostics
open private read_fields from DecimalTextRenderingHost
noncomputable section
open DecimalStorage (Fits)
open OperandCall.value (Value)
open OutcomeCall.«syntax».names (TranscendentalBuiltin)
open PowerBudgetExtract.eval.state (Evaluation)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open feelite.number (WideSlots)
open ScalarFrames (Positional)
open ScalarArguments (single first)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_binding (IntegerSlots validate_call)
open StackExtract.eval.builtin_transcendental (evaluate exp)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments)
open PowerDiagnostics (Text numeric)
open TranscendentalCaller (ThenSome)
open DecimalRootCaller (PublicationReturns)
open RestatementView (StoredValue stored IsNarrow WideReads ValidSlots SelectsNarrow StoreValue Run)

def Checks.dispatch : Prop :=
  Positional → ∀ (s : Evaluation) (span : Span) (f : TranscendentalBuiltin)
    (op : Str) (args : BuiltinArguments),
    let run := eval_builtin_values s span (.Regular (.Transcendental f)) op args
    run = (do
      let (reply, slots') ← evaluate s.wide_slots s.automatic_scale f op span args.values
      .ok (reply, { s with wide_slots := slots' }))

theorem dispatch : Checks.dispatch := by
  intro lib s span f op args
  have bound : IntegerSlots.bind span (.Transcendental f) op args.values = .ok (.Ok ⟨none, none⟩) := by
    simp only [IntegerSlots.bind, Std.bind_ok, core.option.Option.map, lib.transpose,
      IntegerSlots.bind.closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call,
      core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair]
  simp only [eval_builtin_values, bound, validate_call, core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_ok]

def Checks.rejected : Prop :=
  ∀ slots (s : DecimalScale) (f : TranscendentalBuiltin) (op : Str) (span : Span)
    (xs : Slice Value) (failure : Failure), ValidSlots slots →
    check_numeric_arguments span op .One xs = .ok (.Err failure) →
    evaluate slots s f op span xs = .ok (.Err failure, slots)

theorem rejected : Checks.rejected := by
  intro slots s f op span xs failure _ bad
  simp only [evaluate, bad, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

noncomputable def invalid (span : Span) (op msg : Str) :=
  numeric span op (toStr "INVALID_ARGUMENT") msg

private theorem issue (t : Text) (span : Span) (op : Str) (msg : String)
    (h : msg.toByteArray.size ≤ U32.max) :
    evaluate.closure.Insts.CoreOpsFunctionFnTupleShared3StrShared4StrShared5StrEvaluationFailure.call
      (span, op) (toStr "INVALID_ARGUMENT", toStr msg h, feelite.eval.numeric.NUMERIC_CAUSE) =
    .ok (invalid span op (toStr msg h)) := by
  change (do
    let diagnostic ← feelite.diagnostic.Diagnostic.new
      (core.convert.IntoFrom feelite.alloc.string.String.Insts.CoreConvertFromShared0Str)
      span (toStr "INVALID_ARGUMENT") (toStr msg h)
    let operation ← feelite.diagnostic.Diagnostic.at_operation diagnostic op
    let explained ← feelite.diagnostic.Diagnostic.with_cause operation feelite.eval.numeric.NUMERIC_CAUSE
    feelite.eval.failure.semantic_stop explained) = _
  simp only [make t, bind_tc_ok, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
    feelite.diagnostic.Diagnostic.with_cause, core.convert.IntoFrom.into, t.2.1,
    feelite.eval.failure.semantic_stop, feelite.eval.numeric.NUMERIC_CAUSE, invalid, numeric]

def nullMessage : TranscendentalBuiltin → Str
  | .Sqrt => toStr "this numeric argument does not accept null"
  | .Log => toStr "log needs a numeric value; null is not accepted"
  | .Exp => toStr "exp needs a numeric value; null is not accepted"

def Checks.null_argument : Prop :=
  NumericBinding.Library → Text → ∀ slots (s : DecimalScale) (f : TranscendentalBuiltin)
    (op : Str) (span : Span), ValidSlots slots →
    evaluate slots s f op span (single .Null) = .ok (.Err (invalid span op (nullMessage f)), slots)

theorem null_argument : Checks.null_argument := by
  intro lib text slots s f op span _
  have accepted : check_numeric_arguments span op .One (single .Null) = .ok (.Ok ()) :=
    NumericBinding.single lib span op none
  cases f <;> simp only [evaluate, accepted, first, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    nullMessage, issue text]

theorem readOperand (n : Number) (read : IsNarrow n ∨ WideReads) :
    feelite.number.Number.exact_operand n = .ok (stored n).1 :=
  read_fields n (fun hn => read.resolve_left hn)

theorem operandValue (x : FixedExactDecimal) :
    DivisionSpec.exactValue x = RestatementView.value x := by
  rw [DivisionSpec.exactValue, DivisionProof.decimalValue_eq]
  unfold RestatementView.value RestatementView.coefficientValue DivisionSpec.coefficientValue
  cases x.negative <;> simp

noncomputable def negativeError (span : Span) (op : Str) :=
  invalid span op (toStr "sqrt is defined only for values at least zero")

private theorem negative_run :
  NumericBinding.Library → Text → ThenSome →
  ∀ slots (s : DecimalScale) op span n v, RestatementView.stored n = v →
    RestatementView.value v.1 < 0 → (IsNarrow n ∨ WideReads) →
    evaluate slots s .Sqrt op span (single (.Number n)) = .ok (.Err (negativeError span op), slots) := by
  intro lib text choose slots s op span n v fields neg read
  have accepted : check_numeric_arguments span op .One (single (.Number n)) = .ok (.Ok ()) :=
    NumericBinding.single lib span op (some n)
  have guard := TranscendentalCaller.sqrt_guard choose v.1 (by rwa [operandValue])
  simp only [evaluate, accepted, first, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    readOperand n read, fields, guard, StackExtract.core.option.Option.ok_or_else,
    evaluate.closure_1.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure.call_once, issue text,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, negativeError]

def Checks.negative : Prop :=
  NumericBinding.Library → Text → ThenSome →
  ∀ slots (s : DecimalScale) op span n v, ValidSlots slots → RestatementView.stored n = v →
    RestatementView.value v.1 < 0 → (IsNarrow n ∨ WideReads) →
    evaluate slots s .Sqrt op span (single (.Number n)) = .ok (.Err (negativeError span op), slots)

theorem negative : Checks.negative :=
  fun lib text choose slots s op span n v _ => negative_run lib text choose slots s op span n v

abbrev StorageDigitContracts := PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True

structure Contracts : Prop where
  arith : SampleRatioLeaves.Arithmetic
  choose : ThenSome
  digits : StorageDigitContracts
  binding : NumericBinding.Library

theorem contracts (c : AggregateArithmetic.Calls) (choose : ThenSome)
    (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (binding : NumericBinding.Library) : Contracts :=
  ⟨AggregateArithmetic.arithmetic c, choose, digits, binding⟩

def Root (s : DecimalScale) (x : ℚ) (v : FixedExactDecimal) : Prop :=
  Fits 76 (PublicClassificationSpec.valueOf v) ∧
    ∃ a b : ℕ, 0 < b ∧ (a : ℚ) / b * ((10 : ℚ) ^ (-(s.val : ℤ))) ^ 2 = x ∧
      SampleRatioSpec.Correct a b (-(s.val : ℤ)) (.Ok ⟨v.coefficient, v.exponent, v.negative⟩)

def Returned (r : Outcome Value) (v : FixedExactDecimal) : Prop :=
  ∃ n, r = .Ok (.Number n) ∧ (stored n).1 = v ∧
    value (stored n) = PublicClassificationSpec.valueOf v ∧ Classified (stored n)

def RootReport (span : Span) (op : Str) (s : DecimalScale) (x v : FixedExactDecimal) : Prop :=
  ∃ input, feelite_decnum.fixed_sqrt.NonnegativeRadicand.new x = .ok (some input) ∧
    RootCall.eval.builtin_transcendental.sqrt span op input s = .ok (.Ok v)

def RootSuccess (observes : WideSlots → Result (Outcome Value × WideSlots) → FixedExactDecimal → Prop) : Prop :=
  ∀ slots (s : DecimalScale) op span n, ValidSlots slots →
    let x := stored n
    (IsNarrow n ∨ WideReads) → s.val ≤ 38 → Fits 76 (value x) → 0 ≤ value x →
    ∃ v, RootReport span op s x.1 v ∧ Root s (value x) v ∧
      observes slots (evaluate slots s .Sqrt op span (single (.Number n))) v

def RootResult (slots : WideSlots) (run : Result (Outcome Value × WideSlots)) (v : FixedExactDecimal) : Prop :=
  (¬ SelectsNarrow v → StoreValue) →
  Run (PublicationReturns slots v) run (fun (r, out) =>
    (SelectsNarrow v → out = slots) ∧ ValidSlots out ∧ ((SelectsNarrow v ∨ StoreValue) → Returned r v))

theorem publish_eq (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal) :
    (do
      let (r, out) ← RootCall.eval.numeric.store slots span op v
      let mapped ← core.result.Result.map StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue r ()
      .ok (mapped, out)) = DecimalRootCaller.publishAs Value.Number slots span op v := by
  unfold DecimalRootCaller.publishAs
  apply congrArg (Std.bind (RootCall.eval.numeric.store slots span op v))
  funext pair
  obtain ⟨r, out⟩ := pair
  change (do
    let mapped ← core.result.Result.map StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue r ()
    .ok (mapped, out)) = .ok ((match r with | .Ok n => .Ok (.Number n) | .Err f => .Err f), out)
  cases r <;> simp only [core.result.Result.map,
    StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once,
    StackExtract.value.Value.Number.constructor, bind_tc_ok]

theorem resultOfStorage {slots : WideSlots} {span : Span} {op : Str} {v : FixedExactDecimal}
    (storage : DecimalRootCaller.RootStorageResult slots span op v) :
    RootResult slots (DecimalRootCaller.publishAs Value.Number slots span op v) v := by
  intro content
  let wrap : Outcome Number × WideSlots → Outcome Value × WideSlots := fun (r, out) =>
    ((match r with | .Ok n => .Ok (.Number n) | .Err e => .Err e), out)
  change Run (PublicationReturns slots v)
    (Std.bind (RootCall.eval.numeric.store slots span op v) (fun pair => .ok (wrap pair))) _
  apply NumberStorageProof.run_map (storage content)
  intro ⟨r, out⟩ ⟨valid, narrow, fields⟩
  refine ⟨narrow, valid, fun h => ?_⟩
  obtain ⟨n, rfl, same, classified⟩ := fields h
  exact ⟨n, rfl, same, by change PublicClassificationSpec.valueOf (stored n).1 = _; rw [same], classified.1⟩

theorem publishes_narrow
    (digits : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
    (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal)
    (fits : Fits 76 (PublicClassificationSpec.valueOf v)) (narrow : SelectsNarrow v) :
    ∃ n, IsNarrow n ∧ DecimalRootCaller.publishAs Value.Number slots span op v =
      .ok (.Ok (.Number n), slots) := by
  have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf v)) :=
    ⟨digits.classification, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩
  rw [BoundaryCommon.valueOf_eq] at contracts fits
  obtain ⟨r, _, _, someCase, _⟩ := DecimalStoredNumber.storage_selected v contracts
  obtain ⟨choice, selected, _, choiceRun⟩ := someCase fits
  obtain ⟨chosen, chosenRun, _, _, width⟩ := NumberStorageProof.selected (digits.exponent trivial) v r
  obtain ⟨n, eq⟩ := width.mp narrow
  rw [eq] at chosenRun
  have h := Result.ok_injective (choiceRun.symm.trans chosenRun)
  subst choice
  change RootCall.number.decimal_text.stored_number v = .ok (some (.Narrow n)) at selected
  refine ⟨.Narrow n, trivial, ?_⟩
  simp only [DecimalRootCaller.publishAs, RootCall.eval.numeric.store, selected,
    NumberStorageProof.place.1, Std.uncurry_apply_pair, Std.bind_ok]

private theorem storageValue (x : FixedExactDecimal) : PublicClassificationSpec.valueOf x = RestatementView.value x := by
  rw [BoundaryCommon.valueOf_eq]
  unfold RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
  cases x.negative <;> simp

def Checks.nonnegative : Prop := Contracts → RootSuccess RootResult

theorem nonnegative : Checks.nonnegative := by
  intro lib slots s op span n valid
  dsimp only
  intro read bound fits sign
  obtain ⟨input, v, guard, call, fit, spec, storage⟩ :=
    DecimalRootCaller.sqrt_of_contracts lib.arith lib.choose
      (DecimalClassificationProved.storageContracts lib.digits)
      slots span op (stored n).1 s valid bound
      fits sign
  have accepted : check_numeric_arguments span op .One (single (.Number n)) = .ok (.Ok ()) :=
    NumericBinding.single lib.binding span op (some n)
  refine ⟨v, ⟨input, guard, call⟩, ⟨fit, ?_⟩, ?_⟩
  · exact spec
  · simp only [evaluate, accepted, first, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      readOperand n read, guard, StackExtract.core.option.Option.ok_or_else, call]
    rw [publish_eq]
    exact resultOfStorage storage

def Checks.nonnegativeFromWords : Prop :=
  AggregateArithmetic.Calls → ThenSome → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → NumericBinding.Library →
  RootSuccess RootResult

theorem nonnegativeFromWords : Checks.nonnegativeFromWords :=
  fun c choose digits binding => nonnegative (contracts c choose digits binding)

def EvaluateRoot (observes : Evaluation → Result (Outcome Value × Evaluation) →
    FixedExactDecimal → Prop) : Prop :=
  Positional → Text → ∀ (s : Evaluation) span op (args : BuiltinArguments) n x,
    ValidSlots s.wide_slots → RestatementView.stored n = x → args.values = single (.Number n) →
    (IsNarrow n ∨ WideReads) →
    s.automatic_scale.val ≤ 38 → Fits 76 (RestatementView.value x.1) →
    let run := eval_builtin_values s span (.Regular (.Transcendental .Sqrt)) op args
    (RestatementView.value x.1 < 0 → run = .ok (.Err (negativeError span op), s)) ∧
    (0 ≤ RestatementView.value x.1 → ∃ v, RootReport span op s.automatic_scale x.1 v ∧
      Root s.automatic_scale (RestatementView.value x.1) v ∧ observes s run v)

def EvaluatedResult (s : Evaluation) (run : Result (Outcome Value × Evaluation))
    (v : FixedExactDecimal) : Prop :=
  (¬ SelectsNarrow v → StoreValue) →
  Run (PublicationReturns s.wide_slots v) run (fun (r, out) =>
    out = { s with wide_slots := out.wide_slots } ∧ (SelectsNarrow v → out = s) ∧
      ValidSlots out.wide_slots ∧ ((SelectsNarrow v ∨ StoreValue) → Returned r v))

def Checks.evaluated : Prop := Contracts → EvaluateRoot EvaluatedResult

theorem evaluated : Checks.evaluated := by
  intro lib pos text s span op args n x valid fields input read bound fit
  dsimp only
  rw [dispatch pos s span .Sqrt op args, input]
  constructor
  · intro neg
    rw [negative lib.binding text lib.choose _ _ _ _ _ _ valid fields neg read, Std.bind_ok]
    rfl
  · intro sign
    subst x
    obtain ⟨v, report, root, result⟩ := nonnegative lib s.wide_slots s.automatic_scale op span n
      valid read bound
      (by change Fits 76 (PublicClassificationSpec.valueOf (stored n).1); rwa [storageValue])
      (by change 0 ≤ PublicClassificationSpec.valueOf (stored n).1; rwa [storageValue])
    refine ⟨v, report, by simpa only [value, storageValue] using root, fun content => ?_⟩
    let wrap : Outcome Value × WideSlots → Outcome Value × Evaluation :=
      fun (reply, out) => (reply, { s with wide_slots := out })
    exact NumberStorageProof.run_map (f := wrap) (result content) (fun ⟨r, out⟩ ⟨same, ok, fields⟩ =>
      ⟨by cases s; rfl, fun hn => by rw [same hn], ok, fields⟩)


def Checks.evaluatedFromWords : Prop :=
  AggregateArithmetic.Calls → ThenSome → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → NumericBinding.Library →
  EvaluateRoot EvaluatedResult

theorem evaluatedFromWords : Checks.evaluatedFromWords :=
  fun c choose digits binding => evaluated (contracts c choose digits binding)

def SameReturned (a b : Outcome Value) : Prop :=
  (∃ f, a = .Err f ∧ b = .Err f) ∨
  (∃ x y, a = .Ok (.Number x) ∧ b = .Ok (.Number y) ∧ stored x = stored y)

def SameResult (a b : Result (Outcome Value × WideSlots)) : Prop :=
  (∃ error, a = .fail error ∧ b = .fail error) ∨
  (a = .div ∧ b = .div) ∨
  (∃ x y sx sy, a = .ok (x, sx) ∧ b = .ok (y, sy) ∧
    ValidSlots sx ∧ ValidSlots sy ∧ SameReturned x y)

def SameBeforeStorage (slots₁ slots₂ : WideSlots)
    (left right : Result (Outcome Value × WideSlots)) : Prop :=
  (∃ error, left = .fail error ∧ right = .fail error) ∨
  (left = .div ∧ right = .div) ∨
  (∃ error, left = .ok (.Err error, slots₁) ∧ right = .ok (.Err error, slots₂))

private theorem sqrt_run (binding : NumericBinding.Library) (slots : WideSlots)
    (s : DecimalScale) (op : Str) (span : Span) (n : Number) (x input : FixedExactDecimal)
    (read : IsNarrow n ∨ WideReads) (fields : (stored n).1 = x)
    (guard : feelite_decnum.fixed_sqrt.NonnegativeRadicand.new x = .ok (some input)) :
    evaluate slots s .Sqrt op span (single (.Number n)) = (do
      let r ← RootCall.eval.builtin_transcendental.sqrt span op input s
      match r with
      | .Ok v => DecimalRootCaller.publishAs Value.Number slots span op v
      | .Err f => .ok (.Err f, slots)) := by
  have accepted : check_numeric_arguments span op .One (single (.Number n)) = .ok (.Ok ()) :=
    NumericBinding.single binding span op (some n)
  simp only [evaluate, accepted, first, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    readOperand n read, fields, guard, StackExtract.core.option.Option.ok_or_else]
  apply congrArg (Std.bind (RootCall.eval.builtin_transcendental.sqrt span op input s))
  funext r
  cases r with
  | Ok v => simpa only [Std.bind_ok] using publish_eq slots span op v
  | Err f =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]

private theorem report_value {s : DecimalScale} {span : Span} {op : Str}
    {x input v w : FixedExactDecimal}
    (guard : feelite_decnum.fixed_sqrt.NonnegativeRadicand.new x = .ok (some input))
    (run : RootCall.eval.builtin_transcendental.sqrt span op input s = .ok (.Ok v))
    (report : RootReport span op s x w) : w = v := by
  obtain ⟨other, otherGuard, otherRun⟩ := report
  have h := Option.some.inj (Result.ok_injective (otherGuard.symm.trans guard))
  subst other
  rw [run] at otherRun
  exact core.result.Result.Ok.inj (Result.ok_injective otherRun).symm

private theorem report_present {s : DecimalScale} {span : Span} {op : Str}
    {x input : FixedExactDecimal}
    (guard : feelite_decnum.fixed_sqrt.NonnegativeRadicand.new x = .ok (some input))
    (report : ∃ v, RootReport span op s x v) :
    ∃ v, RootCall.eval.builtin_transcendental.sqrt span op input s = .ok (.Ok v) := by
  obtain ⟨v, other, otherGuard, run⟩ := report
  have h := Option.some.inj (Result.ok_injective (otherGuard.symm.trans guard))
  subst other
  exact ⟨v, run⟩

private theorem published_rejected (digits : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
    (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal)
    (outside : ¬ Fits 76 (PublicClassificationSpec.valueOf v)) :
    DecimalRootCaller.publishAs Value.Number slots span op v =
      DecimalRootCaller.overflowAs Value slots span op := by
  have rejected := BoundaryCommon.store_rejected slots span op v
    ⟨digits.classification, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩
    (by rwa [← storageValue])
  unfold DecimalRootCaller.publishAs DecimalRootCaller.overflowAs
  rw [rejected, Std.bind_assoc]
  apply congrArg (Std.bind (feelite.eval.numeric.range_overflow span op))
  funext f
  rw [Std.bind_ok]
  rfl

private theorem rangeStorage (digits : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
    (slots : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal) :
    (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots → (¬ SelectsNarrow v → StoreValue) →
      Run (PublicationReturns slots v) (DecimalRootCaller.publishAs Value.Number slots span op v)
        (fun r => ValidSlots r.2)) ∧
    (¬ Fits 76 (PublicClassificationSpec.valueOf v) → DecimalRootCaller.publishAs Value.Number slots span op v =
      DecimalRootCaller.overflowAs Value slots span op) := by
  refine ⟨fun fit valid content => ?_, published_rejected digits slots span op v⟩
  have storage := DecimalRootCaller.storage_run slots span op v valid
    ⟨digits.classification, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩ fit
  obtain ⟨post, returns⟩ := resultOfStorage storage content
  exact ⟨fun r h => (post r h).2.1, returns⟩


private theorem valid_of_wide_return (slots : WideSlots) (w : feelite.number.WideNumber)
    {out : RestatementView.Pointer × WideSlots}
    (heap : feelite.number.WideSlots.store slots w = .ok out) : ValidSlots slots := by
  by_contra bad
  have badIndex : ¬ slots.next.val < slots.slots.val.length := by
    rw [slots.slots.property]
    exact bad
  have read : Array.index_mut_usize slots.slots slots.next = .fail .arrayOutOfBounds := by
    simp only [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq,
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt badIndex), bind_tc_eq, Std.bind_fail]
  unfold feelite.number.WideSlots.store feelite.number.WideSlots.store_loop at heap
  simp only [Std.lift, Std.bind_ok] at heap
  rw [Std.loop.eq_1] at heap
  simp only [feelite.number.WideSlots.store_loop.body, read, Std.bind_fail] at heap
  exact fail_not_ok heap

private theorem same_place (w : feelite.number.NumberStorage) (a b : WideSlots)
    {n m : Number} {sa sb : WideSlots}
    (left : feelite.number.NumberStorage.place w a = .ok (n, sa))
    (right : feelite.number.NumberStorage.place w b = .ok (m, sb))
    (content : StoreValue ∨ (IsNarrow n ∧ IsNarrow m)) : n = m := by
  cases w with
  | Narrow narrow =>
    rw [NumberStorageProof.place.1] at left right
    exact (congrArg Prod.fst (Result.ok_injective left)).symm.trans
      (congrArg Prod.fst (Result.ok_injective right))
  | Wide wide =>
    unfold feelite.number.NumberStorage.place at left right
    obtain ⟨⟨pa, sl⟩, qa, ea⟩ := NumberStorageProof.bind_returned left
    obtain ⟨⟨pb, sr⟩, qb, eb⟩ := NumberStorageProof.bind_returned right
    have na : (.Wide pa : Number) = n := congrArg Prod.fst (Result.ok_injective ea)
    have nb : (.Wide pb : Number) = m := congrArg Prod.fst (Result.ok_injective eb)
    have writes : StoreValue := content.resolve_right (fun h => by simpa only [← na, IsNarrow] using h.1)
    have ha := (NumberStorageProof.wide_slots_store writes a wide (valid_of_wide_return a wide qa)).1 _ qa
    have hb := (NumberStorageProof.wide_slots_store writes b wide (valid_of_wide_return b wide qb)).1 _ qb
    rw [← na, ← nb, ha.1, hb.1]

theorem same_publication (slots₁ slots₂ : WideSlots) (span : Span) (op : Str) (v : FixedExactDecimal)
    (r₁ r₂ : Outcome Value × WideSlots)
    (left : DecimalRootCaller.publishAs Value.Number slots₁ span op v = .ok r₁)
    (right : DecimalRootCaller.publishAs Value.Number slots₂ span op v = .ok r₂)
    (content : StoreValue ∨ (∀ n, r₁.1 = .Ok (.Number n) ∨ r₂.1 = .Ok (.Number n) → IsNarrow n)) :
    SameReturned r₁.1 r₂.1 := by
  cases choice : RootCall.number.decimal_text.stored_number v with
  | vis e k =>
    simp only [DecimalRootCaller.publishAs, RootCall.eval.numeric.store, choice, Std.bind_vis] at left
    exact (vis_not_ok left).elim
  | div =>
    simp only [DecimalRootCaller.publishAs, RootCall.eval.numeric.store, choice, Std.bind_div] at left
    exact (div_not_ok left).elim
  | ret chosen =>
    cases chosen with
    | none =>
      simp only [DecimalRootCaller.publishAs, RootCall.eval.numeric.store, choice, Std.bind_ok,
        Std.bind_assoc] at left right
      obtain ⟨f, hf, eq₁⟩ := NumberStorageProof.bind_returned left
      obtain ⟨g, hg, eq₂⟩ := NumberStorageProof.bind_returned right
      have same := Result.ok_injective (hf.symm.trans hg)
      subst g
      exact Or.inl ⟨f, (congrArg Prod.fst (Result.ok_injective eq₁)).symm,
        (congrArg Prod.fst (Result.ok_injective eq₂)).symm⟩
    | some w =>
      simp only [DecimalRootCaller.publishAs, RootCall.eval.numeric.store, choice, Std.bind_ok,
        Std.bind_assoc] at left right
      obtain ⟨⟨n, sa⟩, pl, eq₁⟩ := NumberStorageProof.bind_returned left
      obtain ⟨⟨m, sb⟩, pr, eq₂⟩ := NumberStorageProof.bind_returned right
      change Std.bind (.ok (.Ok n, sa) : Result (Outcome Number × WideSlots)) _ = .ok r₁ at eq₁
      change Std.bind (.ok (.Ok m, sb) : Result (Outcome Number × WideSlots)) _ = .ok r₂ at eq₂
      rw [Std.bind_ok] at eq₁ eq₂
      have n1 : r₁.1 = .Ok (.Number n) := (congrArg Prod.fst (Result.ok_injective eq₁)).symm
      have n2 : r₂.1 = .Ok (.Number m) := (congrArg Prod.fst (Result.ok_injective eq₂)).symm
      have same := same_place w slots₁ slots₂ pl pr
        (content.imp_right (fun h => ⟨h n (.inl n1), h m (.inr n2)⟩))
      exact Or.inr ⟨n, m, n1, n2, congrArg stored same⟩

private theorem same_rejected (before : Outcome Value) (slots₁ slots₂ : WideSlots)
    (r₁ r₂ : Outcome Value × WideSlots)
    (left : (.ok (before, slots₁) : Result _) = .ok r₁)
    (right : (.ok (before, slots₂) : Result _) = .ok r₂)
    (failure : ∃ e, before = .Err e) : SameReturned r₁.1 r₂.1 := by
  obtain ⟨e, rfl⟩ := failure
  exact Or.inl ⟨e, (congrArg Prod.fst (Result.ok_injective left)).symm,
    (congrArg Prod.fst (Result.ok_injective right)).symm⟩

def Checks.same : Prop :=
  SampleRatioLeaves.Arithmetic → ThenSome → NumericBinding.Library → Text →
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  ∀ slots₁ slots₂ (s : DecimalScale) op span n m,
    (IsNarrow n ∨ WideReads) → (IsNarrow m ∨ WideReads) →
    let x := RestatementView.stored n
    let y := RestatementView.stored m
    RestatementView.value x.1 = RestatementView.value y.1 →
    let left := evaluate slots₁ s .Sqrt op span (single (.Number n))
    let right := evaluate slots₂ s .Sqrt op span (single (.Number m))
    (slots₁ = slots₂ → left = right) ∧
    ((RestatementView.value x.1 < 0 ∨ ((¬ ∃ v, RootReport span op s x.1 v) ∧
        (¬ ∃ v, RootReport span op s y.1 v))) → SameBeforeStorage slots₁ slots₂ left right) ∧
    (∀ r₁ r₂, left = .ok r₁ → right = .ok r₂ →
      (StoreValue ∨ (∀ n, r₁.1 = .Ok (.Number n) ∨ r₂.1 = .Ok (.Number n) → IsNarrow n)) →
      SameReturned r₁.1 r₂.1) ∧
    (∀ v, RootReport span op s x.1 v →
      (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots₁ → (¬ SelectsNarrow v → StoreValue) →
        Run (PublicationReturns slots₁ v) left (fun r => ValidSlots r.2)) ∧
      (¬ Fits 76 (PublicClassificationSpec.valueOf v) → left = DecimalRootCaller.overflowAs OperandCall.value.Value slots₁ span op)) ∧
    (∀ v, RootReport span op s y.1 v →
      (Fits 76 (PublicClassificationSpec.valueOf v) → ValidSlots slots₂ → (¬ SelectsNarrow v → StoreValue) →
        Run (PublicationReturns slots₂ v) right (fun r => ValidSlots r.2)) ∧
      (¬ Fits 76 (PublicClassificationSpec.valueOf v) → right = DecimalRootCaller.overflowAs OperandCall.value.Value slots₂ span op))

theorem same : Checks.same := by
  intro arithmetic choose binding text digits slots₁ slots₂ s op span n m read₁ read₂
  dsimp only
  intro eq
  rcases lt_or_ge (RestatementView.value (stored n).1) 0 with neg | nonneg
  · have neg₂ : RestatementView.value (stored m).1 < 0 := eq ▸ neg
    rw [negative_run binding text choose slots₁ s op span n (stored n) rfl neg read₁,
      negative_run binding text choose slots₂ s op span m (stored m) rfl neg₂ read₂]
    refine ⟨fun e => by rw [e], fun _ => Or.inr (Or.inr ⟨_, rfl, rfl⟩), ?_, ?_, ?_⟩
    · exact fun r₁ r₂ left right _ => same_rejected _ _ _ r₁ r₂ left right ⟨_, rfl⟩
    · intro v report
      obtain ⟨input, guard, _⟩ := report
      rw [TranscendentalCaller.sqrt_guard choose _ (by rwa [operandValue])] at guard
      cases Result.ok_injective guard
    · intro v report
      obtain ⟨input, guard, _⟩ := report
      rw [TranscendentalCaller.sqrt_guard choose _ (by rwa [operandValue])] at guard
      cases Result.ok_injective guard
  · have nonneg₂ : 0 ≤ RestatementView.value (stored m).1 := eq ▸ nonneg
    have make₁ := TranscendentalEquality.sqrt_accepts choose (stored n).1 (by rwa [operandValue])
    have make₂ := TranscendentalEquality.sqrt_accepts choose (stored m).1 (by rwa [operandValue])
    have sameKernel := TranscendentalEquality.same_root (MeanGrouping.padding arithmetic.shared)
      (ExpLogKernelPremises.discardContracts (ExpLogShared.align arithmetic) arithmetic.shared.divide)
      s span op (stored n).1 (stored m).1 (by simpa only [operandValue] using eq)
    have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
      DecimalClassificationProved.storageContracts digits
    rw [sqrt_run binding slots₁ s op span n _ _ read₁ rfl make₁,
      sqrt_run binding slots₂ s op span m _ _ read₂ rfl make₂, ← sameKernel]
    cases run : RootCall.eval.builtin_transcendental.sqrt span op (stored n).1 s with
    | ret result =>
      cases result with
      | Ok v =>
        simp only [Std.bind_ok]
        refine ⟨fun e => by rw [e], ?_, same_publication slots₁ slots₂ span op v, ?_, ?_⟩
        · rintro (neg | ⟨no, _⟩)
          · exact (not_lt.mpr nonneg neg).elim
          · exact (no ⟨v, (stored n).1, make₁, run⟩).elim
        · intro w report
          rw [report_value make₁ run report]
          exact rangeStorage contracts slots₁ span op v
        · intro w report
          rw [report_value make₂ (sameKernel.symm.trans run) report]
          exact rangeStorage contracts slots₂ span op v
      | Err f =>
        simp only [Std.bind_ok]
        refine ⟨fun e => by rw [e], fun _ => Or.inr (Or.inr ⟨_, rfl, rfl⟩), ?_, ?_, ?_⟩
        · exact fun r₁ r₂ left right _ => same_rejected _ _ _ r₁ r₂ left right ⟨_, rfl⟩
        · intro v report
          obtain ⟨w, impossible⟩ := report_present make₁ ⟨v, report⟩
          rw [run] at impossible
          cases Result.ok_injective impossible
        · intro v report
          obtain ⟨w, impossible⟩ := report_present make₂ ⟨v, report⟩
          rw [← sameKernel, run] at impossible
          cases Result.ok_injective impossible
    | div =>
      simp only [Std.bind_div]
      refine ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_, ?_⟩
      · exact fun _ _ left _ _ => (div_not_ok left).elim
      · intro v report
        obtain ⟨w, impossible⟩ := report_present make₁ ⟨v, report⟩
        rw [run] at impossible
        exact (div_not_ok impossible).elim
      · intro v report
        obtain ⟨w, impossible⟩ := report_present make₂ ⟨v, report⟩
        rw [← sameKernel, run] at impossible
        exact (div_not_ok impossible).elim
    | vis event k =>
      cases event with
      | fail error =>
        have failure : (Result.vis (.fail error) k : Result _) = .fail error := by
          rw [Result.fail_eq_vis]
          congr
          funext impossible
          exact PEmpty.elim impossible
        rw [failure] at run
        simp only [failure, Std.bind_fail]
        refine ⟨fun _ => trivial, fun _ => Or.inl ⟨error, rfl, rfl⟩, ?_, ?_, ?_⟩
        · exact fun _ _ left _ _ => (fail_not_ok left).elim
        · intro v report
          obtain ⟨w, impossible⟩ := report_present make₁ ⟨v, report⟩
          rw [run] at impossible
          exact (fail_not_ok impossible).elim
        · intro v report
          obtain ⟨w, impossible⟩ := report_present make₂ ⟨v, report⟩
          rw [← sameKernel, run] at impossible
          exact (fail_not_ok impossible).elim

end
end Feelite.RootDispatch
#print axioms Feelite.RootDispatch.dispatch
#print axioms Feelite.RootDispatch.rejected
#print axioms Feelite.RootDispatch.null_argument
#print axioms Feelite.RootDispatch.negative
#print axioms Feelite.RootDispatch.nonnegative
#print axioms Feelite.RootDispatch.evaluated
#print axioms Feelite.RootDispatch.nonnegativeFromWords
#print axioms Feelite.RootDispatch.evaluatedFromWords
#print axioms Feelite.RootDispatch.same
