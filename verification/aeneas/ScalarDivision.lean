import ScalarCalls
import BinaryNumbers
import DecimalQuantize
import Batteries.Tactic.OpenPrivate
import DivisionRounding
import CoreWriter
import DecimalClassificationProved
import BoundaryDigits

namespace Feelite

open Aeneas Aeneas.Std
open feelite.feelite_decnum (DecimalScale)
open BoundarySpec BoundaryCallerSpec
open feelite.number (WideSlots)
open OperandCall.value (Value)
open OutcomeCall.«syntax».names (ScalarBuiltin)
open ScalarExtract.eval.builtin_scalar (evaluate operation)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments)
open OperatorOperands (inject wrap wrap_ok)
open PowerDiagnostics (Text numeric overflow range_error)
open BoundaryDivisionProof (fitsQuotient)
open RestatementView (stored ValidSlots WideReads IsNarrow Run StoreValue SelectsNarrow toFixed)
open BoundaryCallerPremises (OkOrElsePremise)
open private make from PowerDiagnostics
open private unfolded bind_division scale_iff from BoundaryDivisionProof
open private storage_return from DecimalQuantize
open feelite.eval.builtin_scalar (fixed_division issue)

noncomputable section

namespace ScalarDivision

inductive Function where
  | div
  | divround

def builtin : Function → ScalarBuiltin
  | .div => .Div
  | .divround => .Divround

def mode (f : Function) (s : DecimalScale) : DivisionKind :=
  match f with
  | .div => .Exact
  | .divround => .HalfEven s

def pair (x y : Value) : Slice Value :=
  Slice.from [x, y] (by simp; scalar_tac)

abbrev arguments (span : Span) (op : Str) (xs : Slice Value) :=
  check_numeric_arguments span op .Two xs

end ScalarDivision

namespace ScalarPair

open ScalarDivision (pair arguments mode)

inductive Call where
  | divide (f : ScalarDivision.Function)
  | modulo

def builtin : Call → ScalarBuiltin
  | .divide f => ScalarDivision.builtin f
  | .modulo => .Modulo

def applyCall (slots : WideSlots) (f : Call) (s : DecimalScale) (span : Span) (op : Str) (a b : Number) :
    SlotOutcome Number :=
  match f with
  | .divide d => fixed_division slots span op (Array.make 2#usize [a, b]) (mode d s)
  | .modulo => feelite.eval.builtin_scalar.modulo slots span op a b

theorem mapped (v : Outcome Number) :
    core.result.Result.map ScalarExtract.P.Insts.CoreOpsFunctionFnOnceTupleNumberValue v
      ScalarExtract.value.Value.Number.constructor =
      (match v with | .Ok n => .ok (.Ok (.Number n)) | .Err f => .ok (.Err f)) := by
  cases v <;>
    simp only [core.result.Result.map,
      ScalarExtract.P.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once,
      ScalarExtract.value.Value.Number.constructor, bind_tc_ok]

def Checks.rejected : Prop :=
  ∀ (slots : WideSlots) (f : Call) (s : DecimalScale) (op : Str) (xs : Slice Value) (span : Span) (failure : Failure),
    arguments span op xs = .ok (.Err failure) →
    evaluate slots s (builtin f) op xs span = .ok (.Err failure, slots)

theorem rejected : Checks.rejected := by
  intro slots f s op xs span failure h
  unfold arguments at h
  cases f
  case' divide d => cases d
  all_goals simp only [builtin, ScalarDivision.builtin, evaluate, operation, Std.bind_ok, Std.uncurry_apply_pair, h,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem issue (text : Text) (span : Span) (operation code : Str) (msg : String)
    (h : msg.toByteArray.size ≤ U32.max) :
    feelite.eval.builtin_scalar.issue span operation code (toStr msg h) =
      .ok (numeric span operation code (toStr msg h)) := by
  simp only [feelite.eval.builtin_scalar.issue, make text, Std.bind_ok,
    feelite.diagnostic.Diagnostic.at_operation, feelite.diagnostic.Diagnostic.with_cause,
    core.convert.IntoFrom.into, text.2.1, feelite.eval.failure.semantic_stop,
    feelite.eval.numeric.NUMERIC_CAUSE, numeric]

theorem wrap_run {P : Prop} {run : SlotOutcome Number} {observe : Number → WideSlots → Prop}
    (checked : Run P run (fun (out, next) => ∃ n, out = .Ok n ∧ observe n next)) :
    Run P (wrap run) (fun (out, next) => ∃ n, out = .Ok (.Number n) ∧ observe n next) := by
  constructor
  · intro r returned
    cases raw : run using Result.cases with
    | ret pair =>
      obtain ⟨n, number, fields⟩ := checked.1 pair raw
      obtain ⟨result, slots⟩ := pair
      change result = .Ok n at number
      subst result
      simp only [raw, wrap_ok] at returned
      rw [← Result.ok_injective returned]
      exact ⟨n, rfl, fields⟩
    | vis _ _ => simp [wrap, raw] at returned
    | div => simp [wrap, raw] at returned
  · intro returns
    obtain ⟨⟨out, next⟩, result⟩ := checked.2 returns
    rw [result]
    cases out <;> simp [wrap]

theorem publish (option : NumberStorageSpec.StoreExactPremises)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (slots : WideSlots) (span : Span) (op : Str)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (fit : DecimalStorage.Fits 76 (RestatementView.value (toFixed d)))
    (valid : ValidSlots slots) (content : ¬ SelectsNarrow (toFixed d) → StoreValue) :
    Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d)
      (wrap (feelite.eval.numeric.store_exact slots span op d))
      (fun (out, next) => ValidSlots next ∧
        ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) (PublicClassificationSpec.valueOf (toFixed d))) := by
  have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
    DecimalClassificationProved.storageContracts storage
  have library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
    ⟨fun _ => ⟨contracts.classification, fun _ => contracts.exponent trivial,
      contracts.branch, contracts.fromResidual⟩, option⟩
  have checked := BoundaryFinalStatementTypes.store_success BoundaryCommon.store_exact library
    slots span op d (.ok (some d)) rfl fit valid
    (fun other run => by
      have equal : other = d := Option.some.inj (Result.ok_injective run).symm
      subst other
      exact content)
  have wrapped := wrap_run
    (observe := fun n next => ValidSlots next ∧ Holds (stored n) (PublicClassificationSpec.valueOf (toFixed d))) checked
  constructor
  · rintro ⟨result, next⟩ returned
    obtain ⟨n, eq, state, fields⟩ := wrapped.1 (result, next) returned
    exact ⟨state, n, eq, fields⟩
  · intro returns
    apply wrapped.2
    intro other run
    dsimp only
    intro c classified
    have equal : other = d := Option.some.inj (Result.ok_injective run).symm
    subst other
    rcases storage_return slots d contracts fit (returns.elim Or.inl id) with narrow | wide
    · exact Or.inl narrow
    · obtain ⟨tag, tagRun, returns⟩ := wide
      have same := Result.ok_injective (tagRun.symm.trans classified)
      subst c
      exact Or.inr returns

theorem size (x y : Value) : (pair x y).len = 2#usize := rfl

theorem left (x y : Value) : (pair x y).index_usize 0#usize = .ok x := rfl

theorem right (x y : Value) : (pair x y).index_usize 1#usize = .ok y := rfl

def Checks.dispatch : Prop :=
  ∀ (slots : WideSlots) (f : Call) (s : DecimalScale) (op : Str) (x y : Option Number) (span : Span),
    let xs := pair (inject x) (inject y)
    evaluate slots s (builtin f) op xs span = (do
      let checked ← check_numeric_arguments span op .Two xs
      match checked with
      | .Err failure => .ok (.Err failure, slots)
      | .Ok _ =>
        match x, y with
        | some a, some b => wrap (applyCall slots f s span op a b)
        | _, _ => failedWithSlots slots (feelite.eval.builtin_scalar.issue span op (toStr "INVALID_ARGUMENT")
            (toStr "this numeric argument does not accept null")))

theorem dispatch : Checks.dispatch := by
  intro slots f s op x y span
  dsimp only
  cases f
  case' divide d => cases d
  all_goals simp only [builtin, ScalarDivision.builtin, evaluate, operation, Std.bind_ok, Std.uncurry_apply_pair,
    size, ↓reduceIte, left, right]
  all_goals
    congr 1
    funext checked
    cases checked with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]
    | Ok accepted =>
      cases x <;> cases y <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, inject, mapped,
          applyCall, mode, wrap, Bool.false_eq_true, ↓reduceIte]
      all_goals first | rfl | (
        congr 1
        funext raw
        obtain ⟨out, next⟩ := raw
        cases out <;> simp only [Std.bind_ok, Std.uncurry_apply_pair])

def Checks.null_argument : Prop :=
  Text → ∀ (slots : WideSlots) (f : Call) (s : DecimalScale) (op : Str) (x y : Option Number)
      (span : Span),
    arguments span op (pair (inject x) (inject y)) = .ok (.Ok ()) →
    x = none ∨ y = none →
    evaluate slots s (builtin f) op (pair (inject x) (inject y)) span =
      .ok (.Err (numeric span op (toStr "INVALID_ARGUMENT")
        (toStr "this numeric argument does not accept null")), slots)

theorem null_argument : Checks.null_argument := by
  intro text slots f s op x y span h nil
  unfold arguments at h
  rw [dispatch slots f s op x y span, h, Std.bind_ok]
  rcases nil with rfl | rfl
  · simp only [failedWithSlots, ScalarPair.issue text, Std.bind_ok]
  · cases x <;> simp only [failedWithSlots, ScalarPair.issue text, Std.bind_ok]

end ScalarPair

namespace ScalarDivision

def Checks.rejected : Prop :=
  ∀ (slots : WideSlots) (f : Function) (s : DecimalScale) (op : Str) (xs : Slice Value) (span : Span) (failure : Failure),
    arguments span op xs = .ok (.Err failure) →
    evaluate slots s (builtin f) op xs span = .ok (.Err failure, slots)

theorem rejected : Checks.rejected := by
  intro slots f
  exact ScalarPair.rejected slots (.divide f)

def Checks.dispatch : Prop :=
  ∀ (slots : WideSlots) (f : Function) (s : DecimalScale) (op : Str) (x y : Option Number) (span : Span),
    let xs := pair (inject x) (inject y)
    evaluate slots s (builtin f) op xs span = (do
      let checked ← check_numeric_arguments span op .Two xs
      match checked with
      | .Err failure => .ok (.Err failure, slots)
      | .Ok _ =>
        match x, y with
        | some a, some b => wrap (fixed_division slots span op (Array.make 2#usize [a, b]) (mode f s))
        | _, _ => failedWithSlots slots (issue span op (toStr "INVALID_ARGUMENT")
            (toStr "this numeric argument does not accept null")))

theorem dispatch : Checks.dispatch := by
  intro slots f
  exact ScalarPair.dispatch slots (.divide f)

def Checks.null_argument : Prop :=
  Text → ∀ (slots : WideSlots) (f : Function) (s : DecimalScale) (op : Str) (x y : Option Number)
      (span : Span),
    arguments span op (pair (inject x) (inject y)) = .ok (.Ok ()) →
    x = none ∨ y = none →
    evaluate slots s (builtin f) op (pair (inject x) (inject y)) span =
      .ok (.Err (numeric span op (toStr "INVALID_ARGUMENT")
        (toStr "this numeric argument does not accept null")), slots)

theorem null_argument : Checks.null_argument := by
  intro text slots f
  exact ScalarPair.null_argument text slots (.divide f)

def Checks.division : Prop :=
  Text → feelite.Feelite.DivisionCorePremises.Contracts → BoundaryFinalStatementTypes.OperandSearch →
    PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
    ∀ (slots : feelite.number.WideSlots) (f : Function) (s : DecimalScale) (op : Str) (a b : Number)
      (span : Span),
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    s.val ≤ 38 → arguments span op (pair (.Number a) (.Number b)) = .ok (.Ok ()) →
    let k := mode f s
    let q := RestatementView.value (stored a).1 / RestatementView.value (stored b).1
    let run := evaluate slots s (builtin f) op (pair (.Number a) (.Number b)) span
    (RestatementView.value (stored b).1 = 0 → run = .ok (.Err (numeric span op (toStr "DIVISION_BY_ZERO")
      (toStr "a zero divisor has no quotient")), slots)) ∧
    (RestatementView.value (stored b).1 ≠ 0 → k = .Exact → ¬ Terminating q →
      run = .ok (.Err (numeric span op (toStr "INVALID_NUMBER")
        (toStr "the numeric operation has no valid decimal result")), slots)) ∧
    (RestatementView.value (stored b).1 ≠ 0 → (k = .Exact → Terminating q) →
      ((∃ d, BinaryArithmetic.divisionKernel k a b = .ok (.Ok d)) → BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
      ∃ r, Quotient k q r ∧
        (fitsQuotient k q r →
          ∃ d, BinaryArithmetic.divisionKernel k a b = .ok (.Ok d) ∧
            (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
              Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d) run
                (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) r))) ∧
        (¬ fitsQuotient k q r → run = .ok (.Err (overflow span op), slots)))

theorem division : Checks.division := by
  intro text division search storage slots f s op a b span reads scale args
  have kinds : KindValid (mode f s) := by cases f <;> first | exact scale | trivial
  have domain : feelite.Feelite.DivisionSpec.InDomain (mode f s) := by cases f <;> exact kinds
  obtain ⟨result, run, overflowed, checked⟩ :=
    feelite.Feelite.DivisionProof.checked_all division (stored a).1 (stored b).1 (mode f s) domain
  have left := BoundaryFinalStatementTypes.operand_of_search search a
    (fun wide => reads.resolve_right (fun narrow => wide narrow.1))
  have right := BoundaryFinalStatementTypes.operand_of_search search b
    (fun wide => reads.resolve_right (fun narrow => wide narrow.2))
  have computed : BinaryArithmetic.divisionKernel (mode f s) a b = .ok result := by
    unfold BinaryArithmetic.divisionKernel
    rw [left, right]
    exact run
  have called := dispatch slots f s op (some a) (some b) span
  unfold arguments at args
  simp only [inject, args, Std.bind_ok] at called
  dsimp only
  rw [called, unfolded, bind_division computed]
  let q := BoundarySpec.value (stored a) / BoundarySpec.value (stored b)
  have sourceA : feelite.Feelite.DivisionSpec.exactValue (stored a).1 =
      RestatementView.value (stored a).1 :=
    (BoundaryDivisionProof.value_eq _).trans (BoundaryFinalStatementTypes.storage_value_eq _).symm
  have sourceB : feelite.Feelite.DivisionSpec.exactValue (stored b).1 =
      RestatementView.value (stored b).1 :=
    (BoundaryDivisionProof.value_eq _).trans (BoundaryFinalStatementTypes.storage_value_eq _).symm
  change feelite.Feelite.DivisionProof.outsideRoundingRange (mode f s)
    (feelite.Feelite.DivisionSpec.exactValue (stored a).1 /
      feelite.Feelite.DivisionSpec.exactValue (stored b).1) → _ at overflowed
  rw [sourceA, sourceB] at overflowed
  rw [sourceA, sourceB] at checked
  have errorOverflow : wrap (failedWithSlots slots (feelite.eval.numeric.range_overflow span op)) =
      .ok (.Err (overflow span op), slots) := by simp [range_error text, failedWithSlots, wrap]
  by_cases outside : feelite.Feelite.DivisionProof.outsideRoundingRange (mode f s)
      (RestatementView.value (stored a).1 / RestatementView.value (stored b).1)
  · have err : result = .Err .Unrepresentable := by
      have observed := overflowed outside
      cases result with
      | Ok _ => cases observed
      | Err e => cases observed; rfl
    rw [err]
    refine ⟨?_, ?_, ?_⟩
    · intro zero
      rw [zero, div_zero] at outside
      exact (feelite.Feelite.DivisionProof.within_zero _ outside).elim
    · intro _ exactMode _
      rw [exactMode] at outside
      exact outside.elim
    · intro _ finite _
      obtain ⟨r, required⟩ := DivisionPrecision.quotient_exists _ _ finite
      exact ⟨r, required, fun fit => (((scale_iff required).mp fit).2 outside).elim,
        fun _ => errorOverflow⟩
  have allowed := checked outside
  cases result with
  | Ok d =>
    obtain ⟨nz, finite, required⟩ := allowed
    rw [sourceB] at nz
    unfold feelite.Feelite.DivisionSpec.HasRequiredValue at required
    rw [sourceA, sourceB] at required
    rw [sourceA, sourceB] at finite
    refine ⟨fun zero => (nz zero).elim, ?_, ?_⟩
    · intro _ exactMode infinite
      rw [exactMode] at finite
      exact (infinite ((BoundaryDivisionProof.terminating_iff _).1 finite)).elim
    · intro _ finite' option
      obtain ⟨r, quotient⟩ := DivisionPrecision.quotient_exists _ _ finite'
      have fields : feelite.Feelite.DivisionSpec.toFixed d = toFixed d := by cases d <;> rfl
      rw [fields, BoundaryDivisionProof.value_eq] at required
      have value : PublicClassificationSpec.valueOf (toFixed d) = r :=
        required.trans ((BoundaryDivisionProof.quotient_iff _ _ _).1 quotient).2.symm
      have fit : DecimalStorage.Fits 76 (RestatementView.value (toFixed d)) ↔
          fitsQuotient (mode f s)
            (RestatementView.value (stored a).1 / RestatementView.value (stored b).1) r := by
        rw [scale_iff quotient, BoundaryFinalStatementTypes.storage_value_eq, value]
        exact ⟨fun h => ⟨h, outside⟩, And.left⟩
      have okOrElse : NumberStorageSpec.StoreExactPremises := option ⟨d, computed⟩
      refine ⟨r, quotient, ?_, ?_⟩
      · intro within
        refine ⟨d, computed, fun valid content => ?_⟩
        rw [← value]
        exact ScalarPair.publish okOrElse storage slots span op d (fit.mpr within) valid content
      · intro beyond
        have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
            (DecimalStorage.Fits 76 (RestatementView.value (toFixed d))) :=
          ⟨storage.classification.contracts, fun _ => storage.exponent trivial, storage.branch, storage.fromResidual⟩
        have rejected := (BoundaryCommon.store_exact okOrElse slots span op d library).2
          (fun fit' => beyond (fit.mp fit'))
        change wrap (feelite.eval.numeric.store_exact slots span op d) = _
        rw [rejected]
        exact errorOverflow
  | Err error =>
    cases error with
    | ZeroDivisor =>
      have zero : RestatementView.value (stored b).1 = 0 := by
        change feelite.Feelite.DivisionSpec.exactValue (stored b).1 = 0 at allowed
        rwa [sourceB] at allowed
      refine ⟨fun _ => ?_, fun nz => (nz zero).elim, fun nz => (nz zero).elim⟩
      simp only [feelite.eval.builtin_scalar.zero_divisor, ScalarPair.issue text,
        failedWithSlots, wrap, Std.bind_ok, Std.uncurry_apply_pair]
    | NonTerminating =>
      obtain ⟨nz, infinite⟩ := allowed
      rw [sourceB] at nz
      rw [sourceA, sourceB] at infinite
      refine ⟨fun zero => (nz zero).elim, fun _ _ _ => ?_, fun _ finite _ => ?_⟩
      · simp only [feelite.eval.builtin_scalar.INVALID_DECIMAL_MESSAGE, ScalarPair.issue text,
          failedWithSlots, wrap, Std.bind_ok, Std.uncurry_apply_pair]
      · have exactMode : mode f s = .Exact := by cases f <;> first | rfl | exact infinite.elim
        rw [exactMode] at infinite
        exact ((BoundaryDivisionProof.terminating_iff _).not.mp infinite) (finite exactMode) |>.elim
    | Unrepresentable =>
      obtain ⟨nz, finite, unstorable⟩ := allowed
      rw [sourceB] at nz
      rw [sourceA, sourceB] at finite unstorable
      refine ⟨fun zero => (nz zero).elim, ?_, ?_⟩
      · intro _ exactMode infinite
        rw [exactMode] at finite
        exact (infinite ((BoundaryDivisionProof.terminating_iff _).1 finite)).elim
      · intro _ finite' _
        obtain ⟨r, required⟩ := DivisionPrecision.quotient_exists _ _ finite'
        refine ⟨r, required, ?_, fun _ => errorOverflow⟩
        intro fit
        have same := ((BoundaryDivisionProof.quotient_iff _ _ _).1 required).2
        exact (unstorable ((BoundaryDivisionProof.storable_iff _).2
          (same ▸ DecimalStorage.capacity fit.1))).elim

def Checks.divisionFromWords : Prop :=
  Text → BoundaryDigits.DivisionPremises → BoundaryFinalStatementTypes.OperandSearch →
    PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
    ∀ (slots : feelite.number.WideSlots) (f : Function) (s : DecimalScale) (op : Str) (a b : Number)
      (span : Span),
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    s.val ≤ 38 → arguments span op (pair (.Number a) (.Number b)) = .ok (.Ok ()) →
    let k := mode f s
    let q := RestatementView.value (stored a).1 / RestatementView.value (stored b).1
    let run := evaluate slots s (builtin f) op (pair (.Number a) (.Number b)) span
    (RestatementView.value (stored b).1 = 0 → run = .ok (.Err (numeric span op (toStr "DIVISION_BY_ZERO")
      (toStr "a zero divisor has no quotient")), slots)) ∧
    (RestatementView.value (stored b).1 ≠ 0 → k = .Exact → ¬ Terminating q →
      run = .ok (.Err (numeric span op (toStr "INVALID_NUMBER")
        (toStr "the numeric operation has no valid decimal result")), slots)) ∧
    (RestatementView.value (stored b).1 ≠ 0 → (k = .Exact → Terminating q) →
      ((∃ d, BinaryArithmetic.divisionKernel k a b = .ok (.Ok d)) → BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
      ∃ r, Quotient k q r ∧
        (fitsQuotient k q r →
          ∃ d, BinaryArithmetic.divisionKernel k a b = .ok (.Ok d) ∧
            (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
              Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d) run
                (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) r))) ∧
        (¬ fitsQuotient k q r → run = .ok (.Err (overflow span op), slots)))

theorem divisionFromWords : Checks.divisionFromWords := by
  intro text kernel search storage
  let digits := storage.classification
  exact division text (kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth)
    search storage

end ScalarDivision
end
end Feelite

#print axioms Feelite.ScalarDivision.rejected
#print axioms Feelite.ScalarDivision.dispatch
#print axioms Feelite.ScalarDivision.null_argument
#print axioms Feelite.ScalarDivision.division
#print axioms Feelite.ScalarDivision.divisionFromWords
