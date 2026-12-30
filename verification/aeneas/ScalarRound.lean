import ScalarDivision
import DecimalQuantize
import Batteries.Tactic.OpenPrivate
import BoundaryScaleProof

namespace Feelite

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec BoundaryCallerPremises
open feelite.number (WideSlots)
open RestatementView (IsNarrow WideReads stored SelectsNarrow toFixed ValidSlots StoreValue Run)
open private required required_rounds kernel_rounds stored_round rejected_round from DecimalQuantize
open OperandCall.value (Value)
open feelite.feelite_decnum (DecimalScale)
open OutcomeCall.«syntax».names (ScalarBuiltin)
open ScalarExtract.eval.builtin_scalar (evaluate operation)
open ScalarExtract.eval.numeric (integer_argument)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments NumericArity)
open OperatorOperands (inject wrap wrap_ok)
open PowerDiagnostics (Text numeric overflow range_error)
open feelite.eval.builtin_scalar (issue quantize_target round)

noncomputable section

namespace ScalarArguments

def single (v : Value) : Slice Value :=
  Slice.from [v] (by simp; scalar_tac)

theorem size (v : Value) : (single v).len = 1#usize := rfl

theorem first (v : Value) : (single v).index_usize 0#usize = .ok v := rfl

end ScalarArguments

namespace ScalarRound

open ScalarDivision (pair)
open ScalarArguments (single)

def builtin : RoundingMode → ScalarBuiltin
  | .HalfEven => .Decimal
  | .HalfUp => .RoundHalfUp
  | .HalfDown => .RoundHalfDown
  | .AwayFromZero => .RoundUp
  | .TowardZero => .RoundDown
  | .Floor => .Floor
  | .Ceil => .Ceiling

def arity : RoundingMode → NumericArity
  | .HalfEven => .Two
  | _ => .OneOrTwo

private theorem selected (m : RoundingMode) :
    operation (builtin m) = .ok (.Round m) := by cases m <;> rfl

private theorem withArity (m : RoundingMode)
    {p : Result (ScalarExtract.eval.builtin_scalar.ScalarOperation × NumericArity)}
    {k : ScalarExtract.eval.builtin_scalar.ScalarOperation × NumericArity → SlotOutcome Value}
    {r : SlotOutcome Value} (run : p = .ok (.Round m, arity m))
    (next : k (.Round m, arity m) = r) : Std.bind p k = r := by
  rw [run, Std.bind_ok, next]

def Checks.rejected : Prop :=
  ∀ (slots : WideSlots) (m : RoundingMode) (s : DecimalScale) (op : Str) (xs : Slice Value) (span : Span)
      (failure : Failure),
    check_numeric_arguments span op (arity m) xs = .ok (.Err failure) →
    evaluate slots s (builtin m) op xs span = .ok (.Err failure, slots)

theorem rejected : Checks.rejected := by
  intro slots m s op xs span failure h
  simp only [evaluate, selected, Std.bind_ok]
  apply withArity m
  · cases m <;> simp only [Std.bind_ok, arity]
  simp only [Std.uncurry_apply_pair, h, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

def inputs (x : Option Number) : Option (Option Number) → Slice Value
  | none => single (inject x)
  | some y => pair (inject x) (inject y)

def readScale (span : Span) (op : Str) : Option (Option Number) → Result (Outcome (Option I64))
  | none => .ok (.Ok none)
  | some y => integer_argument span op (inject y)

def applyRound (slots : WideSlots) (m : RoundingMode) (span : Span) (op : Str) (a : Number) (explicit : Bool)
    (scale : Option I64) : SlotOutcome Value := do
  let t ← quantize_target span op explicit scale
  match t with
  | .Err failure => .ok (.Err failure, slots)
  | .Ok target => wrap (round slots span op m a target)

def Checks.dispatch : Prop :=
  ∀ (slots : WideSlots) (m : RoundingMode) (s : DecimalScale) (op : Str) (x : Option Number)
      (y : Option (Option Number)) (span : Span),
    let xs := inputs x y
    evaluate slots s (builtin m) op xs span = (do
      let checked ← check_numeric_arguments span op (arity m) xs
      match checked with
      | .Err failure => .ok (.Err failure, slots)
      | .Ok _ =>
        let projected ← readScale span op y
        match projected with
        | .Err failure => .ok (.Err failure, slots)
        | .Ok scale =>
          match x, y with
          | some a, none => applyRound slots m span op a false scale
          | some a, some (some _) => applyRound slots m span op a true scale
          | _, _ => failedWithSlots slots (issue span op (toStr "INVALID_ARGUMENT")
              (toStr "this numeric argument does not accept null")))

theorem dispatch : Checks.dispatch := by
  intro slots m s op x y span
  dsimp only
  simp only [evaluate, selected, Std.bind_ok]
  apply withArity m
  · cases m <;> simp only [Std.bind_ok, arity]
  simp only [Std.uncurry_apply_pair]
  congr 1
  funext checked
  cases checked with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]
  | Ok accepted =>
    cases y
    case' some y => cases y
    all_goals
      cases x <;>
        simp only [inputs, readScale, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, inject,
          ScalarArguments.size, ScalarArguments.first, ScalarPair.size, ScalarPair.left,
          ScalarPair.right, show 2#usize ≠ 1#usize by decide, show 1#usize ≠ 2#usize by decide,
          ↓reduceIte, applyRound] <;> try rfl
    all_goals
      congr 1
      funext projected
      cases projected <;>
        simp only [Std.bind_ok, ScalarPair.mapped, wrap,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
    all_goals try rfl
    all_goals
      congr 1
      funext target
      cases target <;> try simp only [Std.bind_ok]
    all_goals
      congr 1
      funext raw
      obtain ⟨out, next⟩ := raw
      cases out <;> simp only [Std.bind_ok, Std.uncurry_apply_pair]
    all_goals
      funext next
      simp only [Std.bind_ok]

def Checks.refused : Prop :=
  ∀ (slots : WideSlots) (m : RoundingMode) (s : DecimalScale) (op : Str) (a b : Number) (span : Span) (failure : Failure),
    let xs := inputs (some a) (some (some b))
    check_numeric_arguments span op (arity m) xs = .ok (.Ok ()) →
    integer_argument span op (.Number b) = .ok (.Err failure) →
    evaluate slots s (builtin m) op xs span = .ok (.Err failure, slots)

theorem refused : Checks.refused := by
  intro slots m s op a b span failure xs checked read
  rw [dispatch slots m s op (some a) (some (some b)) span, checked, Std.bind_ok]
  simp only [readScale, inject, read, Std.bind_ok]

def Checks.null_argument : Prop :=
  Text → ∀ (slots : WideSlots) (m : RoundingMode) (s : DecimalScale) (op : Str) (x : Option Number)
      (y : Option (Option Number)) (span : Span),
    check_numeric_arguments span op (arity m) (inputs x y) = .ok (.Ok ()) →
    x = none ∨ y = some none →
    evaluate slots s (builtin m) op (inputs x y) span = (do
      let projected ← readScale span op y
      match projected with
      | .Err failure => .ok (.Err failure, slots)
      | .Ok _ => .ok (.Err (numeric span op (toStr "INVALID_ARGUMENT")
          (toStr "this numeric argument does not accept null")), slots))

theorem null_argument : Checks.null_argument := by
  intro text slots m s op x y span h absent
  rw [dispatch slots m s op x y span, h, Std.bind_ok]
  rcases absent with rfl | rfl
  · simp only [failedWithSlots, ScalarPair.issue text, Std.bind_ok]
  · cases x <;> simp only [failedWithSlots, ScalarPair.issue text, Std.bind_ok]

def target (explicit : Bool) (scale : Option I64) (e : ℤ) : Prop :=
  if explicit then ∃ k : I64, scale = some k ∧ -6111 ≤ k.val ∧ k.val ≤ 6176 ∧ e = -k.val
  else e = 0

private theorem exponent (lib : ScaleContracts) (span : Span) (op : Str)
    (explicit : Bool) (scale : Option I64) (e : ℤ) (ok : target explicit scale e) :
    ∃ t : I64, quantize_target span op explicit scale = .ok (.Ok t) ∧ t.val = e ∧
      -6176 ≤ t.val ∧ t.val ≤ 6111 := by
  have h := BoundaryScaleProof.holds lib span op explicit scale
  cases explicit
  · have eq : e = 0 := ok
    subst e
    exact ⟨0#i64, h.1 rfl, rfl, by decide, by decide⟩
  · simp only [target, ite_true] at ok
    obtain ⟨k, found, lo, hi, rfl⟩ := ok
    obtain ⟨t, call, eq⟩ := h.2.1 rfl k found lo hi
    exact ⟨t, call, eq, by omega, by omega⟩

def scaleError (span : Span) (op : Str) : Failure :=
  numeric span op (toStr "INVALID_ARGUMENT") (toStr "scale must be between -6111 and 6176")

noncomputable def roundKernel (m : RoundingMode) (a : Number) (target : I64) := do
  let input ← feelite.number.Number.exact_operand_ref a
  feelite.feelite_decnum.quantize.quantize_fixed input target m

def Rounded (slots : feelite.number.WideSlots) (m : RoundingMode) (span : Span)
    (op : Str) (a : Number) (explicit : Bool) (scale : Option I64) (run : SlotOutcome Value) : Prop :=
  (∀ e, target explicit scale e →
    (IsNarrow a ∨ WideReads) →
    ∃ k : I64, k.val = e ∧ quantize_target span op explicit scale = .ok (.Ok k) ∧
      ∃ d q, roundKernel m a k = .ok d ∧
        RoundsTo m ((10 : ℚ) ^ e) (RestatementView.value (stored a).1) q ∧
        (OkOrElsePremise @feelite.core.option.Option.ok_or_else →
        (DecimalStorage.Fits 76 q →
          (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
            Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d) run
              (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) q))) ∧
        (¬ DecimalStorage.Fits 76 q → run = .ok (.Err (overflow span op), slots)))) ∧
  ((¬ ∃ e, target explicit scale e) → run = .ok (.Err (scaleError span op), slots))

def Checks.rounded : Prop :=
  Text → ScaleContracts → feelite.Feelite.DecimalQuantizationPremises.Contracts →
    PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → ∀ (slots : feelite.number.WideSlots) (m : RoundingMode)
      (s : DecimalScale) (op : Str) (a : Number) (b : Option Number) (span : Span) (scale : Option I64),
    let xs := inputs (some a) (b.map some)
    check_numeric_arguments span op (arity m) xs = .ok (.Ok ()) →
    readScale span op (b.map some) = .ok (.Ok scale) →
    Rounded slots m span op a b.isSome scale (evaluate slots s (builtin m) op xs span)

theorem rounded : Checks.rounded := by
  intro text lib quantize storage slots m s op a b span scale xs h read
  have call : evaluate slots s (builtin m) op xs span =
      applyRound slots m span op a b.isSome scale := by
    have eq := dispatch slots m s op (some a) (b.map some) span
    change check_numeric_arguments span op (arity m) (inputs (some a) (b.map some)) = _ at h
    dsimp only at eq
    rw [eq, h, Std.bind_ok, read, Std.bind_ok]
    cases b <;> rfl
  rw [call]
  constructor
  · intro e ok reads
    obtain ⟨k, selected, eq, _, _⟩ := exponent lib span op b.isSome scale e ok
    have rounded := required_rounds a k m
    obtain ⟨d, kernel, value, same⟩ := kernel_rounds quantize slots span op m a k reads
    refine ⟨k, eq, selected, d, required a k m, kernel, ?_, ?_⟩
    · rw [BoundaryFinalStatementTypes.storage_value_eq]
      exact eq ▸ rounded
    · intro option
      have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
        DecimalClassificationProved.storageContracts storage
      constructor
      · intro fit valid content
        have checked := stored_round option contracts slots span op m a k d kernel same
          (value.symm ▸ fit) valid (fun other run => by
            have equal := Result.ok_injective (kernel.symm.trans run)
            subst other
            exact content)
        rw [value] at checked
        rw [applyRound, selected, Std.bind_ok]
        have raw : Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d)
            (round slots span op m a k)
            (fun (out, next) => ∃ n, out = .Ok n ∧ ValidSlots next ∧ Holds (stored n) (required a k m)) := by
          refine ⟨?_, ?_⟩
          · rintro ⟨out, next⟩ returned
            obtain ⟨n, eq, holds, validNext⟩ := checked.1 (out, next) returned
            exact ⟨n, eq, validNext, holds⟩
          · intro returns
            apply checked.2
            intro other run
            have equal := Result.ok_injective (kernel.symm.trans run)
            subst other
            exact returns.elim Or.inl id
        have lifted := ScalarPair.wrap_run
          (observe := fun n next => ValidSlots next ∧ Holds (stored n) (required a k m)) raw
        refine ⟨?_, lifted.2⟩
        rintro ⟨out, next⟩ returned
        obtain ⟨n, eq, validNext, holds⟩ := lifted.1 (out, next) returned
        exact ⟨validNext, n, eq, holds⟩
      · intro outside
        have reject : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False :=
          ⟨contracts.classification, False.elim, contracts.branch, contracts.fromResidual⟩
        rw [applyRound, selected, Std.bind_ok]
        change wrap (round slots span op m a k) = _
        rw [rejected_round option reject slots span op m a k d same (value.symm ▸ outside)]
        simp only [range_error text, failed, pure_tc_eq, Std.bind_ok, wrap]
        rfl
  · intro no
    have present : b.isSome = true := by
      cases b
      · exact absurd ⟨0, rfl⟩ no
      · rfl
    rw [present] at no ⊢
    have invalid : ∀ k, scale = some k → k.val < -6111 ∨ 6176 < k.val := by
      intro k found
      by_contra! inRange
      exact no ⟨-k.val, by
        simp only [target, ite_true]
        exact ⟨k, found, inRange.1, inRange.2, rfl⟩⟩
    simp only [applyRound, BoundaryScaleProof.rejected lib span op scale invalid,
      ScalarPair.issue text, failed, Std.bind_ok, scaleError]

def Checks.roundedFromWords : Prop :=
  Text → ScaleContracts → BoundaryDigits.RoundingPremises →
    PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
    ∀ (slots : WideSlots) (m : RoundingMode) (s : DecimalScale) (op : Str)
      (a : Number) (b : Option Number) (span : Span) (scale : Option I64),
    let xs := inputs (some a) (b.map some)
    check_numeric_arguments span op (arity m) xs = .ok (.Ok ()) →
    readScale span op (b.map some) = .ok (.Ok scale) →
    Rounded slots m span op a b.isSome scale (evaluate slots s (builtin m) op xs span)

theorem roundedFromWords : Checks.roundedFromWords :=
  fun text lib kernel storage =>
    rounded text lib (kernel.contracts storage.classification) storage

end ScalarRound
end
end Feelite

#print axioms Feelite.ScalarRound.rejected
#print axioms Feelite.ScalarRound.dispatch
#print axioms Feelite.ScalarRound.null_argument
#print axioms Feelite.ScalarRound.refused
#print axioms Feelite.ScalarRound.rounded
#print axioms Feelite.ScalarRound.roundedFromWords
