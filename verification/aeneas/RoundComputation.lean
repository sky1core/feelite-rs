import RoundInput
import ScalarCallBindings
import NumericBinding
import RestatementView

namespace Feelite.ProgramRound

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open BoundaryCallerPremises (ScaleContracts)
open PowerDiagnostics (Text overflow)
open ScalarFrames (Positional)
open feelite.number (WideSlots)
open RestatementView (stored IsNarrow WideReads StoreValue StoreReturns SelectsNarrow ValidSlots)
open ScalarExtract.eval.builtin_scalar (evaluate)
open OutcomeCall.«syntax».names (ScalarBuiltin)
open StackExtract.eval.builtin_binding (IntegerSlots)
open ScalarRound (arity builtin scaleError)
open RoundInput (Integer Position amount diagnostic)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments)
open OperandCall.value (Value)
open feelite.feelite_decnum (DecimalScale)

noncomputable section

structure Arithmetic : Prop where
  text : Text
  binding : NumericBinding.Library
  integers : feelite.Feelite.IntegerProjectionPremises.Contracts
  scale : ScaleContracts
  quantize : feelite.Feelite.DecimalQuantizationPremises.Contracts
  padding : NumberPadding.Contracts
  digits : DecimalClassificationProved.Calls

structure Calls : Prop where
  text : Text
  binding : NumericBinding.Library
  integers : IntegerBoundary.Calls
  scale : ScaleContracts
  kernel : BoundaryDigits.RoundingPremises
  distance : ∀ e, ∃ gap, feelite.core.num.I64.abs_diff core.num.I64.MAX e = .ok gap ∧
    gap.val = (core.num.I64.MAX.val - e.val).natAbs
  digits : DecimalClassificationProved.Calls

theorem Calls.arithmetic (c : Calls) : Arithmetic :=
  ⟨c.text, c.binding, IntegerBoundary.contracts c.integers, c.scale, c.kernel.contracts c.digits,
    BoundaryDigits.RoundingPremises.padding c.distance c.digits, c.digits⟩

def PreparedUnchanged (slots : WideSlots) (s : DecimalScale) (span : Span) (fn : ScalarBuiltin)
    (op : Str) (xs : Slice Value) (reply : Outcome Value) : Prop :=
  ∃ projection, IntegerSlots.bind span (.Scalar fn) op xs = .ok projection ∧
    match projection with
    | .Err failure => reply = .Err failure
    | .Ok _ => evaluate slots s fn op xs span = .ok (reply, slots)

def PreparedAt (slots : WideSlots) (s : DecimalScale) (span : Span) (fn : ScalarBuiltin)
    (op : Str) (xs : Slice Value) (reply : Outcome Value) : Prop :=
  ScalarFrames.Prepared slots s span fn op xs reply

def Arity (m : RoundingMode) (explicit : Bool) : Prop :=
  m = .HalfEven → explicit = true

theorem admitted (lib : NumericBinding.Library) (span : Span) (op : Str)
    (m : RoundingMode) (x : Option Number) (y : Option (Option Number))
    (valid : Arity m y.isSome) :
    check_numeric_arguments span op (arity m) (ScalarRound.inputs x y) = .ok (.Ok ()) := by
  by_cases h : m = .HalfEven
  · subst m
    cases y with
    | none => exact False.elim (by have := valid rfl; cases this)
    | some b => exact NumericBinding.pair lib span op x b
  · rw [show arity m = .OneOrTwo by cases m <;> first | rfl | contradiction]
    cases y with
    | none => exact NumericBinding.flexible lib span op x none
    | some b => exact NumericBinding.flexible lib span op x (some b)

def Fractional : Option (Option Number) → Prop
  | some (some b) => ¬ Integer (RestatementView.value (stored b).1)
  | _ => False

def Nulls : Prop :=
  ∀ (slots : WideSlots) (span : Span) (op : Str) (m : RoundingMode) (s : DecimalScale)
    (x : Option Number) (y : Option (Option Number)),
    Arity m y.isSome → (x = none ∨ y = some none) →
    (∀ b, y = some (some b) → IsNarrow b ∨ WideReads) →
    let run := PreparedUnchanged slots s span (builtin m) op (ScalarRound.inputs x y)
    (Fractional y → run (.Err (.SubsetStop (diagnostic span op)))) ∧
    (¬ Fractional y → run (.Err (PowerDiagnostics.numeric span op (toStr "INVALID_ARGUMENT")
      (toStr "this numeric argument does not accept null"))))

def Checks.nulls : Prop := Text → NumericBinding.Library → feelite.Feelite.IntegerProjectionPremises.Contracts → Positional → Nulls

theorem nulls : Checks.nulls := by
  intro text binding integers pos slots span op m s x y valid absent reads
  have rejected := RoundInput.null_argument text slots m s op x y span
    (admitted binding span op m x y valid) absent
  cases y with
  | none =>
    have bound := RoundInput.bindSingle pos span op (builtin m) (OperatorOperands.inject x)
    exact ⟨fun h => h.elim, fun _ => ⟨_, bound, rejected⟩⟩
  | some y =>
    have bound := RoundInput.bindPair pos span op m (OperatorOperands.inject x) (OperatorOperands.inject y)
    cases y with
    | none => exact ⟨fun h => h.elim, fun _ => ⟨_, bound, rejected⟩⟩
    | some b =>
      obtain ⟨result, read, projected⟩ := RoundInput.checked text integers span op b (reads b rfl)
      dsimp only at rejected
      rw [read, Std.bind_ok] at rejected
      cases result with
      | Err err =>
        obtain ⟨fraction, rfl⟩ := projected
        exact ⟨fun _ => ⟨_, bound, rejected⟩, fun h => (h fraction).elim⟩
      | Ok scale => exact ⟨fun h => (h projected.1).elim, fun _ => ⟨_, bound, rejected⟩⟩

def Checks.nullsFromWords : Prop := Text → NumericBinding.Library → IntegerBoundary.Calls → Positional → Nulls

theorem nullsFromWords : Checks.nullsFromWords :=
  fun text binding kernel => nulls text binding (IntegerBoundary.contracts kernel)

def ResultAt (m : RoundingMode) (a : Number) (b : Option Number)
    (fraction invalid overflow : Prop) (stored : ℚ → Prop) : Prop :=
  (¬ Integer (amount b) → fraction) ∧
  (Integer (amount b) → (¬ ∃ e, Position (amount b) e) → invalid) ∧
  ∀ e, Position (amount b) e →
    ∃ q, RoundsTo m ((10 : ℚ) ^ e) (value (RestatementView.stored a)) q ∧
      (Fits 76 q → stored q) ∧ (¬ Fits 76 q → overflow)

theorem ResultAt.map {m : RoundingMode} {a : Number} {b : Option Number}
    {f i o f' i' o' : Prop} {s s' : ℚ → Prop}
    (h : ResultAt m a b f i o s) (fraction : f → f') (invalid : i → i') (largeResult : o → o')
    (stored : ∀ q, s q → s' q) : ResultAt m a b f' i' o' s' := by
  refine ⟨fun x => fraction (h.1 x), fun x y => invalid (h.2.1 x y), ?_⟩
  intro e pos
  obtain ⟨q, rounded, fit, large⟩ := h.2.2 e pos
  exact ⟨q, rounded, fun x => stored q (fit x), fun x => largeResult (large x)⟩

def Calculated (m : RoundingMode) (a : Number) (b : Option Number)
    (span : Span) (op : Str) (run : Outcome Value → Prop) : Prop :=
  ResultAt m a b (run (.Err (.SubsetStop (diagnostic span op))))
    (run (.Err (scaleError span op))) (run (.Err (overflow span op)))
    (fun q => ∃ n, run (.Ok (.Number n)) ∧ Holds (stored n) q)

theorem calculate (lib : Arithmetic) (pos : Positional) (slots : WideSlots) (span : Span)
    (op : Str) (m : RoundingMode) (s : DecimalScale) (a : Number) (b : Option Number)
    (valid : Arity m b.isSome) (slotValid : ValidSlots slots) (reads : IsNarrow a ∨ WideReads)
    (scaleReads : ∀ n, b = some n → IsNarrow n ∨ WideReads)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : NumberStorageSpec.StoreExactPremises) (content : StoreValue) (returns : StoreReturns) :
    Calculated m a b span op
      (PreparedAt slots s span (builtin m) op (RoundInput.inputs (.Number a) b)) := by
  obtain ⟨result, projected, read⟩ := RoundInput.project lib.text lib.integers span op b scaleReads
  have bind : IntegerSlots.bind span (.Scalar (builtin m)) op
      (RoundInput.inputs (.Number a) b) = .ok RoundInput.slots := by
    cases b with
    | none => exact RoundInput.bindSingle pos span op (builtin m) (.Number a)
    | some b => exact RoundInput.bindPair pos span op m (.Number a) (.Number b)
  have pass := admitted lib.binding span op m (some a) (b.map some)
    (by cases b <;> exact valid)
  cases result with
  | Err err =>
    obtain ⟨fraction, rfl⟩ := projected
    have refused : evaluate slots s (builtin m) op
        (RoundInput.inputs (.Number a) b) span = .ok (.Err (.SubsetStop (diagnostic span op)), slots) := by
      cases b with
      | none => exact (fraction ⟨0, by simp [amount]⟩).elim
      | some b => exact ScalarRound.refused slots m s op a b span _ pass read
    refine ⟨fun _ => ⟨_, bind, slots, refused⟩, fun h => (fraction h).elim, ?_⟩
    intro e target
    exact (fraction ⟨-e, target.1⟩).elim
  | Ok scale =>
    obtain ⟨integer, target⟩ := projected
    have round := ScalarRound.rounded lib.text lib.scale lib.quantize storage
      slots m s op a b span scale pass read
    have same : ScalarRound.inputs (some a) (b.map some) = RoundInput.inputs (.Number a) b := by
      cases b <;> rfl
    rw [same] at round
    refine ⟨fun h => (h integer).elim, fun _ out =>
      ⟨_, bind, slots, round.2 (fun ⟨e, he⟩ => out ⟨e, (target e).mp he⟩)⟩, ?_⟩
    intro e legal
    obtain ⟨_, _, _, d, q, _, rounded, checked⟩ :=
      round.1 e ((target e).mpr legal) reads
    have ⟨fit, large⟩ := checked option
    rw [BoundaryFinalStatementTypes.storage_value_eq] at rounded
    refine ⟨q, rounded, ?_, fun h => ⟨_, bind, slots, large h⟩⟩
    intro h
    have result := fit h slotValid (fun _ => content)
    obtain ⟨⟨out, next⟩, run⟩ := result.2 (Or.inr (Or.inr
      (fun w _ => RestatementView.StoreReturnsAt.of_for ⟨returns.1 _, returns.2 _⟩)))
    obtain ⟨_, n, eq, held⟩ := result.1 (out, next) run
    rw [eq] at run
    exact ⟨n, ⟨_, bind, next, run⟩, held⟩

end
end Feelite.ProgramRound

#print axioms Feelite.ProgramRound.nulls
#print axioms Feelite.ProgramRound.nullsFromWords
