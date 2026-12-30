import ScalarCallBindings
import ScalarRound
import IntegerProjection
import RestatementView

namespace Feelite.RoundInput

open Aeneas Aeneas.Std
open BoundarySpec
open RestatementView (stored IsNarrow WideReads)
open OperandCall.value (Value)
open PowerDiagnostics (Text numeric)
open ScalarRound (arity builtin readScale)
open StackExtract.eval.numeric (integer_argument)
open feelite.feelite_decnum (DecimalScale)
open ScalarExtract.eval.builtin_scalar (evaluate)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments)
open OutcomeCall.«syntax».names (ScalarBuiltin)
open ScalarFrames (Positional)
open StackExtract.eval.builtin_binding (IntegerSlots)
open private make from PowerDiagnostics

noncomputable section

def amount : Option Number → ℚ
  | none => 0
  | some b => RestatementView.value (stored b).1

def Integer (q : ℚ) : Prop := ∃ k : ℤ, q = k

def Position (q : ℚ) (e : ℤ) : Prop :=
  q = ((-e : ℤ) : ℚ) ∧ -6176 ≤ e ∧ e ≤ 6111

def diagnostic (span : Span) (op : Str) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "SUBSET_UNSUPPORTED"), op,
    toStr "this subset does not convert fractional arguments to integers", none, toStr ""⟩

def Projected (span : Span) (op : Str) (b : Option Number) : Outcome (Option I64) → Prop
  | .Err err => ¬ Integer (amount b) ∧ err = .SubsetStop (diagnostic span op)
  | .Ok scale => Integer (amount b) ∧ ∀ e, ScalarRound.target b.isSome scale e ↔ Position (amount b) e

private theorem fits (s : I64) (e : ℤ) :
    ScalarRound.target true (some s) e ↔ Position s.val e := by
  simp only [ScalarRound.target, ite_true, Option.some.injEq, Position, Int.cast_inj]
  constructor
  · rintro ⟨k, rfl, lo, hi, rfl⟩
    omega
  · rintro ⟨eq, lo, hi⟩
    exact ⟨s, rfl, by omega, by omega, by omega⟩

def Argument (span : Span) (op : Str) : Value → Outcome (Option I64) → Prop
  | .Number n, .Ok (some i) => RestatementView.value (RestatementView.stored n).1 = i.val
  | .Number n, .Ok none => (RestatementView.value (RestatementView.stored n).1).den = 1 ∧ ¬ IntegerProjection.Within (RestatementView.value (RestatementView.stored n).1).num
  | .Number n, .Err err => (RestatementView.value (RestatementView.stored n).1).den ≠ 1 ∧ err = .SubsetStop (diagnostic span op)
  | _, r => r = .Ok none

def argumentResult : Prop :=
  ∀ (span : Span) (op : Str) (v : Value),
    (RestatementView.WideReads ∨ ∀ n, v = .Number n → RestatementView.IsNarrow n) →
    ∃ r, integer_argument span op v = .ok r ∧ Argument span op v r

def Checks.argument : Prop := Text → feelite.Feelite.IntegerProjectionPremises.Contracts → argumentResult

theorem argument : Checks.argument := by
  intro text integers span op v reads
  cases v <;> try exact ⟨.Ok none, rfl, rfl⟩
  case Number n =>
    have read := BoundaryFinalStatementTypes.operand_of_search integers.rPositionHolds n
      (fun wide => reads.resolve_right (fun narrow => wide (narrow n rfl)))
    obtain ⟨result, run, correct⟩ := IntegerProjection.project integers n
    change Std.bind (RestatementView.operand (stored n).1)
      feelite.feelite_decnum.fixed_index.fixed_i64 = .ok result at run
    simp only [integer_argument, read, ← Std.bind_assoc, run, Std.bind_ok]
    cases result with
    | Integer i => exact ⟨.Ok (some i), rfl, correct⟩
    | Range => exact ⟨.Ok none, rfl, correct⟩
    | Fractional =>
      refine ⟨.Err (.SubsetStop (diagnostic span op)), ?_, correct, rfl⟩
      simp only [make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
        text.2.1, diagnostic]


private theorem outside (q : ℚ) (bad : ¬ IntegerProjection.Within q.num) (e : ℤ) :
    ScalarRound.target true none e ↔ Position q e := by
  constructor
  · simp [ScalarRound.target]
  · rintro ⟨rfl, low, high⟩
    rw [Rat.num_intCast] at bad
    unfold IntegerProjection.Within at bad
    omega

theorem checked (text : Text) (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (span : Span) (op : Str) (b : Number) (reads : IsNarrow b ∨ WideReads) :
    ∃ result, integer_argument span op (.Number b) = .ok result ∧ Projected span op (some b) result := by
  obtain ⟨result, run, valid⟩ := argument text integers span op (.Number b)
    (reads.elim (fun narrow => Or.inr (fun _ eq => by cases eq; exact narrow)) Or.inl)
  refine ⟨_, run, ?_⟩
  cases result with
  | Ok s =>
    cases s with
    | some i =>
      have eq : amount (some b) = i.val := valid
      refine ⟨⟨i.val, eq⟩, ?_⟩
      rw [eq]
      exact fits i
    | none =>
      refine ⟨⟨(RestatementView.value (stored b).1).num, ((Rat.den_eq_one_iff _).mp valid.1).symm⟩, outside _ valid.2⟩
  | Err err =>
    refine ⟨?_, valid.2⟩
    rintro ⟨i, h⟩
    apply valid.1
    change RestatementView.value (stored b).1 = _ at h
    rw [h, Rat.den_intCast]

def slots : Outcome IntegerSlots := .Ok ⟨none, none⟩

theorem bindPair (pos : Positional) (span : Span) (op : Str) (m : RoundingMode) (x y : Value) :
    IntegerSlots.bind span (.Scalar (builtin m)) op (ScalarDivision.pair x y) = .ok slots :=
  ScalarFrames.slots pos span (builtin m) op (ScalarDivision.pair x y)

theorem bindSingle (pos : Positional) (span : Span) (op : Str) (f : ScalarBuiltin) (x : Value) :
    IntegerSlots.bind span (.Scalar f) op (ScalarArguments.single x) = .ok slots :=
  ScalarFrames.slots pos span f op (ScalarArguments.single x)

def inputs (x : Value) : Option Number → Slice Value
  | none => ScalarArguments.single x
  | some b => ScalarDivision.pair x (.Number b)

theorem project (text : Text) (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (span : Span) (op : Str) (b : Option Number) (reads : ∀ n, b = some n → IsNarrow n ∨ WideReads) :
    ∃ result, Projected span op b result ∧ readScale span op (b.map some) = .ok result := by
  cases b with
  | none =>
    refine ⟨.Ok none, ⟨⟨0, by simp [amount]⟩, ?_⟩, rfl⟩
    intro e
    simp [amount, ScalarRound.target, Position]
    omega
  | some b =>
    obtain ⟨result, read, bound⟩ := checked text integers span op b (reads b rfl)
    exact ⟨result, bound, read⟩

def Checks.argumentFromWords : Prop := Text → IntegerBoundary.Calls → argumentResult

theorem argumentFromWords : Checks.argumentFromWords :=
  fun text c => argument text (IntegerBoundary.contracts c)

def Checks.null_argument : Prop :=
  Text → ∀ (slots : feelite.number.WideSlots) (m : RoundingMode) (s : DecimalScale) (op : Str) (x : Option Number)
      (y : Option (Option Number)) (span : Span),
    check_numeric_arguments span op (arity m) (ScalarRound.inputs x y) = .ok (.Ok ()) →
    x = none ∨ y = some none →
    let failure := numeric span op (toStr "INVALID_ARGUMENT")
      (toStr "this numeric argument does not accept null")
    evaluate slots s (builtin m) op (ScalarRound.inputs x y) span =
      match y with
      | some (some b) => do
        let projected ← integer_argument span op (.Number b)
        match projected with
        | .Err err => .ok (.Err err, slots)
        | .Ok _ => .ok (.Err failure, slots)
      | _ => .ok (.Err failure, slots)

theorem null_argument : Checks.null_argument := by
  intro text slots m s op x y span h absent
  have call := ScalarRound.null_argument text slots m s op x y span h absent
  cases y with
  | none => simpa only [readScale, Std.bind_ok] using call
  | some y =>
    cases y with
    | none =>
      have read : readScale span op (some none) = .ok (.Ok none) := rfl
      simpa only [read, Std.bind_ok] using call
    | some b => exact call

end
end Feelite.RoundInput

#print axioms Feelite.IntegerProjection.project
#print axioms Feelite.IntegerProjection.projectFromWords
#print axioms Feelite.RoundInput.argument
#print axioms Feelite.RoundInput.argumentFromWords
#print axioms Feelite.RoundInput.null_argument
