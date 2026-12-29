import RoundComputation
import ScalarSingle
import PublicClassificationPremises
import RestatementView
import NumericBinding
import RoundInput
import ScalarCallBindings

namespace Feelite.ProgramSingle

open Aeneas Aeneas.Std
open BoundarySpec
open OperandCall.value (Value)
open feelite.feelite_decnum (DecimalScale)
open ScalarSingle (builtin Parity fraction)
open ScalarArguments (single)
open ScalarFrames (Positional)
open PowerDiagnostics (Text numeric)
open StackExtract.eval (finish_negate)
open RestatementView
open feelite.number (WideSlots)
open ScalarSingle (SignStoreReturns SignStoreValue SignClassified)

open private make from PowerDiagnostics
open private negative_run from NumberConstructionProof

noncomputable section

def mismatch (span : Span) : Failure :=
  .SemanticStop ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), toStr "-",
    toStr "sign change requires numeric input", none, toStr ""⟩

def Negate : Prop :=
  ∀ (slots : WideSlots) (span : Span) (x : Value),
    let run := finish_negate slots span x
    match x with
    | .Null => run = .ok (.Ok .Null, slots)
    | .Number a =>
      (IsNarrow a ∨ WideReads) →
      let negative := !(stored a).1.negative
      let post := fun (out : Outcome Value) => ∃ b : Number,
        out = .Ok (.Number b) ∧
        RestatementView.value (stored b).1 = -RestatementView.value (stored a).1 ∧
        (SignClassified a → SignClassified b)
      ((IsNarrow a ∧ coefficientValue (stored a).1 = 0) →
        ∃ out, run = .ok (out, slots) ∧ post out) ∧
      (ValidSlots slots → PublicClassificationPremises.StorageContracts True True → SignStoreValue a negative →
        Run (SignStoreReturns slots a negative) run (fun (out, next) => ValidSlots next ∧ post out))
    | _ => run = .ok (.Err (mismatch span), slots)

def Checks.negate : Prop := Text → NumberPadding.Contracts → Negate

theorem negate : Checks.negate := by
  intro text padding slots span x
  cases x
  case Null => rfl
  case Number a =>
    dsimp only
    intro reads
    constructor
    · rintro ⟨narrow, zero⟩
      cases a with
      | Wide ptr => cases narrow
      | Narrow n =>
        have sign := negative_run (.Narrow n) (fun wide => (wide trivial).elim) slots
        obtain ⟨b, returned, result, source, classified⟩ :=
          ScalarSingle.narrow_zero n slots (!(stored (.Narrow n)).1.negative) zero
        refine ⟨.Ok (.Number b), ?_, b, rfl, by rw [result, source, neg_zero], classified⟩
        simp only [finish_negate, sign, returned, Std.bind_ok, Std.uncurry_apply_pair]
    · intro valid library content
      obtain ⟨d, payload, fields⟩ := ScalarSingle.payload_fields padding a (!(stored a).1.negative)
      have signed := (NumberConstructionProof.signs_holds padding slots a valid).2.2.1
        (fun _ => library.exponent trivial) (fun wide => reads.resolve_left wide) d fields (content d payload)
      constructor
      · rintro pair returned
        unfold finish_negate at returned
        cases computed : feelite.number.Number.negated a slots using Result.cases with
        | ret result =>
          obtain ⟨b, next⟩ := result
          obtain ⟨validNext, _, observed⟩ := signed.1 (b, next) computed
          simp only [computed, Std.bind_ok, Std.uncurry_apply_pair] at returned
          rw [← Result.ok_injective returned]
          refine ⟨validNext, b, rfl, ?_, ScalarSingle.sign_observation observed observed.1.symm⟩
          rw [BoundaryFinalStatementTypes.storage_value_eq, BoundaryFinalStatementTypes.storage_value_eq,
            ← BoundaryRoundProof.stored_eq, ← BoundaryRoundProof.stored_eq]
          exact observed.1
        | vis _ _ => simp [computed] at returned
        | div => simp [computed] at returned
      · intro returns
        obtain ⟨⟨b, next⟩, run⟩ := signed.2 (returns d payload)
        exact ⟨(.Ok (.Number b), next), by simp only [finish_negate, run, Std.bind_ok, Std.uncurry_apply_pair]⟩
  all_goals
    simp only [finish_negate, OperandCall.eval.failure.type_error, make text, Std.bind_ok,
      feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
      feelite.eval.failure.semantic_stop, mismatch]

def Checks.negateFromWords : Prop := Text → CoreDivision.PaddingCalls → Negate

theorem negateFromWords : Checks.negateFromWords :=
  fun text calls => negate text calls.contracts

def Kernel : ScalarSingle.Function → Prop
  | .parity _ => feelite.Feelite.IntegerProjectionPremises.Contracts ∧
      feelite.Feelite.IntegerProjectionPremises.FirstPremise feelite.core.slice.Slice.first
  | .absolute => NumberPadding.Contracts

def KernelCalls : ScalarSingle.Function → Prop
  | .parity _ => IntegerBoundary.Calls ∧
      feelite.Feelite.IntegerProjectionPremises.FirstPremise feelite.core.slice.Slice.first
  | .absolute => CoreDivision.PaddingCalls

theorem KernelCalls.contracts : ∀ {f : ScalarSingle.Function}, KernelCalls f → Kernel f
  | .parity _, calls => ⟨IntegerBoundary.contracts calls.1, calls.2⟩
  | .absolute, calls => CoreDivision.PaddingCalls.contracts calls

def Input : ScalarSingle.Function → Number → Prop
  | .parity _, _ => True
  | .absolute, a => SignClassified a

def Checks.nulls : Prop :=
  Text → NumericBinding.Library → Positional →
  ∀ (slots : WideSlots) (s : DecimalScale) (span : Span) (op : Str) (f : ScalarSingle.Function),
    ProgramRound.PreparedUnchanged slots s span (builtin f) op (single .Null)
      (.Err (numeric span op (toStr "INVALID_ARGUMENT")
        (toStr "this numeric argument does not accept null")))

theorem nulls : Checks.nulls := by
  intro text binding pos slots s span op f
  exact ⟨_, RoundInput.bindSingle pos span op (builtin f) .Null,
    ScalarSingle.null_argument text slots f s op span
      (NumericBinding.single binding span op none)⟩

def Calculated (f : ScalarSingle.Function) (q : ℚ) (span : Span) (op : Str)
    (run : Outcome Value → Prop) : Prop :=
  match f with
  | .parity test =>
    Parity test q (fun b => run (.Ok (.Boolean b))) (run (.Err (fraction span op)))
  | .absolute => ∃ b, run (.Ok (.Number b)) ∧ Holds (stored b) |q|

theorem calculate (text : Text) (binding : NumericBinding.Library) (pos : Positional)
    (slots : WideSlots) (s : DecimalScale) (span : Span) (op : Str) (f : ScalarSingle.Function)
    (a : Number) (kernel : Kernel f) (input : Input f a) (reads : IsNarrow a ∨ WideReads)
    (valid : ValidSlots slots) (library : PublicClassificationPremises.StorageContracts True True)
    (content : StoreValue) (returns : StoreReturns) :
    Calculated f (BoundarySpec.value (stored a)) span op
      (ProgramRound.PreparedAt slots s span (builtin f) op (single (.Number a))) := by
  have check := NumericBinding.single binding span op (some a)
  have bound := RoundInput.bindSingle pos span op (builtin f) (.Number a)
  cases f with
  | parity test =>
    have computed := ScalarSingle.parity_result text kernel.1 kernel.2 slots test s op a span check reads
    rw [BoundaryFinalStatementTypes.storage_value_eq] at computed
    simp only [Calculated]
    exact computed.map (fun _ done => ⟨_, bound, slots, done⟩)
      (fun bad => ⟨_, bound, slots, bad⟩)
  | absolute =>
    have calculated := (ScalarSingle.absolute kernel slots s op a span reads check).2 valid library
      (fun _ _ _ => content)
    obtain ⟨⟨out, next⟩, returned⟩ := calculated.2 (fun _ _ =>
      Or.inr (StoreReturnsAt.of_for ⟨returns.1 _, returns.2 _⟩))
    obtain ⟨_, b, eq, value, classified⟩ := calculated.1 (out, next) returned
    rw [eq] at returned
    rw [BoundaryFinalStatementTypes.storage_value_eq, BoundaryFinalStatementTypes.storage_value_eq] at value
    exact ⟨b, ⟨_, bound, next, returned⟩, value, classified input⟩

end
end Feelite.ProgramSingle

#print axioms Feelite.ProgramSingle.negate
#print axioms Feelite.ProgramSingle.negateFromWords
#print axioms Feelite.ProgramSingle.nulls
