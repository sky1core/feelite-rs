import ExactOperatorCore
import DirectCalls
import DecimalArithmetic
import NumberStorageSpec
import ExactPublication
import LinkedArithmetic
import DecimalClassificationProved
import CoreWorld.ExactArithmeticRadixCombine
import CoreWorld.ExactArithmeticActiveMultiply

namespace Feelite.ExactOperators

open RestatementView (Run ValidSlots WideReads IsNarrow SelectsNarrow StoreValue toFixed)
open feelite.number (WideSlots)

open Aeneas Aeneas.Std
open BoundarySpec
open DecimalArithmetic (ArithmeticReturns ArithmeticContent Successful)
open DecimalStorage (Fits)
open feelite.Feelite.ExactComparisonPremiseModels (IteratorCmpPremise ReferenceOrdPremise)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (operate_binary)
open NormalizeExtractedBridge (exactPrimitives)

namespace Checks

def symbol : Operation → OperandCall.syntax.ast.Op
  | .Add => .Plus
  | .Subtract => .Minus
  | .Multiply => .Multiply

def operatorName : Operation → Str
  | .Add => toStr "+"
  | .Subtract => toStr "-"
  | .Multiply => toStr "*"


def boundary : Prop :=
  Calls → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ slots span operation op a b,
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := feelite.eval.numeric.fixed_stored_operation slots span operation op a b
    let success := Successful run q
    let read := IsNarrow a ∧ IsNarrow b ∨ WideReads
    let ready := ValidSlots slots → read → ArithmeticContent op a b →
      Run (ArithmeticReturns slots op a b) run (fun (out, next) =>
        ∃ n, out = .Ok n ∧ ValidSlots next ∧
          Holds (RestatementView.stored n) q ∧ Canonical (RestatementView.stored n).1)
    (Fits 76 q → ready) ∧
    (¬ Fits 76 q → read →
      run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots))) ∧
    (success → read → Fits 76 q) ∧
    (Fits 38 (value (RestatementView.stored a)) → Fits 38 (value (RestatementView.stored b)) →
      Fits 76 q ∧ ready)

def preservesState (before after : Evaluation) : Prop :=
  ValidSlots after.wide_slots ∧ { after with wide_slots := before.wide_slots } = before

def Published (n : Number) (q : ℚ) : Prop :=
  (IsNarrow n ∨ WideReads) →
  ∀ site op, let check := PublicationExtract.eval.publication.validate (.Number n) site op
    (Fits 38 q → check = .ok (.Ok ())) ∧
    (¬ Fits 38 q → ∃ message,
      check = .ok (.Err (PowerDiagnostics.numeric site op (toStr "NUMBER_OVERFLOW") message)))

def StoredOutput (s : Evaluation) (q : ℚ) (out : Outcome OperandCall.value.Value × Evaluation) : Prop :=
  ∃ n, out.1 = .Ok (.Number n) ∧ preservesState s out.2 ∧
    Holds (RestatementView.stored n) q ∧ Canonical (RestatementView.stored n).1 ∧
    ((RestatementView.stored n).2 = .Ok () ↔ Fits 38 q)

def stored : Prop :=
  Calls → PowerDiagnostics.Text → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (s : Evaluation) (span : Span) (op : Operation) (a b : Number),
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := operate_binary s span (symbol op) (.Number a) (.Number b)
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (Fits 76 q → ValidSlots s.wide_slots → ArithmeticContent op a b →
      Run (ArithmeticReturns s.wide_slots op a b) run (StoredOutput s q)) ∧
    (¬ Fits 76 q → run = .ok (.Err (PowerDiagnostics.overflow span (operatorName op)), s))

def public_operands : Prop :=
  Calls → PowerDiagnostics.Text → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (s : Evaluation) (span : Span) (op : Operation) (a b : Number),
    Fits 38 (value (RestatementView.stored a)) → Fits 38 (value (RestatementView.stored b)) →
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) → ValidSlots s.wide_slots → ArithmeticContent op a b →
    Run (ArithmeticReturns s.wide_slots op a b)
      (operate_binary s span (symbol op) (.Number a) (.Number b)) (StoredOutput s q)

def binary : Prop :=
  Calls → Projection → PowerDiagnostics.Text → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (s : Evaluation) (span : Span) (op : Operation) (a b : Number),
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := operate_binary s span (symbol op) (.Number a) (.Number b)
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (Fits 76 q → ValidSlots s.wide_slots → ArithmeticContent op a b →
      Run (ArithmeticReturns s.wide_slots op a b) run (fun out =>
        StoredOutput s q out ∧ ∃ n, out.1 = .Ok (.Number n) ∧ Published n q)) ∧
    (¬ Fits 76 q → run = .ok (.Err (PowerDiagnostics.overflow span (operatorName op)), s))

end Checks
end Feelite.ExactOperators
