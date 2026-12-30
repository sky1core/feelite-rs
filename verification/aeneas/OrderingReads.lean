import OrderingLowering
import StackObservations

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Span Outcome)
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.evaluation_context (EvaluationContext)

noncomputable section

abbrev SlotFits (slot : Usize) : Prop := slot.val ≤ U32.max

def FitsHostSlot (e : Expr) : Prop :=
  match e.kind with
  | .Host slot _ => SlotFits slot
  | _ => True

theorem slot_roundtrip (slot : Usize) (fits : SlotFits slot) :
    UScalar.cast .Usize (UScalar.cast .U32 slot) = slot := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq]
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by unfold SlotFits at fits; scalar_tac)

inductive Reading (ctx : EvaluationContext) (slots : Option Slots) (poll : Poll) :
    OperandShape → Value → Prop where
  | number (n : BoundarySpec.Number) : Reading ctx slots poll (.number n) (.Number n)
  | null : Reading ctx slots poll .null .Null
  | boolean (b : Bool) : Reading ctx slots poll (.boolean b) (.Boolean b)
  | input {slot : Usize} {key : Key} {spelling : Str} {v : Value}
      (active : poll ctx = .ok false) (named : readName key = .ok spelling)
      (found : Reads slots (UScalar.cast .Usize (UScalar.cast .U32 slot)) (some v)) :
      Reading ctx slots poll (.input slot key) v

def OperandShape.nextPc (shape : OperandShape) (pc : U32) : U32 :=
  match shape with
  | .input .. => if pc = 0#u32 then 1#u32 else 2#u32
  | _ => pc

theorem Reading.ofLeaf {ctx : EvaluationContext} {slots : Option Slots} {e : Expr} {v : Value}
    {poll : Poll} (leaf : Leaf slots e (.Ok v)) (fits : FitsHostSlot e)
    (active : poll ctx = .ok false) :
    ∃ shape : OperandShape, e.kind = shape.kind ∧ Reading ctx slots poll shape v := by
  generalize out : core.result.Result.Ok v = result at leaf
  cases leaf with
  | number n kind => cases out; exact ⟨.number n, kind, .number n⟩
  | null kind => cases out; exact ⟨.null, kind, .null⟩
  | boolean b kind => cases out; exact ⟨.boolean b, kind, .boolean b⟩
  | host slot key spelling found kind named bound =>
    cases found with
    | none => simp [lookupResult] at out
    | some x =>
      simp only [lookupResult, core.result.Result.Ok.injEq] at out
      subst x
      rw [FitsHostSlot, kind] at fits
      exact ⟨.input slot key, kind, .input active named (by rw [slot_roundtrip slot fits]; exact bound)⟩

theorem Reading.lowered_eq {ctx : EvaluationContext} {slots : Option Slots} {poll : Poll}
    {shape next : OperandShape} {v : Value} (reading : Reading ctx slots poll shape v)
    (copied : shape.lowered = .ok next) (content : ValueCopyContent v) : next = shape := by
  cases reading with
  | number => exact OperandShape.lowered_number copied content
  | null | boolean | input => exact (Result.ok_injective copied).symm

end
end Feelite.OrderingEvaluation
