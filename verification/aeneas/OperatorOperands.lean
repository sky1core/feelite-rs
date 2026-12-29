import OperandCalls
import BoundaryCallerSpec

namespace Feelite.OperatorOperands

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec
open OperandCall (numericPair textPair)
open OperandCall.syntax.ast (Op)
open OperandCall.value (Value)
open feelite.number (WideSlots)

abbrev Text := OperandCall.alloc.rcs.arc.Arc Str
abbrev Join := Span → Text → Text → Result (Outcome Value)
abbrev Calculate := WideSlots → Span → Arithmetic → Number → Number → Result (Outcome Number × WideSlots)

def token : Arithmetic → Op
  | .Plus => .Plus
  | .Minus => .Minus
  | .Multiply => .Multiply
  | .Divide _ => .Divide

def isPlus : Op → Bool
  | .Plus => true
  | _ => false

def compatible (op : Op) (a b : Value) : Bool :=
  numericPair a b || (isPlus op && textPair a b)

def inject : Option Number → Value
  | .none => .Null
  | .some n => .Number n

noncomputable def mismatch (span : Span) (label : Str) :=
  OperandCall.eval.failure.type_error span label
    (toStr "this operator does not accept these operand types")

noncomputable def wrap (run : Result (Outcome Number × WideSlots)) :
    Result (Outcome Value × WideSlots) := do
  let (raw, slots) ← run
  match raw with
  | .Ok n => .ok (.Ok (.Number n), slots)
  | .Err failure => .ok (.Err failure, slots)

noncomputable def withSlots (slots : WideSlots) (run : Result (Outcome Value)) :
    Result (Outcome Value × WideSlots) := do
  let out ← run
  .ok (out, slots)

noncomputable def ordinary (calculate : Calculate) (join : Join) (slots : WideSlots) (span : Span)
    (op : Arithmetic) (a b : Value) : Result (Outcome Value × WideSlots) := do
  let text ← Op.text (token op)
  match compatible (token op) a b, a, b with
  | true, .String x, .String y =>
    match op with
    | .Plus => withSlots slots (join span x y)
    | _ => withSlots slots (failed (mismatch span text))
  | true, .Number x, .Number y => wrap (calculate slots span op x y)
  | true, .Null, _ => .ok (.Ok .Null, slots)
  | true, _, .Null => .ok (.Ok .Null, slots)
  | _, _, _ => withSlots slots (failed (mismatch span text))

def label : Arithmetic → Str
  | .Plus => toStr "+"
  | .Minus => toStr "-"
  | .Multiply => toStr "*"
  | .Divide _ => toStr "/"

def Numeric (v : Value) : Prop := v = .Null ∨ ∃ n, v = .Number n
def Textual (v : Value) : Prop := v = .Null ∨ ∃ s, v = .String s

theorem compatible_iff (op : Op) (a b : Value) :
    compatible op a b = true ↔
      (Numeric a ∧ Numeric b) ∨ (op = .Plus ∧ Textual a ∧ Textual b) := by
  have add : isPlus op = true ↔ op = .Plus := by cases op <;> simp [isPlus]
  cases a <;> cases b <;> simp [compatible, numericPair, textPair, Numeric, Textual, add]

theorem lists (op : Op) (xs : OperandCall.value.Collection Value) (v : Value) :
    compatible op (.List xs) v = false ∧ compatible op v (.List xs) = false := by
  simp [← Bool.not_eq_true, compatible_iff, Numeric, Textual]

theorem mismatch_at (span : Span) (label : Str) :
    mismatch span label = (do
      let diag ← OperandCall.diagnostic.Diagnostic.new (core.convert.IntoFrom
        OperandCall.alloc.string.String.Insts.CoreConvertFromShared0Str) span
        (toStr "TYPE_MISMATCH") (toStr "this operator does not accept these operand types")
      let tagged ← OperandCall.diagnostic.Diagnostic.at_operation diag label
      OperandCall.eval.failure.semantic_stop tagged) := rfl

theorem symbol (op : Arithmetic) : Op.text (token op) = .ok (label op) := by cases op <;> rfl

theorem projection (x : Option Number) : Value.as_number (inject x) = .ok x := by
  cases x <;> rfl

theorem allowed (op : Op) (x y : Option Number) : compatible op (inject x) (inject y) = true := by
  cases x <;> cases y <;> rfl

theorem wrap_ok :
  ∀ (n : Number) (slots : WideSlots),
    wrap (.ok (.Ok n, slots)) = .ok (.Ok (.Number n), slots) := by
  intro n slots
  simp only [wrap, bind_ok]
  rfl

theorem wrap_failed :
  ∀ (failure : Result Failure) (slots : WideSlots),
    wrap (do let e ← failure; .ok (.Err e, slots)) = withSlots slots (failed failure) := by
  intro failure slots
  cases failure <;> simp [wrap, withSlots, failed]

theorem rejected (calculate : Calculate) (join : Join) (slots : WideSlots) (span : Span)
    (op : Arithmetic) (a b : Value) (bad : compatible (token op) a b = false) :
    ordinary calculate join slots span op a b = withSlots slots (failed (mismatch span (label op))) := by
  rw [ordinary, symbol, bind_ok]
  simp only [bad]

theorem list_failure :
  ∀ (calculate : Calculate) (join : Join) (slots : WideSlots) (span : Span)
    (op : Arithmetic) (xs : OperandCall.value.Collection Value) (v : Value),
    ordinary calculate join slots span op (.List xs) v = withSlots slots (failed (mismatch span (label op))) ∧
    ordinary calculate join slots span op v (.List xs) = withSlots slots (failed (mismatch span (label op))) := by
  intro calculate join slots span op xs v
  exact ⟨rejected _ _ _ _ _ _ _ (lists _ _ _).1, rejected _ _ _ _ _ _ _ (lists _ _ _).2⟩

theorem null_value (calculate : Calculate) (join : Join) (slots : WideSlots) (span : Span)
    (op : Arithmetic) (a b : Value) (ok : compatible (token op) a b = true)
    (missing : a = .Null ∨ b = .Null) :
    ordinary calculate join slots span op a b = .ok (.Ok .Null, slots) := by
  rw [ordinary, symbol, bind_ok]
  simp only [ok]
  rcases missing with rfl | rfl
  · cases b <;> rfl
  · cases a <;> rfl

theorem text_add :
  ∀ (calculate : Calculate) (join : Join) (slots : WideSlots) (span : Span) (x y : Text),
    ordinary calculate join slots span .Plus (.String x) (.String y) = withSlots slots (join span x y) := by
  intro calculate join slots span x y
  rw [ordinary, symbol, bind_ok]
  rfl

theorem numbers :
  ∀ (calculate : Calculate) (join : Join) (slots : WideSlots) (span : Span) (op : Arithmetic) (a b : Number),
    ordinary calculate join slots span op (.Number a) (.Number b) = wrap (calculate slots span op a b) := by
  intro calculate join slots span op a b
  rw [ordinary, symbol, bind_ok]
  rfl

end Feelite.OperatorOperands

#print axioms Feelite.OperatorOperands.compatible_iff
#print axioms Feelite.OperatorOperands.lists
#print axioms Feelite.OperatorOperands.projection
#print axioms Feelite.OperatorOperands.allowed
#print axioms Feelite.OperatorOperands.mismatch_at
#print axioms Feelite.OperatorOperands.wrap_ok
#print axioms Feelite.OperatorOperands.wrap_failed
#print axioms Feelite.OperatorOperands.symbol
#print axioms Feelite.OperatorOperands.rejected
#print axioms Feelite.OperatorOperands.list_failure
#print axioms Feelite.OperatorOperands.null_value
#print axioms Feelite.OperatorOperands.text_add
#print axioms Feelite.OperatorOperands.numbers
