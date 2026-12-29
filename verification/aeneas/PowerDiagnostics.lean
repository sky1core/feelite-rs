import NumberDomainProbe
import DiagnosticText

namespace Feelite.PowerDiagnostics

open Aeneas Aeneas.Std
open feelite
open feelite.diagnostic (Span Diagnostic)
open feelite.eval.failure (EvaluationFailure)
open feelite.eval.numeric (PowerDomainError)

def TextAccess (code : Str → Result (alloc.borrow.Cow Str String)) (boxed : Str → Result Str)
    (copy : Str → Result String) (pack : String → Result Str) : Prop :=
  (∀ s, code s = .ok (.Borrowed s)) ∧
  (∀ s, boxed s = .ok s) ∧
  ∀ (msg : String) (h : msg.toByteArray.size ≤ U32.max),
    ∃ tmp, copy (toStr msg h) = .ok tmp ∧ pack tmp = .ok (toStr msg h)

def Text : Prop :=
  TextAccess alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from
    BoxStr.Insts.CoreConvertFromShared0Str.from
    alloc.string.String.Insts.CoreConvertFromShared0Str.from alloc.string.String.into_boxed_str

theorem satisfiable : ∃ code boxed copy pack, TextAccess code boxed copy pack := by
  obtain ⟨copy, pack, roundTrip⟩ := DiagnosticText.copy_pack
  exact ⟨fun s => .ok (.Borrowed s), fun s => .ok s, copy, pack, fun _ => rfl, fun _ => rfl,
    roundTrip⟩

def numeric (span : Span) (op code msg : Str) : EvaluationFailure :=
  .SemanticStop ⟨span, .Borrowed code, op, msg, none, toStr "DMN-1.6/numeric-semantics"⟩

def rejection (span : Span) : PowerDomainError → EvaluationFailure
  | .InvalidExponent => numeric span (toStr "**") (toStr "INVALID_ARGUMENT")
      (toStr "power requires an integer exponent in [-999999999, 999999999]")
  | .ZeroNegative => numeric span (toStr "**") (toStr "DIVISION_BY_ZERO")
      (toStr "a negative power of zero would divide by zero")
  | .ZeroZero => .SubsetStop ⟨span, .Borrowed (toStr "SUBSET_UNSUPPORTED"), toStr "**",
      toStr "this subset leaves the value of 0**0 undefined", none, toStr ""⟩

def overflow (span : Span) (op : Str) : EvaluationFailure :=
  numeric span op (toStr "NUMBER_OVERFLOW") (toStr "the numeric value is outside the supported range")

private theorem make (text : Text) (span : Span) (code : Str) (msg : String)
    (h : msg.toByteArray.size ≤ U32.max) :
    Diagnostic.new (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str)
      span code (toStr msg h) =
    .ok ⟨span, .Borrowed code, toStr "", toStr msg h, none, toStr ""⟩ := by
  obtain ⟨tmp, copied, packed⟩ := text.2.2 msg h
  simp only [Diagnostic.new, core.convert.IntoFrom.into, text.1, text.2.1,
    copied, packed, Std.bind_ok]

theorem domain_error (text : Text) (span : Span) (err : PowerDomainError) :
    PowerDomainError.failure err span = .ok (rejection span err) := by
  cases err <;>
    simp only [PowerDomainError.failure, eval.numeric.power_issue, make text, Std.bind_ok,
      Diagnostic.at_operation, Diagnostic.with_cause, core.convert.IntoFrom.into, text.2.1,
      eval.failure.semantic_stop, eval.numeric.NUMERIC_CAUSE, rejection, numeric]

theorem range_error (text : Text) (span : Span) (op : Str) :
    eval.numeric.range_overflow span op = .ok (overflow span op) := by
  simp only [eval.numeric.range_overflow, number.NUMERIC_RANGE_MESSAGE, make text, Std.bind_ok,
    Diagnostic.at_operation, Diagnostic.with_cause, core.convert.IntoFrom.into, text.2.1,
    eval.failure.semantic_stop, eval.numeric.NUMERIC_CAUSE, overflow, numeric]

end Feelite.PowerDiagnostics

#print axioms Feelite.PowerDiagnostics.satisfiable
#print axioms Feelite.PowerDiagnostics.domain_error
#print axioms Feelite.PowerDiagnostics.range_error
