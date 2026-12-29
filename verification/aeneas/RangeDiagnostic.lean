import ProgramSource
import ExactDiagnostic

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std
open BoundarySpec (Number Classified value)
open RestatementView (stored)
open feelite.diagnostic (Diagnostic Span)
open feelite.number.render_segments (DigitDomain)

/-- A `NUMBER_OVERFLOW` diagnostic that carries the message of the reason `why`. -/
structure RangeReport (d : Diagnostic) (op : Str) (id : Label) (span : Span) (why : DigitDomain) : Prop
    extends Reports d op id span (toStr "NUMBER_OVERFLOW") where
  message_eq : PublicationExtract.number.DigitDomain.diagnostic_fields why =
    .ok (toStr "NUMBER_OVERFLOW", d.message)

theorem Reports.range {d : Diagnostic} {op : Str} {id : Label} {span : Span} {why : DigitDomain}
    (fields : Reports d op id span (toStr "NUMBER_OVERFLOW")) (message : d.message = ExactStack.reason why) :
    RangeReport d op id span why := by
  refine ⟨fields, ?_⟩
  rw [message]
  cases why <;>
    simp only [PublicationExtract.number.DigitDomain.diagnostic_fields, feelite.number.NUMERIC_RANGE_MESSAGE,
      ExactStack.reason]

/-- A `NUMBER_OVERFLOW` diagnostic whose reason is true of `q`. -/
def OutsideRange (q : ℚ) (d : Diagnostic) (op : Str) (id : Label) (span : Span) : Prop :=
  ∃ why, PublicClassificationSpecIndependent.Allowed q (.Err why) ∧ RangeReport d op id span why

/-- If each of `xs` is correctly classified, the reason `why` is true of one of them. -/
def Explains (xs : List Number) (why : DigitDomain) : Prop :=
  (∀ n ∈ xs, Classified (stored n)) →
    ∃ n ∈ xs, PublicClassificationSpecIndependent.Allowed (value (stored n)) (.Err why)

theorem explains {xs : List Number} {why : DigitDomain}
    (found : ∃ n ∈ xs, (stored n).2 = .Err why) : Explains xs why := by
  intro classified
  obtain ⟨n, mem, reason⟩ := found
  exact ⟨n, mem, reason ▸ ExactStack.allowed ⟨rfl, classified n mem⟩⟩

end Feelite.ProgramProof
