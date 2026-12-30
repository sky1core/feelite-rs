import NumberPublication
import BoundaryCommon
import DecimalClassification
import PowerDiagnostics
import Batteries.Tactic.OpenPrivate

namespace Feelite.ExactOperators

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open feelite.number.render_segments (DigitDomain)
open PublicationExtract.eval.publication (validate)
open PublicationExtract.core.result.Result (err)
open PowerDiagnostics (Text numeric)
open private make from PowerDiagnostics

def Projection : Prop :=
  err (core.result.Result.Ok () : core.result.Result Unit DigitDomain) = .ok none ∧
    ∀ e : DigitDomain, err (core.result.Result.Err e : core.result.Result Unit DigitDomain) =
      .ok (some e)

private theorem public_domain (n : Number)
    (reads : RestatementView.WideReads ∨ RestatementView.IsNarrow n) :
    n.public_domain = .ok (RestatementView.stored n).2 := by
  cases n with
  | Narrow n =>
    cases flags : n.flags <;> simp only [feelite.number.Number.public_domain,
      feelite.number.NarrowFlags.public_domain, RestatementView.stored,
      RestatementView.narrowFields, RestatementView.narrowDomain, flags]
  | Wide p =>
    rcases reads with reads | impossible
    · have read := reads p
      unfold RestatementView.deref at read
      simp only [feelite.number.Number.public_domain, read, Std.bind_ok, RestatementView.stored]
    · exact False.elim impossible

theorem publish (projection : Projection) (text : Text) (span : Span) (operation : Str)
    (n : Number) {q : ℚ} (held : Holds (RestatementView.stored n) q) :
    (RestatementView.WideReads ∨ RestatementView.IsNarrow n) →
    let result := validate (.Number n) span operation
    (Fits 38 q → result = .ok (.Ok ())) ∧
    (¬ Fits 38 q → ∃ message,
      result = .ok (.Err (numeric span operation (toStr "NUMBER_OVERFLOW") message))) := by
  intro reads
  let f := (RestatementView.stored n).1
  have publicValue : (RestatementView.stored n).2 = .Ok () ↔ Fits 38 (value (RestatementView.stored n)) := by
    rw [value, BoundaryCommon.valueOf_eq]
    exact DecimalClassification.classification f.coefficient f.exponent f.negative
      (RestatementView.stored n).2 held.2
  rw [held.1] at publicValue
  have domain := public_domain n reads
  constructor
  · intro fit
    simp only [validate, PublicationExtract.value.Value.numeric_domain,
      domain, publicValue.mpr fit,
      projection.1, Std.bind_ok]
  · intro large
    cases h : (RestatementView.stored n).2 with
    | Ok u => exact False.elim (large (publicValue.mp h))
    | Err e =>
      cases e <;>
        simp only [validate, PublicationExtract.value.Value.numeric_domain,
          domain, h, projection.2, Std.bind_ok, Std.uncurry_apply_pair,
          PublicationExtract.number.DigitDomain.diagnostic_fields,
          feelite.number.NUMERIC_RANGE_MESSAGE, make text, feelite.diagnostic.Diagnostic.at_operation,
          feelite.diagnostic.Diagnostic.with_cause, core.convert.IntoFrom.into, text.2.1,
          feelite.eval.failure.semantic_stop, feelite.eval.numeric.NUMERIC_CAUSE, numeric]
      all_goals exact ⟨_, rfl⟩

end Feelite.ExactOperators

#print axioms Feelite.ExactOperators.publish
