import ExactPublication
import BoundaryCommon
import DecimalClassification
import RestatementView

namespace Feelite.ExactStack

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored WideReads IsNarrow)
open feelite.number.render_segments (DigitDomain)
open PublicationExtract.eval.publication (validate)
open PowerDiagnostics (Text numeric)
open ExactOperators (Projection)
open private make from PowerDiagnostics

def reason : DigitDomain → Str
  | .Overflow => toStr "the numeric value is outside the supported range"
  | .FractionalPrecision => toStr "numeric value exceeds supported fractional precision"
  | .Precision => toStr "numeric value exceeds supported significant precision"

def rejection (span : Span) (op : Str) (why : DigitDomain) : Failure :=
  numeric span op (toStr "NUMBER_OVERFLOW") (reason why)

theorem allowed {n : Number} {q : ℚ} (held : Holds (stored n) q) :
    PublicClassificationSpecIndependent.Allowed q (stored n).2 := by
  have truth := (allowedResult_iff_signedValue (stored n).1 (stored n).2).mp held.2
  have same : PublicClassificationSpecIndependent.signedValue (stored n).1 = q := by
    rw [← held.1, BoundarySpec.value, BoundaryCommon.valueOf_eq]
    unfold PublicClassificationSpecIndependent.signedValue PublicClassificationSpecIndependent.exactValue PublicClassificationSpecIndependent.valueOf
    rw [← PublicClassificationSpecIndependent.coefficientValue_eq]
    cases (stored n).1.negative <;> simp
  rwa [same] at truth

theorem classifies {n : Number} {q : ℚ} (held : Holds (stored n) q) :
    (stored n).2 = .Ok () ↔ Fits 38 q := by
  rw [← held.1, BoundarySpec.value, BoundaryCommon.valueOf_eq]
  exact DecimalClassification.classification _ _ _ _ held.2

private theorem domain (n : Number) (reads : WideReads ∨ IsNarrow n) :
    feelite.number.Number.public_domain n = .ok (stored n).2 := by
  cases n with
  | Narrow n =>
    rcases n with ⟨flags, _, _⟩
    cases flags <;> rfl
  | Wide p =>
    have read := reads.resolve_right (fun narrow => narrow) p
    change feelite.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global p =
      .ok p.val at read
    simp only [feelite.number.Number.public_domain, read, Std.bind_ok]
    rfl

def Checks.explanation : Prop :=
  Projection → Text → ∀ (span : Span) (op : Str) (n : Number) (q : ℚ),
    Holds (RestatementView.stored n) q → ¬ Fits 38 q →
    (RestatementView.WideReads ∨ RestatementView.IsNarrow n) →
    ∃ why, (Feelite.RestatementView.stored n).2 = .Err why ∧ PublicClassificationSpecIndependent.Allowed q (.Err why) ∧
      validate (.Number n) span op = .ok (.Err (rejection span op why))

theorem explanation : Checks.explanation := by
  intro projection text span op n q held outside reads
  have truth := allowed held
  have observed := domain n reads
  cases err : (stored n).2 with
  | Ok u =>
    cases u
    exact False.elim (outside ((classifies held).mp err))
  | Err why =>
    have read : feelite.number.Number.public_domain n = .ok (.Err why) := by
      simpa only [err] using observed
    refine ⟨why, rfl, ?_, ?_⟩
    · simpa only [err] using truth
    cases why <;>
      simp only [validate, PublicationExtract.value.Value.numeric_domain,
        read, projection.2, Std.bind_ok, Std.uncurry_apply_pair,
        PublicationExtract.number.DigitDomain.diagnostic_fields,
        feelite.number.NUMERIC_RANGE_MESSAGE, make text, feelite.diagnostic.Diagnostic.at_operation,
        feelite.diagnostic.Diagnostic.with_cause, core.convert.IntoFrom.into, text.2.1,
        feelite.eval.failure.semantic_stop, feelite.eval.numeric.NUMERIC_CAUSE, rejection, reason, numeric]

end Feelite.ExactStack
