import Batteries.Tactic.OpenPrivate
import ModeLayout
import ModeRuns
import SumArguments
import ExactDiagnostic
import RestatementView
import BoundaryFinalStatementTypes

namespace Feelite.RankPublication

open Aeneas Aeneas.Std
open BoundarySpec (Span Classified)
open feelite.number (Number)
open DecimalStorage (Fits)
open RestatementView
open ModeLayout (error)
open ModeRuns (Modes bucket)
open OperandCall.value (Value Collection)
open feelite.number.render_segments (DigitDomain)
open PowerDiagnostics (Text numeric)
open PublicationExtract.eval.publication (validate)

open private make from PowerDiagnostics
open private public_domain from ExactPublication

noncomputable section

def Checks.selected : Prop :=
  ∀ (xs out : List Number), Modes xs out →
    out.Subperm xs ∧
    ((∀ n ∈ xs, Classified (stored n)) →
      (out.findSome? error = none ↔ ∀ n ∈ out, Fits 38 (RestatementView.value (stored n).1)))

theorem selected : Checks.selected := by
  intro xs out h
  obtain ⟨order, _, _, _, representatives⟩ := h
  have nodup : out.Nodup := List.nodup_iff_pairwise_ne.mpr
    ((List.pairwise_map.mp order).imp (fun hab eq =>
      (ne_of_lt hab) (congrArg (fun n => BoundarySpec.value (stored n)) eq)))
  have subset : out ⊆ xs := by
    intro x hx
    have item : x ∈ bucket (BoundarySpec.value (stored x)) out :=
      List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩
    rw [representatives] at item
    split at item
    · exact (List.mem_filter.mp (List.mem_of_mem_take item)).1
    · contradiction
  refine ⟨nodup.subperm subset, ?_⟩
  intro classified
  rw [List.findSome?_eq_none_iff]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  let fields := (stored n).1
  have permitted := DecimalClassification.classification fields.coefficient fields.exponent
    fields.negative (stored n).2 (classified n (subset hn))
  rw [BoundaryFinalStatementTypes.storage_value_eq, BoundaryCommon.valueOf_eq, ← permitted]
  unfold error
  cases (stored n).2 <;> simp

theorem first_error {xs : List Number} {why : DigitDomain} (first : xs.findSome? error = some why) :
    ∃ n ∈ xs, (stored n).2 = .Err why := by
  obtain ⟨n, mem, found⟩ := List.exists_of_findSome?_eq_some first
  refine ⟨n, mem, ?_⟩
  unfold error at found
  cases domain : (stored n).2 <;> simp_all

def Contains : Value → List Number → Prop
  | .Number x, xs => xs = [x]
  | .List c, xs => c.rows.val.rows.val = xs.map Value.Number ∧ ModeLayout.Matches xs c.rows.val.layout
  | _, _ => False

def Checks.validated : Prop :=
  SumArguments.Backing → ExactOperators.Projection → Text →
  ∀ (v : Value) (xs : List Number) (span : Span) (op : Str), Contains v xs →
    (∀ n, v = .Number n → IsNarrow n ∨ WideReads) →
    validate v span op = .ok (match xs.findSome? error with
      | none => .Ok ()
      | some d => .Err (ExactStack.rejection span op d))

theorem validated : Checks.validated := by
  intro backing project text v xs span op contains reads
  have cached : PublicationExtract.value.Value.numeric_domain v = .ok (xs.findSome? error) := by
    cases v <;> simp only [Contains] at contains
    case Number x =>
      have read := public_domain x (reads x rfl).symm
      subst xs
      cases h : (stored x).2 <;>
        simp only [PublicationExtract.value.Value.numeric_domain, read, Std.bind_ok,
          h, project.1, project.2, error, List.findSome?_cons, List.findSome?_nil]
    case List c =>
      have cache := contains.2.2.2.2.2.2.2.2
      simp only [PublicationExtract.value.Value.numeric_domain, BinaryExtract.value.Collection.layout,
        backing c, Std.bind_ok, cache]
  rw [validate, cached, Std.bind_ok]
  cases xs.findSome? error with
  | none => rfl
  | some d =>
    cases d <;>
      simp only [PublicationExtract.number.DigitDomain.diagnostic_fields, Std.bind_ok,
        Std.uncurry_apply_pair, feelite.number.NUMERIC_RANGE_MESSAGE, make text,
        feelite.diagnostic.Diagnostic.at_operation, feelite.diagnostic.Diagnostic.with_cause,
        core.convert.IntoFrom.into, text.2.1, feelite.eval.failure.semantic_stop,
        feelite.eval.numeric.NUMERIC_CAUSE, numeric, ExactStack.rejection, ExactStack.reason]


end
end Feelite.RankPublication
