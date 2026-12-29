import IterationCursor
import DiagnosticText

namespace Feelite.IterationRejection
open Aeneas Aeneas.Std Result IterationExtract
open IterationExtract.eval.source_eval
open IterationExtract.eval.failure (EvaluationFailure)
open IterationExtract.number (Number)
open IterationExtract.diagnostic (Span)
open IterationExtract.eval.linear (IterationSite)
open IntegerProjectionSpecIndependent (IsInteger)
open IterationNumber
open IterationCursor (EndpointSearch EndpointMapOr)

noncomputable section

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

def stop (expr : Span) (op reason : Str) : EvaluationFailure :=
  .SubsetStop ⟨expr, .Borrowed (toStr "SUBSET_UNSUPPORTED"), op, reason, none, toStr ""⟩

theorem subset (text : Text) (expr : Span) (op : Str) (msg : String)
    (h : msg.toByteArray.size ≤ U32.max) :
    eval.failure.subset_stop expr op (toStr msg h) = .ok (stop expr op (toStr msg h)) := by
  obtain ⟨tmp, copied, packed⟩ := text.2.2 msg h
  simp only [eval.failure.subset_stop, diagnostic.Diagnostic.new,
    diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.1, text.2.1,
    copied, packed, Std.bind_ok, stop]

def Invalid (num : Number) : Prop :=
  ¬ IsInteger (endpointValue num) ∨ (10 : ℚ) ^ 18 ≤ |endpointValue num|

private theorem rejected {α : Type} (text : Text) (expr : Span) (op : Str) (msg : String)
    (h : msg.toByteArray.size ≤ U32.max) :
    ∃ reason, (do
      let failure ← eval.failure.subset_stop expr op (toStr msg h)
      ok (core.result.Result.Err failure : core.result.Result α EvaluationFailure)) =
      .ok (.Err (stop expr op reason)) := by
  refine ⟨toStr msg h, ?_⟩
  rw [subset text, bind_tc_ok]

theorem endpoint (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (text : Text)
    (expr : Span) (op : Str) (num : Number) (bad : Invalid num) :
    (IsNarrow num ∨ WideReads) →
    ∃ reason, eval.iteration_endpoint expr op num = .ok (.Err (stop expr op reason)) := by
  intro read
  obtain ⟨_, fractional, magnitude⟩ := IterationCursor.endpoint_result std search mapOr num read
  by_cases whole : IsInteger (endpointValue num)
  · have limit := magnitude.2 ⟨whole, Or.resolve_left bad (not_not.mpr whole)⟩
    rw [eval.iteration_endpoint, ← Std.bind_assoc, limit, Std.bind_ok]
    exact rejected text expr op _ _
  · have fraction := fractional.2 whole
    rw [eval.iteration_endpoint, ← Std.bind_assoc, fraction, Std.bind_ok]
    exact rejected text expr op _ _

variable {site : IterationSite} {last : Span} {operation : Str} {a b : Number} {lo hi : I64}

private theorem reversed (text : Text) (kind : site.kind = .For)
    (left : eval.iteration_endpoint site.source operation a = .ok (.Ok lo))
    (right : eval.iteration_endpoint last operation b = .ok (.Ok hi)) (order : hi.val < lo.val) :
    ∃ reason, open_iteration site operation (.Number a) (some (last, .Number b)) =
      .ok (.Err (stop last operation reason)) := by
  have rev : lo > hi := order
  simp only [IterationCursor.open_numbers site last operation a b kind, left, right,
    Std.bind_ok, ite_eq_left rev]
  exact rejected text last operation _ _

private theorem accepted (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr)
    (expr : Span) (op : Str) (num : Number) (read : IsNarrow num ∨ WideReads) (good : ¬ Invalid num) :
    ∃ n : I64, eval.iteration_endpoint expr op num = .ok (.Ok n) ∧
      endpointValue num = (n.val : ℚ) := by
  obtain ⟨k, eq⟩ := not_not.mp (not_or.mp good).1
  have bound := lt_of_not_ge (not_or.mp good).2
  rw [eq] at bound
  obtain ⟨n, run, hn⟩ := IterationCursor.converted std search mapOr
    expr op num k eq (by exact_mod_cast bound) read
  exact ⟨n, run, by rw [hn, eq]⟩

theorem rejected_iff (std : IntegerProjectionStandardDischarged.RemainingPremises)
    (search : EndpointSearch) (mapOr : EndpointMapOr) (text : Text)
    (kind : site.kind = .For)
    (a b : Number) (last : Span) (operation : Str) :
    (IsNarrow a ∨ WideReads) →
    (¬ Invalid a → IsNarrow b ∨ WideReads) →
    ((∃ reason,
      (Invalid a ∧ open_iteration site operation (.Number a) (some (last, .Number b)) =
        .ok (.Err (stop site.source operation reason))) ∨
      ((Invalid b ∨ (¬ Invalid a ∧ endpointValue b < endpointValue a)) ∧
        open_iteration site operation (.Number a) (some (last, .Number b)) =
          .ok (.Err (stop last operation reason)))) ↔
    ¬ (∃ first final : Int, endpointValue a = (first : ℚ) ∧ endpointValue b = (final : ℚ) ∧
      -(10 ^ 18 : Int) < first ∧ first ≤ final ∧ final < (10 : Int) ^ 18)) := by
  intro readA readB
  rw [← IterationCursor.opens_iff std search mapOr kind a b last operation readA
    (fun good => readB (not_or.mpr ⟨not_not_intro good.1, not_le.mpr good.2⟩))]
  constructor
  · rintro ⟨reason, (⟨_, run⟩ | ⟨_, run⟩)⟩ ⟨row, opened⟩ <;> rw [run] at opened <;> simp only [ok.injEq] at opened <;> cases opened
  · intro closed
    by_cases badA : Invalid a
    · obtain ⟨reason, left⟩ := endpoint std search mapOr text site.source operation a badA readA
      exact ⟨reason, .inl ⟨badA, by simp only [IterationCursor.open_numbers site last operation a b kind, left, Std.bind_ok]⟩⟩
    obtain ⟨lo, left, eqA⟩ := accepted std search mapOr site.source operation a readA badA
    by_cases badB : Invalid b
    · obtain ⟨reason, right⟩ := endpoint std search mapOr text last operation b badB (readB badA)
      exact ⟨reason, .inr ⟨.inl badB, by simp only [IterationCursor.open_numbers site last operation a b kind, left, right, Std.bind_ok]⟩⟩
    obtain ⟨hi, right, eqB⟩ := accepted std search mapOr last operation b (readB badA) badB
    have order : hi.val < lo.val := by
      by_contra! ascending
      obtain ⟨row, run, _⟩ := IterationCursor.open_range kind left right ascending
      exact closed ⟨row, run⟩
    obtain ⟨reason, run⟩ := reversed text kind left right order
    exact ⟨reason, .inr ⟨.inr ⟨badA, by rw [eqA, eqB]; exact_mod_cast order⟩, run⟩⟩

end
end Feelite.IterationRejection

#print axioms Feelite.IterationRejection.satisfiable
#print axioms Feelite.IterationRejection.subset
#print axioms Feelite.IterationRejection.endpoint
#print axioms Feelite.IterationRejection.rejected_iff
