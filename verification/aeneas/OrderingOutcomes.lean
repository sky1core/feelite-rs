import OrderingContext
import OrderingRun

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token label)
open ProgramExtract.program (Program)
open ProgramExtract.environment (PreparedInput)
open ProgramExtract.evaluation_context (CancellationSignal)
open ProgramProof (Inputs DefaultStorage Unset Viewed fresh start mark Reports)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearOrderingExtract.eval.linear (LinearProgram)
open LinearOrderingExtract.eval.source_eval (evaluate)
open RestatementView (Run)

noncomputable section

def Defaults : Prop :=
  Unset ∧ Viewed (none : Option CancellationSignal) ∧ (∃ s, DefaultStorage = .ok s)

variable {p : Program} {arg : Option PreparedInput} {slots : Option Slots}
  {e l r : Expr} {o : OrderedComparison} {v : Verdict}

theorem values {x y : Value} (takeSlots : ProgramProof.SlotsTake) (txt : PowerDiagnostics.Text)
    (calls : LibraryCalls) (defaults : Defaults) (share : SharedCopy) (i : Inputs p)
    (compiled : LinearProgram.lower e = .ok p.program) (root : e.kind = .Binary (token o) l r)
    (ready : Admitted p arg slots) (fitL : FitsHostSlot l) (fitR : FitsHostSlot r)
    (left : Leaf slots l (.Ok x)) (right : Leaf slots r (.Ok y))
    (pair : Pair e.span o x y v)
    (leftContent : ValueCopyContent x) (rightContent : ValueCopyContent y)
    (reads : ComparisonReads x y) :
    Answers p arg (exactlyReturning (ValueCopyReturns x ∧ ValueCopyReturns y)
      (v.stamp i.source.source_id)) := by
  obtain ⟨ctx, made, _, active⟩ := fresh defaults.1 defaults.2.1 defaults.2.2
  obtain ⟨a, lhs, first⟩ := Reading.ofLeaf (poll := Polls.fixed) left fitL active
  obtain ⟨b, rhs, second⟩ := Reading.ofLeaf (poll := Polls.fixed) right fitR active
  obtain ⟨a', b', ca, cb, stored⟩ := lowering_returned e l r (token o) (label o) a b p.program root lhs rhs
    (spelling o) (a.name_copied share) (b.name_copied share) compiled
  rw [first.lowered_eq ca leftContent, second.lowered_eq cb rightContent] at stored
  apply answers_run takeSlots i ready made
  · intro _ _
    exact ⟨label o, by rw [stored]; rfl⟩
  · intro n
    rw [stored]
    let s : Evaluation := { start i ctx n with input := slots }
    have execution := ordered_apply_run s s (fun _ => Polls.fixed) e.span l.span r.span
      (token o) (label o) first second active (value_copy share x leftContent) (value_copy share y rightContent) (dispatch calls txt _ pair reads)
    exact ⟨fun r h => ⟨_, execution.1 r h⟩, execution.2⟩

theorem absent_left (takeSlots : ProgramProof.SlotsTake) (txt : PowerDiagnostics.Text) (defaults : Defaults) (i : Inputs p)
    (ready : Admitted p arg slots) (site : LinearOrderingExtract.eval.linear.Site)
    {dest keyIndex : U32} {slot : Usize} {key : Key} {keyText : Str}
    (fit : SlotFits slot)
    (code : readIndex p.program.code 0#u32 = .ok (.Input dest (UScalar.cast .U32 slot) keyIndex))
    (atSite : readIndex p.program.sites 0#u32 = .ok site)
    (keyAt : readIndex p.program.names keyIndex = .ok key)
    (named : readName key = .ok keyText) (absent : Reads slots slot none) :
    Answers p arg (faults (toStr "UNKNOWN_NAME") keyText i.source.source_id site.span) := by
  obtain ⟨ctx, made, _, active⟩ := fresh defaults.1 defaults.2.1 defaults.2.2
  refine (answers (v := .problem (missing site.span keyText)) i ready takeSlots made ?_ ?_).imp ?_
  · intro x hx
    cases hx
  · intro n
    refine ⟨_, initial_input_missing { start i ctx n with input := slots } (fun _ => Polls.fixed)
      p.program site dest _ keyIndex key keyText code atSite keyAt active named
      (by rw [slot_roundtrip slot fit]; exact absent) txt⟩
  · intro _ _ result
    exact ⟨mark i.source.source_id (missing site.span keyText), Reports.of_borrowed rfl, result⟩

theorem absent_right (takeSlots : ProgramProof.SlotsTake) (txt : PowerDiagnostics.Text)
    (defaults : Defaults) (share : SharedCopy) (i : Inputs p)
    (compiled : LinearProgram.lower e = .ok p.program) (root : e.kind = .Binary (token o) l r)
    (ready : Admitted p arg slots) {x : Value} (fitL : FitsHostSlot l)
    (left : Leaf slots l (.Ok x)) {j : Usize} {key : Key} {keyText : Str} (fitR : SlotFits j)
    (kind : r.kind = .Host j key) (named : readName key = .ok keyText) (absent : Reads slots j none)
    (content : ValueCopyContent x) :
    Answers p arg (faultsReturning (ValueCopyReturns x) (toStr "UNKNOWN_NAME") keyText i.source.source_id r.span) := by
  obtain ⟨ctx, made, _, active⟩ := fresh defaults.1 defaults.2.1 defaults.2.2
  obtain ⟨a, lhs, first⟩ := Reading.ofLeaf (poll := Polls.fixed) left fitL active
  obtain ⟨a', b', ca, cb, stored⟩ := lowering_returned e l r (token o) (label o) a (.input j key) p.program
    root lhs kind (spelling o) (a.name_copied share) ((OperandShape.input j key).name_copied share) compiled
  have right : OperandShape.input j key = b' := Result.ok_injective cb
  rw [first.lowered_eq ca content, ← right] at stored
  refine (answers_run (v := .problem (missing r.span keyText)) takeSlots i ready made (returns := ValueCopyReturns x) ?_ ?_).imp ?_
  · intro z hz
    cases hz
  · intro n
    let s := { start i ctx n with input := slots }
    have empty : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 j)) none := by
      rw [slot_roundtrip j fitR]
      exact absent
    rw [stored]
    have execution : Run (ValueCopyReturns x)
        (evaluate.answer.observed (fun _ => Polls.fixed) s
          (orderedProgram e.span l.span r.span (token o) (label o) a (.input j key)))
        (· = (Verdict.inside (.problem (missing r.span keyText)), s)) := by
      cases first with
      | number | null | boolean =>
        exact run_of_eq (ordered_first_right_missing s (fun _ => Polls.fixed) e.span l.span r.span
          (token o) (label o) _ rfl j key keyText active named empty txt)
      | input go read bound =>
        exact (ordered_right_lookup share s (fun _ => Polls.fixed) e.span l.span r.span
          (token o) (label o) _ j _ key _ keyText x go read bound content txt).2 active named empty
    exact ⟨fun raw h => ⟨_, execution.1 raw h⟩, execution.2⟩
  · intro _ _ result
    refine ⟨mark i.source.source_id (missing r.span keyText), Reports.of_borrowed rfl, ?_, ?_⟩
    · exact ⟨fun y h => Result.ok_injective (result.1.1 y h), result.1.2⟩
    · exact ⟨fun y h => Result.ok_injective (result.2.1 y h), result.2.2⟩

end
end Feelite.OrderingEvaluation
