import LiteralSpelling
import ArithmeticPublic

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open AtomExtract.«syntax».parser (Parser)
open AtomExtract.compile_options (MAX_SOURCE_BYTES)
open NumberLiteral (FoldPremise actualFold)
open OutcomeCall.«syntax».ast (Expr)
open ExactOperators.Checks (symbol operatorName)
open NestedArithmetic (Calculation Expected Located negate binary Answer Public)

noncomputable section

theorem spelled (lib : Library) (fold : FoldPremise actualFold)
    (messages : PowerDiagnostics.Text)
    {text : Str}
    {e : Expr} {tag : Str} {x : Expected} (origin : Spelled text e tag x) :
    Located e ∧ ∃ k, Calculation e k tag x := by
  induction origin with
  | @number e node raw span whole frac _ _ bump piece tok parsed kind first last =>
    obtain ⟨_, n, rfl, ⟨value, correct⟩, _⟩ := recover lib fold messages bump tok parsed
    have positive : 0 < raw.val.length := by
      have nonempty := tok.nonempty
      rw [tok.bytes, written]
      split
      next nil => subst frac; simp at nonempty; simpa using nonempty
      next => simp
    have written : e.span.start.val < e.span.end.val := by
      have len := piece.length
      omega
    change e.kind = .Number n at kind
    rw [← value]
    exact ⟨.number kind correct written, 1, .number kind correct⟩
  | sign kind _ first last child =>
    obtain ⟨layout, _, tree⟩ := child
    exact ⟨.sign kind layout first last, _, .sign kind tree⟩
  | apply kind _ _ first gap last l r =>
    obtain ⟨left, _, lhs⟩ := l
    obtain ⟨right, _, rhs⟩ := r
    exact ⟨.apply kind left right first gap last, _, .apply kind lhs rhs⟩


open ProgramProof (Inputs Unset Viewed DefaultStorage)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (CancellationSignal)
open NestedArithmetic (CompiledCalculation Answers)

def Checks.expression : Prop :=
  ProgramProof.SlotsTake →
  Library → FoldPremise actualFold → ExactNegation.Conversions → ExactOperators.Calls →
  PowerDiagnostics.Text → ExactOperators.Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (root : Expr), CompiledCalculation root p →
    ∀ (tag : Str) (x : Expected), Spelled i.text root tag x →
      root.span.end.val ≤ i.text.val.length →
      (∀ limit, MAX_SOURCE_BYTES = .ok limit → i.text.val.length ≤ limit.val) →
      ∃ k, Calculation root k tag x ∧ Answers p i root k tag x

theorem expression : Checks.expression := by
  intro take lib fold std calls text projection unset signal heap p i root compiled
    tag x origin endOfRoot size
  obtain ⟨layout, _, exactValue⟩ := spelled lib fold text origin
  obtain ⟨k, _, _, calculated, results⟩ :=
    NestedArithmetic.source take std calls text projection unset signal heap p i root compiled
      ⟨layout, endOfRoot, size⟩
  obtain ⟨_, rfl, rfl⟩ := NestedArithmetic.unique exactValue calculated
  exact ⟨k, calculated, results⟩

end
end Feelite.ArithmeticLiteral
