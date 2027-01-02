import DecimalCompile
import DecimalContext
import RestatementView

namespace Feelite.DecimalLine

open Aeneas Aeneas.Std
open ExactOperators (Projection)
open ProgramExtract.evaluation_context (CancellationSignal)
open ProgramExtract.environment (Environment)
open ProgramProof (Unset Viewed DefaultStorage)
open feelite.alloc.rcs.arc (Arc)
open ArithmeticLiteral (Admitted leaf)
open ComparisonCompile (refOf Within)

noncomputable section

def Checks.evaluated : Prop :=
  ProgramProof.SlotsTake →
  Library → Projection → Unset →
  Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ {env : Environment} {names : Slice (Arc Str)} {shapes : Slice AtomExtract.host_shapes.Shape},
    refOf env.names = .ok names → refOf env.shapes = .ok shapes →
  ∀ {s : Str} {a b : List U8}, Within s → ArithmeticLiteral.Token s a b → Admitted s a b →
    ∃ span p n, Compiled env s a b span p n ∧ Returned p none span n

theorem evaluated : Checks.evaluated := by
  intro take lib projection unset view heap env names shapes hn hs s a b size token fits
  obtain ⟨_, span, _, _, _, _, build⟩ := literal lib hn hs size token
  obtain ⟨p, n, compiled⟩ := build fits
  refine ⟨span, p, n, compiled, ?_⟩
  obtain ⟨_, lowered, _, _, ⟨i, unnamed, _⟩, holds, ok, narrow, _⟩ := compiled
  have answer := returned take projection lib.text unset view heap p i (leaf span n) n
    rfl lowered holds.2 ok narrow
  rw [unnamed] at answer
  exact answer

end
end Feelite.DecimalLine

#print axioms Feelite.DecimalLine.context
#print axioms Feelite.DecimalLine.evaluated
