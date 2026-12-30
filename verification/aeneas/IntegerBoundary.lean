import BoundaryParityProof
import BoundaryEndpointProof
import CoreDivision
import RestatementView

namespace Feelite.IntegerBoundary

open Aeneas Aeneas.Std
open BoundarySpec BoundaryFinalStatementTypes
open feelite.Feelite.IntegerProjectionPremises
open feelite.Feelite.ExactComparisonPremiseModels

noncomputable section

structure Calls : Prop where
  position : RPositionPremise extractedRPosition
  multiply : IntrinsicPremise feelite.core.num.U64.carrying_mul_add
  first : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut

theorem contracts (c : Calls) : Contracts :=
  feelite.Feelite.IntegerProjectionMapOrDischarged.complete
    ⟨c.position, c.multiply, c.first, CoreDivision.integer⟩

def Statement : Prop :=
  Calls →
    (feelite.Feelite.IntegerProjectionPremises.FirstPremise feelite.core.slice.Slice.first →
      ∀ span odd operation input,
        (RestatementView.WideReads ∨ RestatementView.IsNarrow input) →
        let x := value (RestatementView.stored input)
        let run := feelite.eval.builtin_scalar.parity span (if odd then .Odd else .Even) operation input
        (∀ k : ℤ, x = k → Even k → run = .ok (.Ok (!odd))) ∧
        (∀ k : ℤ, x = k → Odd k → run = .ok (.Ok odd)) ∧
        ((∀ k : ℤ, x ≠ k) → Issued run span operation (toStr "INVALID_ARGUMENT"))) ∧
    (∀ span operation num,
      (RestatementView.WideReads ∨ RestatementView.IsNarrow num) →
      let x := value (RestatementView.stored num)
      let run := feelite.eval.iteration_endpoint span operation num
      (∀ k : ℤ, x = k → |x| < 10 ^ 18 → ∃ n : I64, run = .ok (.Ok n) ∧ n.val = k) ∧
      (((∀ k : ℤ, x ≠ k) ∨ 10 ^ 18 ≤ |x|) →
        ∃ message, run = failed (feelite.eval.failure.subset_stop span operation message)))

theorem projections : Statement := by
  intro c
  have linked := contracts c
  refine ⟨?_, fun span operation num reads =>
    BoundaryEndpointProof.holds linked span operation num reads.symm⟩
  intro first span odd operation input reads
  cases odd with
  | false => exact BoundaryParityProof.holds linked first span .Even operation input reads.symm
  | true => exact BoundaryParityProof.holds linked first span .Odd operation input reads.symm

end
end Feelite.IntegerBoundary

#print axioms Feelite.IntegerBoundary.contracts
#print axioms Feelite.IntegerBoundary.projections
