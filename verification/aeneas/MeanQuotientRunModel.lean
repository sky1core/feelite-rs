import MeanQuotientRunProof
import TranscendentalIntervalKernelModel
import SquareRootResultStoragePremises
import AggregateDigitStreamAppend

namespace Feelite.MeanQuotientRunModel

open Aeneas Aeneas.Std Result
open DivisionCorePremises (rPositionModel mapOrModel)
open MeanQuotientRunSpec

private abbrev NonZeroWord := { x : U64 // x.val ≠ 0 }

private def newModel (x : U64) : Result (Option NonZeroWord) :=
  if nonzero : x.val ≠ 0 then .ok (some ⟨x, nonzero⟩) else .ok none

private theorem nonzero_satisfies :
    NonZeroFor (N := NonZeroWord) (fun n => .ok n.1) newModel where
  positive n := ⟨n.1, rfl, n.2⟩
  wrap x nonzero := ⟨⟨x, nonzero⟩, by simp [newModel, nonzero], rfl⟩

private theorem takeFits (v : Buffer) (n : Usize) : (v.val.take n.val).length ≤ Usize.max :=
  Nat.le_trans (List.length_take_le ..) (by scalar_tac)

private theorem buffer_satisfies :
    BufferFor (fun v _ => .ok v)
      (fun v n => .ok ⟨Slice.from (v.val.take n.val) (takeFits v n)⟩)
      (fun s => .ok s.val.head?) where
  reserve _ _ _ := rfl
  truncate _ _ := ⟨_, rfl, Slice.from_val _ _⟩
  first _ := rfl

theorem satisfiable : Satisfiable := by
  unfold Satisfiable
  obtain ⟨base, baseContracts⟩ := SquareRootResultStorage.satisfiable
  obtain ⟨multiply, multiplyContract⟩ := AggregateDigitStream.satisfiable
  obtain ⟨_, _, _, _, _, _, divideWords, _, _, _, _, _, _, _, model⟩ := TranscendentalIntervalKernelModel.satisfiable
  refine ⟨base, divideWords, multiply, NonZeroWord, _, _, _, _, _,
    fun o => .ok (decide (o = .gt)), fun o => .ok (decide (o = .eq)), baseContracts, ?_,
    multiplyContract, nonzero_satisfies, buffer_satisfies,
    ⟨fun _ => rfl, fun _ => rfl, model.divideWord⟩⟩
  refine ⟨baseContracts.rPosition, baseContracts.mapOr, ?_⟩
  rintro words divisor _ ⟨k, _, _, power⟩
  exact model.divideWord words divisor (by rw [power]; positivity)

#print axioms MeanQuotientRun.statement
#print axioms satisfiable

end Feelite.MeanQuotientRunModel
