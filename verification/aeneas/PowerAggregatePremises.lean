import RoundedPowerWriterTrim
import RoundedPowerStageScale
import AggregateDigitStreamSpec

namespace Feelite.PowerAggregatePremises

open Aeneas Aeneas.Std Result
open DivisionCorePremises (rPositionModel mapOrModel)
open private rightmost from RoundedPowerWriterTrim
open private writeFirst from RoundedPowerStageScale

theorem rPositionModel_rightmost (s : Slice U64) :
    ∃ next, rPositionModel ⟨s, 0⟩ = .ok (rightmost s, next) := by
  obtain ⟨i, next, run, hit, _⟩ := Feelite.SliceSearch.walk (· != 0#u64)
    Feelite.SliceSearch.val_zero_iff_bne_false Feelite.SliceSearch.nonzeroFromBack_walks s
  exact ⟨next, by rw [← RoundedPowerWriterTrim.position s hit]; exact run⟩

def writerMapOr : RoundedPowerWriterTrim.MapOrFn := fun inst o default captures =>
  match o with
  | none => .ok default
  | some index => inst.call_once captures index

private abbrev indexPlusOne :=
  PowerWriter.feelite_decnum.payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize

def sharedMapOr (index : Option Usize) : Result Usize :=
  writerMapOr indexPlusOne index 0#usize ()

theorem sharedMapOr_is_index_plus_one (index : Option Usize) :
    sharedMapOr index = mapOrModel index := by
  cases index <;> rfl

def sharedFirst (s : Slice U64) : Result (Option U64 × (Option U64 → Slice U64)) :=
  .ok (s.val.head?, writeFirst s)

theorem sharedFirst_preserves_tail (s : Slice U64) (x : U64) (xs : List U64)
    (hs : s.val = x :: xs) :
    sharedFirst s = .ok (some x, writeFirst s) ∧
      ∀ y : U64, (writeFirst s (some y)).val = y :: xs := by
  refine ⟨by simp only [sharedFirst, hs, List.head?_cons], ?_⟩
  intro y
  change (s.setAtNat 0 y).val = y :: xs
  simp [Slice.setAtNat, hs]

theorem common_power_aggregate_models :
    ∃ d : SumDecimalAlignmentSpec.Dependencies,
      d.rPosition = rPositionModel ∧ d.mapOr = sharedMapOr ∧
      SumDecimalAlignmentSpec.ContractsFor d ∧
      RoundedPowerWriterTrim.StdContractsFor d.rPosition writerMapOr ∧
      AggregateDigitStreamSpec.MulAdd d.mul ∧
      RoundedPowerStageScale.ScaleContractsFor d.mul d.first ∧
      RoundedPowerStageOrder.ScaleMulFor d.mul ∧
      RoundedPowerStageOrder.FirstMutEmptyFor d.first := by
  obtain ⟨model, hm, _⟩ := DivisionCorePremises.premisesJointlySatisfiable
  let d : SumDecimalAlignmentSpec.Dependencies := ⟨rPositionModel, sharedMapOr, model.carryingMulAdd, sharedFirst⟩
  have align : SumDecimalAlignmentSpec.ContractsFor d := by
    refine ⟨fun _ _ _ rest h => ⟨rest, h⟩, ⟨rfl, fun _ _ => rfl⟩, hm.carryingMulAdd, ?_⟩
    intro s x xs hs
    exact ⟨writeFirst s, sharedFirst_preserves_tail s x xs hs⟩
  refine ⟨d, rfl, rfl, align, ⟨rPositionModel_rightmost, fun _ _ _ _ => rfl⟩,
    align.mul, ⟨align.mul, align.first⟩, align.mul, ?_⟩
  intro s _
  exact ⟨_, rfl, by split <;> intros <;> rfl⟩

end Feelite.PowerAggregatePremises

#print axioms Feelite.PowerAggregatePremises.rPositionModel_rightmost
#print axioms Feelite.PowerAggregatePremises.sharedMapOr_is_index_plus_one
#print axioms Feelite.PowerAggregatePremises.sharedFirst_preserves_tail
#print axioms Feelite.PowerAggregatePremises.common_power_aggregate_models
