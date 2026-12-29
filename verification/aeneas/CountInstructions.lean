import BuiltinCallInstruction
import CallRegisters

namespace Feelite.CountInstructions

open Aeneas Aeneas.Std
open OperandCall.value (Collection Value)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearCountExtract.eval.source_eval (argument_kinds argument_kinds_loop)
open LinearCountExtract.eval.state (StepBudget)
open CallInstructions (oneArgument)

set_option allowUnsafeReducibility true in
attribute [local reducible] OperandCall.value.Kinds

noncomputable section

private theorem list_bit :
    LinearCountExtract.value.Kinds.of .List = .ok 16#u8 := by
  have tag : read_discriminant LinearCountExtract.value.ValueKind.List = 4#isize := rfl
  have cast : IScalar.hcast .U8 4#isize = 4#u8 := by
    apply UScalar.eq_of_val_eq
    rw [IScalar.hcast_val_eq]
    scalar_tac
  obtain ⟨value, run, _, bits⟩ := NumberInputs.checked (U8.ShiftLeft_spec 1#u8 4#u8 (by decide))
  simp only [LinearCountExtract.value.Kinds.of, tag, lift, cast, Std.bind_ok, run]
  exact congrArg Result.ok ((U8.eq_equiv_bv_eq _ _).mpr (bits.trans rfl))

private theorem join_empty :
    LinearCountExtract.value.Kinds.union 0#u8 16#u8 = .ok 16#u8 := by
  simp only [LinearCountExtract.value.Kinds.union, lift, Std.bind_ok]
  congr 1

theorem list_kind (items : Collection Value) :
    argument_kinds (oneArgument (.List items)) = .ok 16#u8 := by
  simp only [argument_kinds, LinearCountExtract.value.Kinds.EMPTY,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  erw [argument_kinds_loop.eq_def]
  have nextItem : core.slice.iter.IteratorSliceIter.next ⟨oneArgument (.List items), 0⟩ =
      .ok (some (.List items), ⟨oneArgument (.List items), 1⟩) := rfl
  simp only [nextItem, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [LinearCountExtract.value.Value.kind, list_bit, join_empty, Std.bind_ok]
  erw [argument_kinds_loop.eq_def]
  have exhausted : core.slice.iter.IteratorSliceIter.next ⟨oneArgument (.List items), 1⟩ =
      .ok (none, ⟨oneArgument (.List items), 1⟩) := rfl
  simp only [exhausted, Std.bind_ok, Std.uncurry_apply_pair]

theorem debit (n left : Usize) (count : left.val + 1 = n.val) :
    Usize.checked_sub n 1#usize = some left := by
  have sound := Usize.checked_sub_bv_spec n 1#usize
  cases used : Usize.checked_sub n 1#usize with
  | none => rw [used] at sound; exfalso; scalar_tac
  | some actual =>
    rw [used] at sound
    congr 1
    apply UScalar.eq_of_val_eq
    have value := sound.2.1
    scalar_tac

theorem call_admitted {poll : Poll} {ctx : EvaluationContext} {budget next : StepBudget}
    (active : poll ctx = .ok false) (remaining : next.remaining.val + 1 = budget.remaining.val) :
    StepBudget.spend_step.observed poll budget ctx = .ok (.Ok (), next) := by
  cases next
  simp only [StepBudget.spend_step.observed, active, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
    debit _ _ remaining, lift]

theorem call_cancelled {poll : Poll} {ctx : EvaluationContext} {budget : StepBudget}
    (stop : poll ctx = .ok true) :
    StepBudget.spend_step.observed poll budget ctx = .ok (.Err .Cancelled, budget) := by
  simp only [StepBudget.spend_step.observed, stop, Std.bind_ok, ↓reduceIte]

end
end Feelite.CountInstructions
