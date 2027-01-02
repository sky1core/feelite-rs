import BinaryCalls
import PowerNullDispatch

namespace Feelite.PowerBinary

open Aeneas Aeneas.Std
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open OperatorOperands (compatible inject mismatch)
open BinaryExtract.eval (operate_binary operate_binary_loop)

abbrev Packet := Outcome Value × Evaluation

noncomputable def prepared (s : Evaluation) (span : Span) (x y : Option Number) :
    Result Packet := do
  let (request, slots) ← feelite.eval.numeric.prepare_power s.wide_slots span x y s.automatic_scale
  match request with
  | .Err f => .ok (.Err f, {s with wide_slots := slots})
  | .Ok (.Ready n) => .ok (.Ok (inject n), {s with wide_slots := slots})
  | .Ok (.Certify operands) =>
    operate_binary_loop s.input slots s.context s.callbacks
      s.automatic_scale s.division_mode s.operations s.memory_remaining s.warnings span (toStr "**") operands
      feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL

theorem dispatch :
    ∀ (s : Evaluation) span a b,
    let run := operate_binary s span .Power a b
    run =
      (if compatible .Power a b then do
        let x ← Value.as_number a
        let y ← Value.as_number b
        prepared s span x y
      else do
        let f ← mismatch span (toStr "**")
        .ok (.Err f, s)) := by
  intro s span a b
  have different : BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq .Power .Plus =
      .ok false := by
    simp [BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq, read_discriminant,
      OperandCall.«syntax».ast.Op.read_discriminant]
  cases a <;> cases b
  all_goals
    simp only [operate_binary, OperandCall.syntax.ast.Op.text, compatible, OperandCall.numericPair,
      OperatorOperands.isPlus, Bool.true_or, Bool.false_or, Bool.false_and, Bool.false_eq_true,
      different, ite_false, ite_true, Std.bind_ok, Std.uncurry_apply_pair,
      Value.as_number, prepared]
    try rfl
  all_goals
    apply congrArg
    funext r
    rcases r with ⟨((_ | n) | o) | h, slots⟩ <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok, Std.uncurry_apply_pair, inject]

end Feelite.PowerBinary

#print axioms Feelite.PowerBinary.dispatch
