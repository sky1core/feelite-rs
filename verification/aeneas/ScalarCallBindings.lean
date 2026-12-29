import ScalarCallDispatch
import BoundarySpec
import ScalarDivision

namespace Feelite.ScalarFrames

open Aeneas Aeneas.Std BoundarySpec
open OutcomeCall.«syntax».names (Builtin ScalarBuiltin)
open OperandCall.value (Value)
open StackExtract.eval.builtin_binding (IntegerSlots)
open ScalarExtract.eval.builtin_scalar (evaluate)
open ScalarPair (Call builtin)
open feelite.number (WideSlots)

noncomputable section

structure Positional : Prop where
  transpose : StackExtract.core.option.OptionResult.transpose
    (T := Option I64) (E := Failure) none = .ok (.Ok none)

def function (f : Call) : Builtin := .Regular (.Scalar (builtin f))

theorem slots (lib : Positional) (span : Span) (f : ScalarBuiltin) (op : Str) (xs : Slice Value) :
    IntegerSlots.bind span (.Scalar f) op xs = .ok (.Ok ⟨none, none⟩) := by
  simp only [IntegerSlots.bind, Std.bind_ok, core.option.Option.map,
      IntegerSlots.bind.closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call,
      core.result.Result.Insts.CoreOpsTry.branch, lib.transpose, Std.uncurry_apply_pair]

def Prepared (slots : WideSlots) (s : feelite.feelite_decnum.DecimalScale) (span : Span)
    (fn : ScalarBuiltin) (op : Str) (xs : Slice Value) (reply : Outcome Value) : Prop :=
  ∃ projection, IntegerSlots.bind span (.Scalar fn) op xs = .ok projection ∧
    match projection with
    | .Err failure => reply = .Err failure
    | .Ok _ => ∃ next, evaluate slots s fn op xs span = .ok (reply, next)

end
end Feelite.ScalarFrames
