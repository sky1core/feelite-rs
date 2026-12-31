import SumArguments

namespace Feelite.ExtremaArguments

open Aeneas Aeneas.Std
open BoundarySpec (Span Outcome)
open PowerDiagnostics (Text)
open OperandCall.value (Value)
open OutcomeCall.«syntax».names (Extremum)
open StackExtract.value (Kinds)
open StackExtract.eval (BuiltinArguments)
open StackExtract.eval.builtin_aggregate (BoundAggregate inputs)
open SumArguments (Backing within mask refusal elements called refused)

open private of fits from SumArguments

noncomputable section

def rest (xs : Slice Value) : Slice Value :=
  Slice.from xs.val.tail (by have := xs.property; simp; omega)

def Split : Prop :=
  ∀ xs : Slice Value, StackExtract.core.slice.Slice.split_first xs = .ok (xs.val.head?.map (·, rest xs))

def request (direction : Extremum) (span : Span) (op : Str) (args : BuiltinArguments) : Outcome (Option BoundAggregate) :=
  match elements .Comparable span op args with
  | .Err e => .Err e
  | .Ok none => .Ok none
  | .Ok (some (xs, known)) =>
    let refused := refusal .Comparable span op args known
    match xs.val.head? with
    | none => .Ok (some .EmptyExtremum)
    | some (.Number n) => if within 4#u8 known then .Ok (some (.NumberExtremum direction n (rest xs))) else refused
    | some (.String t) => if within 8#u8 known then .Ok (some (.StringExtremum direction t (rest xs))) else refused
    | some _ => refused

def Checks.binding : Prop :=
  Text → Backing → Split → ∀ (direction : Extremum) (span : Span) (op : Str) (args : BuiltinArguments),
    inputs (.Extremum direction) span args op = .ok (request direction span op args)

theorem binding : Checks.binding := by
  intro text access split direction span op args
  unfold Split at split
  simp only [inputs, Std.bind_ok, called text access, request]
  cases elements .Comparable span op args with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok found =>
    cases found with
    | none => simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    | some found =>
      obtain ⟨xs, known⟩ := found
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair, split]
      cases xs.val.head? with
      | none => rfl
      | some v =>
        cases v <;>
          simp only [Option.map, Std.uncurry_apply_pair, Std.bind_ok,
            inputs.closure.Insts.CoreOpsFunctionFnTupleValueKindBool.call, of, mask, fits,
            refused text access]
        · cases within 8#u8 known <;> rfl
        · cases within 4#u8 known <;> rfl

end
end Feelite.ExtremaArguments
