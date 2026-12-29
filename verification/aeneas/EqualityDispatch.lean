import BinaryCalls
import BoundarySpec

namespace Feelite.EqualityDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Number Span Failure Outcome)
open OperandCall.value (Value)
open OperandCall.«syntax».ast (Op)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (operate_binary)
open BinaryExtract.eval.builtin_collection_equal (check_operands compare_expression)

noncomputable section

inductive Test where
  | equal
  | different

def token : Test → Op
  | .equal => .Eq
  | .different => .Ne

def label : Test → Str
  | .equal => toStr "="
  | .different => toStr "!="

def answer : Test → Bool → Bool
  | .equal, b => b
  | .different, b => !b

def Direct (a b : Value) : Prop :=
  a = .Null ∨ b = .Null ∨ ∃ x y : Number, a = .Number x ∧ b = .Number y

def lift (t : Test) : Outcome Bool → Outcome Value
  | .Ok b => .Ok (.Boolean (answer t b))
  | .Err f => .Err f

def Checks.rejected : Prop :=
  ∀ (s : Evaluation) (span : Span) (t : Test) (a b : Value) (f : Failure),
    check_operands span (label t) a b = .ok (.Err f) →
    operate_binary s span (token t) a b = .ok (.Err f, s)

def Checks.dispatch : Prop :=
  ∀ (s : Evaluation) (span : Span) (t : Test) (a b : Value), Direct a b →
    operate_binary s span (token t) a b = (do
      let valid ← check_operands span (label t) a b
      match valid with
      | .Err f => .ok (.Err f, s)
      | .Ok _ =>
        let r ← compare_expression span (label t) (a, b)
        .ok (lift t r, s))

def Checks.returned : Prop :=
  ∀ (s : Evaluation) (span : Span) (t : Test) (a b : Value) (result : Bool), Direct a b →
    check_operands span (label t) a b = .ok (.Ok ()) →
    compare_expression span (label t) (a, b) = .ok (.Ok result) →
    operate_binary s span (token t) a b = .ok (.Ok (.Boolean (answer t result)), s)

def Checks.failed : Prop :=
  ∀ (s : Evaluation) (span : Span) (t : Test) (a b : Value) (f : Failure), Direct a b →
    check_operands span (label t) a b = .ok (.Ok ()) →
    compare_expression span (label t) (a, b) = .ok (.Err f) →
    operate_binary s span (token t) a b = .ok (.Err f, s)

private theorem mapped (t : Test) (r : Outcome Bool) :
    core.result.Result.map operate_binary.closure.Insts.CoreOpsFunctionFnOnceTupleBoolValue
      r (token t) = .ok (lift t r) := by
  cases t <;> cases r <;>
    simp [token, core.result.Result.map,
      operate_binary.closure.Insts.CoreOpsFunctionFnOnceTupleBoolValue.call_once,
      BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq, read_discriminant,
      Op.read_discriminant, lift, answer, bind_tc_ok]

theorem rejected : Checks.rejected := by
  intro s span t a b f bad
  cases t <;> simp only [label] at bad <;>
    simp only [operate_binary, token, Op.text, Std.bind_ok, bad,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

theorem dispatch : Checks.dispatch := by
  intro s span t a b direct
  have map := mapped t
  cases t
  all_goals
    simp only [token] at map
    simp only [operate_binary, Op.text, token, label, Std.bind_ok]
    congr 1
    funext valid
    cases valid with
    | Err f =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]
    | Ok _ =>
      rcases direct with rfl | rfl | ⟨x, y, rfl, rfl⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair,
          Bool.false_eq_true, ite_false, map]
      · cases a <;>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair,
            Bool.false_eq_true, ite_false, map]
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair,
          Bool.false_eq_true, ite_false, map]

theorem returned : Checks.returned := by
  intro s span t a b result direct valid eq
  rw [dispatch s span t a b direct]
  simp only [valid, Std.bind_ok, eq, lift]

theorem failed : Checks.failed := by
  intro s span t a b f direct valid err
  rw [dispatch s span t a b direct]
  simp only [valid, Std.bind_ok, err, lift]

end
end Feelite.EqualityDispatch

#print axioms Feelite.EqualityDispatch.rejected
#print axioms Feelite.EqualityDispatch.dispatch
#print axioms Feelite.EqualityDispatch.returned
#print axioms Feelite.EqualityDispatch.failed
