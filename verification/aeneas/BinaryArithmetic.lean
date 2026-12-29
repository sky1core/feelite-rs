import PowerBinary

namespace Feelite.BinaryArithmetic

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open OperatorOperands (Join ordinary token compatible label wrap mismatch)
open BinaryExtract.eval (operate_binary)
open feelite.eval.numeric (arithmetic division_kind)
open feelite.number (WideSlots)
open PowerBinary (Packet)

def kind (s : Evaluation) : DivisionKind :=
  match s.division_mode with
  | .Div => .Exact
  | .DivRound => .HalfEven s.automatic_scale
  | .Floor => .Floor
  | .Ceil => .Ceil

theorem selection (s : Evaluation) :
    division_kind s.division_mode s.automatic_scale = .ok (kind s) := by
  unfold kind division_kind
  cases s.division_mode <;> rfl

theorem valid (s : Evaluation) (scale : s.automatic_scale.val ≤ 38) :
    KindValid (kind s) := by
  unfold kind
  cases s.division_mode <;> simp [KindValid, scale]

def selected (s : Evaluation) : Arithmetic → Prop
  | .Divide k => k = kind s
  | _ => True

def keep (s : Evaluation) (run : Result (Outcome Value)) : Result Packet := do
  let result ← run
  .ok (result, s)

private theorem mapped (v : Outcome Number) :
    core.result.Result.map BinaryExtract.P.Insts.CoreOpsFunctionFnOnceTupleNumberValue v
      BinaryExtract.value.Value.Number.constructor =
      .ok (match v with | .Ok n => .Ok (.Number n) | .Err f => .Err f) := by
  cases v <;>
    simp only [core.result.Result.map,
      BinaryExtract.P.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once,
      BinaryExtract.value.Value.Number.constructor, bind_tc_ok]

theorem numbers :
    ∀ (s : Evaluation) (span : Span) (op : Arithmetic) (a b : feelite.number.Number),
      selected s op →
      BinaryExtract.eval.operate_binary s span (token op) (.Number a) (.Number b) =
        (do
          let (r, slots) ← arithmetic s.wide_slots span op a b
          let result := match r with
            | .Ok n => core.result.Result.Ok (Value.Number n)
            | .Err e => .Err e
          .ok (result, { s with wide_slots := slots })) := by
  intro s span op a b choice
  have finish (run : Result (Outcome Number × WideSlots)) : (do
      let (r, slots) ← run
      let v ← core.result.Result.map BinaryExtract.P.Insts.CoreOpsFunctionFnOnceTupleNumberValue r
        BinaryExtract.value.Value.Number.constructor
      Result.ok (v, { s with wide_slots := slots })) = (do
      let (r, slots) ← run
      let result := match r with
        | .Ok n => core.result.Result.Ok (Value.Number n)
        | .Err e => .Err e
      .ok (result, { s with wide_slots := slots })) := by
    simp only [mapped, bind_tc_ok]
    congr 1
  cases op <;> simp only [selected] at choice
  all_goals
    subst_vars
    simp only [operate_binary, token, OperandCall.«syntax».ast.Op.text, selection,
      Std.bind_ok, Std.uncurry_apply_pair, ite_true]
    exact finish _

open OperatorOperands (isPlus)
open OperandCall.«syntax».ast (Op)

private theorem plus (op : Op) :
    BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq op .Plus = .ok (isPlus op) := by
  cases op <;>
    simp [BinaryExtract.«syntax».ast.Op.Insts.CoreCmpPartialEqOp.eq, read_discriminant,
      Op.read_discriminant, isPlus]

def Concatenation (op : Arithmetic) (a b : Value) : Prop :=
  op = .Plus ∧ ∃ x y, a = .String x ∧ b = .String y

private theorem after_check {α β : Type} {test : Result α} {v : α} {k : α → Result β} {z : Result β}
    (result : test = .ok v) (rest : k v = z) : Std.bind test k = z := by
  rw [result, Std.bind_ok, rest]

private theorem rejected (s : Evaluation) (span : Span) (op : Arithmetic) (a b : Value)
    (bad : compatible (token op) a b = false) :
    operate_binary s span (token op) a b = (do
      let e ← mismatch span (label op)
      .ok (.Err e, s)) := by
  obtain ⟨no, text⟩ := Bool.or_eq_false_iff.mp bad
  cases op <;> simp only [operate_binary, token, Op.text, selection, Std.bind_ok]
  all_goals
    refine after_check (v := (b, OperandCall.numericPair a b)) ?_ ?_
    · cases a <;> first | rfl | cases b <;> exact Std.bind_ok _ _
    apply after_check (v := (a, b, false))
    case rest =>
      simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]
      rfl
    simp only [no, Bool.false_eq_true, ite_false, plus, isPlus, Std.bind_ok, ite_true]
  simp only [token, isPlus, Bool.true_and] at text
  refine after_check (v := (b, OperandCall.textPair a b)) ?_ ?_
  · cases a <;> first | rfl | cases b <;> exact Std.bind_ok _ _
  simp only [Std.uncurry_apply_pair, text]

theorem dispatch :
    ∀ (s : Evaluation) (span : Span) (op : Arithmetic) (a b : Value),
      selected s op → ¬ Concatenation op a b → ∀ join : Join,
      BinaryExtract.eval.operate_binary s span (token op) a b =
        (do
          let text ← Op.text (token op)
          match compatible (token op) a b, a, b with
          | true, .Number a, .Number b =>
            let (out, slots) ← arithmetic s.wide_slots span op a b
            .ok ((match out with | .Ok n => .Ok (.Number n) | .Err e => .Err e),
              { s with wide_slots := slots })
          | true, .Null, _ => .ok (.Ok .Null, s)
          | true, _, .Null => .ok (.Ok .Null, s)
          | true, .String x, .String y =>
            if OperatorOperands.isPlus (token op) then
              let out ← join span x y
              .ok (out, s)
            else
              let e ← mismatch span text
              .ok (.Err e, s)
          | _, _, _ =>
            let e ← mismatch span text
            .ok (.Err e, s)) := by
  intro s span op a b choice plain join
  cases ok : compatible (token op) a b with
  | false =>
    rw [rejected _ _ _ _ _ ok, OperatorOperands.symbol, Std.bind_ok]
  | true =>
    rw [OperatorOperands.symbol, Std.bind_ok]
    rcases (OperatorOperands.compatible_iff _ _ _).mp ok with ⟨ha, hb⟩ | ⟨add, ha, hb⟩
    · rcases ha with rfl | ⟨x, rfl⟩ <;> rcases hb with rfl | ⟨y, rfl⟩
      case inr.inr =>
        exact numbers _ _ _ _ _ choice
      all_goals
        cases op <;> simp only [operate_binary, token, Op.text, selection,
          Std.bind_ok, Std.uncurry_apply_pair, ite_true]
    · have h : op = .Plus := by cases op <;> first | rfl | contradiction
      subst op
      rcases ha with rfl | ⟨x, rfl⟩ <;> rcases hb with rfl | ⟨y, rfl⟩
      case inr.inr => exact (plain ⟨rfl, x, y, rfl, rfl⟩).elim
      all_goals
        simp only [operate_binary, token, Op.text, plus, isPlus, Bool.false_eq_true,
          ite_false, Std.bind_ok, Std.uncurry_apply_pair, ite_true]

end Feelite.BinaryArithmetic

#print axioms Feelite.BinaryArithmetic.selection
#print axioms Feelite.BinaryArithmetic.valid
#print axioms Feelite.BinaryArithmetic.numbers
#print axioms Feelite.BinaryArithmetic.dispatch
