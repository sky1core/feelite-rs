import RestatementView
import EqualityDispatch
import CoreWorld.NumberComparison

namespace Feelite.EqualityBoundary

open Aeneas Aeneas.Std
open BoundarySpec (Number Span)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (operate_binary)
open EqualityExtract.eval.builtin_collection_equal
  (Pending check_operands compare_expression scalar_order)
open EqualityDispatch (Test label token answer)
open feelite.Feelite
open feelite.Feelite.NumberMagnitude (Contracts)
open RestatementView

noncomputable section

def Tags : Prop :=
  ∀ a b : Value, (do
    let x ← EqualityExtract.core.mem.discriminant a
    let y ← EqualityExtract.core.mem.discriminant b
    EqualityExtract.core.mem.Discriminant.Insts.CoreCmpPartialEqDiscriminant.eq x y) =
      Result.ok (decide (a.ctorIdx = b.ctorIdx))

def EmptyPending : Prop :=
  EqualityExtract.alloc.vec.Vec.clear alloc.alloc.Global (alloc.vec.Vec.new Pending) =
    .ok (alloc.vec.Vec.new Pending) ∧
  ∃ back, EqualityExtract.core.slice.Slice.last_mut
    (alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Pending)).1 = .ok (none, back)

def operator : Test → ExactComparisonSpec.Operator
  | .equal => .eq
  | .different => .ne

private theorem same (kind : EqualityExtract.value.ValueKind) :
    core.cmp.PartialEq.ne.trait_default
      EqualityExtract.value.ValueKind.Insts.CoreCmpPartialEqValueKind kind kind = .ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    EqualityExtract.value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq, bind_tc_ok]

private theorem frame (empty : EmptyPending) :
    ∃ slice restore back, alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Pending) = (slice, restore) ∧
      EqualityExtract.core.slice.Slice.last_mut slice = .ok (none, back) := by
  obtain ⟨back, last⟩ := empty.2
  generalize alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Pending) = p at last
  rcases p with ⟨slice, restore⟩
  exact ⟨slice, restore, back, rfl, last⟩

private theorem numeric (empty : EmptyPending) (s : Span) (op : Str) (x y : Number)
    (o : Ordering) (scalar : scalar_order (.Number x) (.Number y) = .ok (some o)) :
    compare_expression s op (.Number x, .Number y) = .ok (.Ok (decide (o = .eq))) := by
  obtain ⟨slice, restore, back, deref, last⟩ := frame empty
  simp only [compare_expression, EqualityExtract.eval.builtin_collection_equal.compare,
    Std.bind_ok, empty.1, EqualityExtract.value.Value.kind, same,
    Bool.false_eq_true, ite_false, scalar, lift, deref, last, Std.uncurry_apply_pair]
  cases o <;> simp [core.result.Result.map,
      compare_expression.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionOrderingBool.call_once, bind_tc_ok]

private theorem nulls (empty : EmptyPending) (s : Span) (op : Str) (v : Value) :
    compare_expression s op (.Null, v) = .ok (.Ok (decide (v.ctorIdx = Value.Null.ctorIdx))) ∧
    compare_expression s op (v, .Null) = .ok (.Ok (decide (v.ctorIdx = Value.Null.ctorIdx))) := by
  obtain ⟨slice, restore, back, deref, last⟩ := frame empty
  have lt (n : ℕ) (h : 0 < n) : compare 0 n = .lt := Nat.compare_eq_lt.mpr h
  have gt (n : ℕ) (h : 0 < n) : compare n 0 = .gt := Nat.compare_eq_gt.mpr h
  cases v <;> constructor <;>
    simp only [compare_expression, EqualityExtract.eval.builtin_collection_equal.compare,
      Std.bind_ok, empty.1, EqualityExtract.value.Value.kind, same, Bool.false_eq_true, ite_false,
      scalar_order, lift, deref, last, Std.uncurry_apply_pair]
  all_goals
    simp [core.result.Result.map,
      compare_expression.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionOrderingBool.call_once,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      EqualityExtract.value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq,
      read_discriminant, EqualityExtract.value.ValueKind.read_discriminant, bind_tc_ok]
  all_goals
    simp (disch := decide) only [lt, gt, Std.bind_ok, Std.bind_tc_eq]
    rfl

private theorem zero (i : I8) (a b : ℤ) (h : i.val = Int.sign (a - b)) :
    (core.cmp.impls.OrdI8.cmp i 0#i8 = .eq) ↔ a = b := by
  change (compare i.val (0 : ℤ) = .eq) ↔ _
  rw [_root_.Std.LawfulEqOrd.compare_eq_iff_eq, h]
  exact ⟨fun e => sub_eq_zero.mp (Int.eq_zero_of_sign_eq_zero e),
    fun e => by rw [e, sub_self]; rfl⟩

def exactEqual (x y : Number) : Bool :=
  decide (RestatementView.value (stored x).1 = RestatementView.value (stored y).1)

def Checks.comparison : Prop :=
  EmptyPending → Contracts → ∀ (span : Span) (op : Str) (x y : Number),
    (WideReads ∨ IsNarrow x ∧ IsNarrow y) →
    compare_expression span op (.Number x, .Number y) =
      .ok (.Ok (exactEqual x y))

open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open feelite.Feelite.NumberCompareTarget (numeratorAt)

private theorem scale (a : FixedExactDecimal) (e : ℤ) (le : e ≤ a.exponent.val) :
    RestatementView.value a = (numeratorAt e a : ℚ) * 10 ^ e := by
  unfold RestatementView.value numeratorAt
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr le),
    mul_assoc (ite _ _ _) ((10 : ℚ) ^ (a.exponent.val - e)) (10 ^ e),
    ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), sub_add_cancel]
  change _ = (if a.negative then -(RestatementView.coefficientValue a : ℚ)
              else (RestatementView.coefficientValue a : ℚ)) * _
  cases a.negative <;> simp

theorem comparison : Checks.comparison := by
  intro empty h span op x y reads
  have access : ¬ (OrderRestatementView.IsNarrow x ∧ OrderRestatementView.IsNarrow y) →
      OrderRestatementView.WideReads := by
    intro wide
    exact reads.elim id (fun narrow => (wide narrow).elim)
  obtain ⟨i, run, expected⟩ := NumberComparison.number_compare_correct h x y access
  have order : scalar_order (.Number x) (.Number y) =
      .ok (some (core.cmp.impls.OrdI8.cmp i 0#i8)) := by
    simp only [scalar_order, run, lift, Std.bind_ok]
  rw [numeric empty span op x y _ order]
  dsimp only [NumberCompareTarget.expectedSign] at expected
  simp only [exactEqual, zero i _ _ expected]
  let q := min (stored x).1.exponent.val (stored y).1.exponent.val
  congr 2
  change decide (numeratorAt q (stored x).1 = numeratorAt q (stored y).1) =
    decide (RestatementView.value (stored x).1 = RestatementView.value (stored y).1)
  rw [scale (stored x).1 q (min_le_left ..), scale (stored y).1 q (min_le_right ..)]
  have scale_ne : (10 : ℚ) ^ q ≠ 0 := zpow_ne_zero _ (by norm_num)
  simp only [mul_left_inj' scale_ne, Int.cast_inj]

def Checks.numbers : Prop :=
  Tags → EmptyPending → Contracts →
  ∀ (s : Evaluation) (span : Span) (t : Test) (x y : Number),
    (WideReads ∨ IsNarrow x ∧ IsNarrow y) →
    operate_binary s span (token t) (.Number x) (.Number y) =
      .ok (.Ok (.Boolean (answer t (exactEqual x y))), s)


def Checks.withNull : Prop :=
  EmptyPending → ∀ (s : Evaluation) (span : Span) (t : Test) (v : Value),
    let out := Value.Boolean (answer t (decide (v.ctorIdx = Value.Null.ctorIdx)))
    operate_binary s span (token t) .Null v = .ok (.Ok out, s) ∧
    operate_binary s span (token t) v .Null = .ok (.Ok out, s)


def Checks.mismatch : Prop :=
  Tags → ∀ (s : Evaluation) (span : Span) (t : Test) (a b : Value),
    a ≠ .Null → b ≠ .Null → a.ctorIdx ≠ b.ctorIdx →
    operate_binary s span (token t) a b = (do
      let failure ← OperandCall.eval.failure.type_error span (label t)
        (toStr "these operand types do not share an equality domain")
      .ok (.Err failure, s))

private theorem nonnull (tags : Tags) (s : Span) (op : Str) (a b : Value)
    (ha : a ≠ .Null) (hb : b ≠ .Null) :
    check_operands s op a b =
      if a.ctorIdx = b.ctorIdx then .ok (.Ok ()) else (do
        let e ← OperandCall.eval.failure.type_error s op
          (toStr "these operand types do not share an equality domain")
        .ok (.Err e)) := by
  have tagged := congrArg (fun checked => checked >>= fun same =>
    if same then Result.ok (core.result.Result.Ok ()) else (do
      let e ← OperandCall.eval.failure.type_error s op
        (toStr "these operand types do not share an equality domain")
      Result.ok (core.result.Result.Err e))) (tags a b)
  simp only [Std.bind_tc_eq, Std.bind_assoc, bind_ok, decide_eq_true_eq] at tagged
  cases a <;> cases b <;> try contradiction
  all_goals
    simp only [check_operands, Std.bind_ok, Bool.false_eq_true, ite_false]
    exact tagged

theorem numbers : Checks.numbers := by
  intro tags empty h s span t x y reads
  have valid := nonnull tags span (label t) (.Number x) (.Number y) (by simp) (by simp)
  rw [ite_eq_left (by rfl)] at valid
  exact EqualityDispatch.returned _ _ _ _ _ _
    (.inr (.inr ⟨x, y, rfl, rfl⟩)) valid (comparison empty h span (label t) x y reads)

theorem withNull : Checks.withNull := by
  intro empty s span t v
  obtain ⟨left, right⟩ := nulls empty span (label t) v
  refine ⟨EqualityDispatch.returned _ _ _ _ _ _ (.inl rfl) ?_ left,
    EqualityDispatch.returned _ _ _ _ _ _ (.inr (.inl rfl)) ?_ right⟩
  all_goals
    cases v <;> simp only [BinaryExtract.eval.builtin_collection_equal.check_operands,
      check_operands, Std.bind_ok, Bool.false_eq_true, ite_false, ite_true]

theorem mismatch : Checks.mismatch := by
  intro tags s span t a b ha hb diff
  have valid := nonnull tags span (label t) a b ha hb
  rw [ite_eq_right diff] at valid
  cases t <;> simp only [label] at valid <;>
    simp only [operate_binary, token, OperandCall.«syntax».ast.Op.text, label,
      BinaryExtract.eval.builtin_collection_equal.check_operands, Std.bind_ok, valid,
      Std.bind_tc_eq, Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end
end Feelite.EqualityBoundary

#print axioms Feelite.EqualityBoundary.comparison
#print axioms Feelite.EqualityBoundary.numbers
#print axioms Feelite.EqualityBoundary.withNull
#print axioms Feelite.EqualityBoundary.mismatch
