import NumericDispatch
import RestatementView

namespace Feelite.NumericDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Number Span)
open OperandCall.value (Value)
open OperandCall.«syntax».ast (Op)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (Ordered OrderedComparison operate_binary eval_ordering)
open feelite.Feelite
open feelite.Feelite.NumberMagnitude (Contracts)
open RestatementView (stored IsNarrow WideReads)

noncomputable section

def comparesStored (o : feelite.Feelite.ExactComparisonSpec.Operator) (a b : Number) : Bool :=
  let x := (stored a).1
  let y := (stored b).1
  let quantum := min x.exponent.val y.exponent.val
  let x' := feelite.Feelite.NumberCompareTarget.numeratorAt quantum x
  let y' := feelite.Feelite.NumberCompareTarget.numeratorAt quantum y
  match o with
  | .lt => decide (x' < y')
  | .le => decide (x' ≤ y')
  | .gt => decide (x' > y')
  | .ge => decide (x' ≥ y')
  | .eq => decide (x' = y')
  | .ne => decide (x' ≠ y')


private theorem decoded (o : Ordering) :
    BinaryExtract.core.cmp.Ordering.is_le o = Result.ok (decide (o ≠ .gt)) ∧
    BinaryExtract.core.cmp.Ordering.is_ge o = Result.ok (decide (o ≠ .lt)) ∧
    BinaryExtract.core.cmp.Ordering.is_lt o = Result.ok (decide (o = .lt)) ∧
    BinaryExtract.core.cmp.Ordering.is_gt o = Result.ok (decide (o = .gt)) := by
  cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sign (i : I8) (x y : ℤ) (exactSign : i.val = Int.sign (x - y)) :
    core.cmp.impls.OrdI8.cmp i 0#i8 = compare x y := by
  change compare i.val (0 : ℤ) = compare x y
  rw [exactSign]
  rcases lt_trichotomy x y with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg (sub_neg.mpr h), compare_lt_iff_lt.mpr h]
    rfl
  · subst y
    simp
  · rw [Int.sign_eq_one_of_pos (sub_pos.mpr h), compare_gt_iff_gt.mpr h]
    rfl

theorem compare_of_sign (o : OrderedComparison) (a b : Number) (i : I8)
    (run : feelite.number.Number.compare a b = .ok i)
    (expected : i.val = NumberCompareTarget.expectedSign (stored a).1 (stored b).1) :
    Ordered.compare (.Number a b) o =
      Result.ok (.Boolean (comparesStored (op o) a b)) := by
  dsimp only [NumberCompareTarget.expectedSign] at expected
  simp only [Ordered.compare, run, lift, Std.bind_ok]
  rw [sign i _ _ expected]
  cases o <;> simp only [Std.bind_ok, (decoded _).1, (decoded _).2.1,
    (decoded _).2.2.1, (decoded _).2.2.2, op, comparesStored, Int.compare_eq_lt,
    Int.compare_eq_gt, ne_eq, not_lt]

theorem compared (h : Contracts) (o : OrderedComparison) (a b : Number) :
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    Ordered.compare (.Number a b) o =
      Result.ok (.Boolean (comparesStored (op o) a b)) := by
  intro reads
  obtain ⟨i, run, expected⟩ := NumberComparison.number_compare_correct h a b
    (fun wide => reads.resolve_left wide)
  exact compare_of_sign o a b i run expected

def Checks.numbers : Prop :=
  Contracts → ∀ (s : Evaluation) (span : Span) (o : OrderedComparison) (a b : Number),
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    operate_binary s span (token o) (.Number a) (.Number b) =
      .ok (.Ok (.Boolean (comparesStored (op o) a b)), s)

theorem numbers : Checks.numbers := by
  intro h s span o a b reads
  rw [dispatch]
  have pair (tag : Str) :
      Ordered.new span tag (.Number a) (.Number b) = Result.ok (.Ok (.Number a b)) := rfl
  cases o <;> simp only [eval_ordering, Op.text, Std.bind_ok, pair,
    core.result.Result.Insts.CoreOpsTry.branch, compared h _ _ _ reads]

end
end Feelite.NumericDispatch
