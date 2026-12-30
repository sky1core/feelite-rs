import ArithmeticWitness
import ArithmeticRun
import AtomCalls

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open OutcomeCall.syntax.ast (Expr)
open ExactOperators.Checks (symbol)
open AtomExtract.compile_options (MAX_SOURCE_BYTES)
open LinearArithmeticExtract.eval.state (MAX_STEPS)

noncomputable section

theorem unique {e : Expr} {ka kb : ℕ} {la lb : Str} {x y : Expected}
    (a : Calculation e ka la x) (b : Calculation e kb lb y) : ka = kb ∧ la = lb ∧ x = y := by
  induction a generalizing kb lb y with
  | number kind =>
    cases b with
    | number kind' => cases kind.symm.trans kind'; exact ⟨rfl, rfl, rfl⟩
    | sign kind' | apply kind' => cases kind.symm.trans kind'
  | sign kind _ ih =>
    cases b with
    | number kind' | apply kind' => cases kind.symm.trans kind'
    | sign kind' child =>
      cases kind.symm.trans kind'
      obtain ⟨rfl, _, rfl⟩ := ih child
      exact ⟨rfl, rfl, rfl⟩
  | @apply _ _ _ o _ _ _ _ _ _ kind _ _ ihl ihr =>
    cases b with
    | number kind' | sign kind' => cases kind.symm.trans kind'
    | @apply _ _ _ p _ _ _ _ _ _ kind' left right =>
      have injective : Function.Injective symbol := by
        intro a b h
        cases a <;> cases b <;> first | rfl | cases h
      obtain ⟨same, rfl, rfl⟩ := OutcomeCall.«syntax».ast.ExprKind.Binary.inj (kind.symm.trans kind')
      obtain rfl := injective same
      obtain ⟨rfl, _, rfl⟩ := ihl left
      obtain ⟨rfl, _, rfl⟩ := ihr right
      exact ⟨rfl, rfl, rfl⟩

inductive Located : Expr → Prop where
  | number {e : Expr} {n : Number} (kind : e.kind = .Number n) (correct : Classified (RestatementView.stored n))
      (written : e.span.start.val < e.span.end.val) : Located e
  | sign {e a : Expr} (kind : e.kind = .Negate a) (child : Located a)
      (prefixByte : e.span.start.val < a.span.start.val) (last : a.span.end.val ≤ e.span.end.val) :
      Located e
  | apply {e a b : Expr} {o : Operation} (kind : e.kind = .Binary (symbol o) a b)
      (left : Located a) (right : Located b)
      (first : e.span.start.val ≤ a.span.start.val) (gap : a.span.end.val < b.span.start.val)
      (last : b.span.end.val ≤ e.span.end.val) : Located e

theorem locate {e : Expr} (layout : Located e) :
    ∃ k tag expected, Calculation e k tag expected ∧ e.span.start.val + k ≤ e.span.end.val := by
  induction layout with
  | number kind correct written => exact ⟨_, _, _, .number kind correct, written⟩
  | sign kind _ front last ih =>
    obtain ⟨_, _, _, child, width⟩ := ih
    exact ⟨_, _, _, .sign kind child, by omega⟩
  | apply kind _ _ first gap last ihl ihr =>
    obtain ⟨_, _, _, left, width⟩ := ihl
    obtain ⟨_, _, _, right, length⟩ := ihr
    exact ⟨_, _, _, .apply kind left right, by omega⟩

theorem source_room : ∃ limit, MAX_SOURCE_BYTES = .ok limit ∧ limit.val ≤ MAX_STEPS.val := by
  have bits : (10 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have spec := UScalar.ShiftLeft_IScalar_spec 64#usize 10#i32 (UScalar.size .Usize)
    (by decide) bits rfl
  unfold MAX_SOURCE_BYTES
  generalize 64#usize <<< 10#i32 = answer at spec ⊢
  cases answer with
  | ret k =>
    have value := ((WP.spec_ok k).1 spec).1
    change k.val = (64 * (2 : ℕ)^10) % UScalar.size .Usize at value
    exact ⟨k, rfl, value.le.trans ((Nat.mod_le _ _).trans (by unfold MAX_STEPS; decide))⟩
  | vis _ _ => simp only [WP.spec_vis] at spec
  | div => simp only [WP.spec_div] at spec

def Source (e : Expr) (text : Str) : Prop :=
  Located e ∧ e.span.end.val ≤ text.val.length ∧
    ∀ limit, MAX_SOURCE_BYTES = .ok limit → text.val.length ≤ limit.val

theorem sufficient {e : Expr} {text : Str} (input : Source e text) :
    ∃ k tag expected, Calculation e k tag expected ∧ k ≤ MAX_STEPS.val := by
  obtain ⟨layout, inText, accepted⟩ := input
  obtain ⟨k, label, answer, tree, fits⟩ := locate layout
  obtain ⟨limit, run, space⟩ := source_room
  have width := accepted limit run
  exact ⟨k, label, answer, tree, by omega⟩

theorem guard_room {e : Expr} {text : Str} (input : Source e text)
    {k : Nat} {op : Str} {x : Expected} (tree : Calculation e k op x)
    {destination : Option U32} {out : LinearArithmeticExtract.eval.linear.Operand}
    {code : List (LinearArithmeticExtract.eval.linear.Instr × LinearArithmeticExtract.eval.linear.Site)}
    (order : Order e destination out code) :
    code.length ≤ e.span.end.val - e.span.start.val ∧ code.length ≤ MAX_STEPS.val := by
  obtain ⟨layout, inText, accepted⟩ := input
  obtain ⟨size, _, _, sameTree, fits⟩ := locate layout
  obtain ⟨rfl, _, _⟩ := unique tree sameTree
  have guards := guarded_count tree order
  obtain ⟨limit, parsed, available⟩ := source_room
  have width := accepted limit parsed
  omega

end
end Feelite.NestedArithmetic
