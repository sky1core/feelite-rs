import ExactOperators
import ArithmeticExpected

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored)
open OutcomeCall.syntax.ast (Expr)
open ExactOperators.Checks (symbol operatorName)

noncomputable section

inductive Calculation : Expr → ℕ → Str → Expected → Prop where
  | number {e : Expr} {n : Number} (kind : e.kind = .Number n)
      (correct : Classified (stored n)) : Calculation e 1 (toStr "evaluate") (.ok (value (stored n)))
  | sign {e a : Expr} {size : ℕ} {label : Str} {x : Expected}
      (kind : e.kind = .Negate a) (child : Calculation a size label x) :
      Calculation e (size + 1) (toStr "-") (negate x)
  | apply {e a b : Expr} {o : Operation} {ka kb : ℕ} {la lb : Str} {x y : Expected}
      (kind : e.kind = .Binary (symbol o) a b)
      (left : Calculation a ka la x) (right : Calculation b kb lb y) :
      Calculation e (ka + kb + 1) (operatorName o) (binary e.span o x y)

def Representation (e : Expr) (q : ℚ) (n : Number) : Prop :=
  Holds (stored n) q ∧ (Canonical (stored n).1 ∨ e.kind = .Number n)

end
end Feelite.NestedArithmetic
