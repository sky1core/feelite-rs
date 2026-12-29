import LiteralAtom
import ExactOperatorChecks
import ArithmeticExpected

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open AtomExtract.syntax.parser (Parser)
open OutcomeCall.syntax.ast (Expr)
open ExactOperators.Checks (symbol operatorName)
open NestedArithmetic (Expected negate binary)

noncomputable section

inductive Spelled (text : Str) : Expr → Str → Expected → Prop where
  | number {e node : Expr} {raw : Str} {span : Span} {whole frac : List U8} {p next : Parser}
      (bump : Bumps p next span raw) (piece : Range text span raw) (tok : Token raw whole frac)
      (parsed : p.atom = .ok (.Ok node, next)) (kind : e.kind = node.kind)
      (first : e.span.start.val ≤ span.start.val) (last : span.end.val ≤ e.span.end.val) :
      Spelled text e (toStr "evaluate") (.ok (meaning whole frac))
  | sign {e a : Expr} {op : Str} {x : Expected}
      (kind : e.kind = .Negate a) (child : Spelled text a op x)
      (prefixByte : e.span.start.val < a.span.start.val) (last : a.span.end.val ≤ e.span.end.val) :
      Spelled text e (toStr "-") (negate x)
  | apply {e a b : Expr} {o : Operation} {la lb : Str} {x y : Expected}
      (kind : e.kind = .Binary (symbol o) a b)
      (left : Spelled text a la x) (right : Spelled text b lb y)
      (first : e.span.start.val ≤ a.span.start.val) (gap : a.span.end.val < b.span.start.val)
      (last : b.span.end.val ≤ e.span.end.val) :
      Spelled text e (operatorName o) (binary e.span o x y)

end
end Feelite.ArithmeticLiteral
