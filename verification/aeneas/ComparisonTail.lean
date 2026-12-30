import ParserCalls
import CursorAdvance
import OrderingResult

namespace Feelite.ComparisonParser

open Aeneas Aeneas.Std
open AtomExtract.«syntax».parser (Parser)
open AtomExtract.«syntax».parser.entry.Parser (tail_until_invocation)
open OutcomeCall.«syntax».ast (Expr)
open feelite.diagnostic (Span)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token)

noncomputable section

variable {p q : Parser}

theorem operator {sep : Span} {o : OrderedComparison} (seen : p.current = .ok ⟨.Operator (token o), sep⟩) :
    p.tail_action 1#u8 = .ok (.Ok (.Infix (.Operator (token o)) 3#u8), p) := by
  have prec : AtomExtract.precedenceOf (token o) = .ok 3#u8 := by cases o <;> rfl
  have allowed : ¬ 3#u8 < 1#u8 := by decide
  simp only [Parser.tail_action, seen, prec, ite_eq_right allowed,
    Parser.tail_action.closure.Insts.CoreOpsFunctionFnPairInfixU8TailAction.call, Std.bind_ok,
    Std.uncurry_apply_pair]

def Simple (e : Expr) : Prop :=
  (∃ x, e.kind = .Number x) ∨ (∃ i a, e.kind = .Host i a) ∨ (∃ op l r, e.kind = .Binary op l r)

variable {e : Expr} {pr b : U8} {sep : Span} {o : OrderedComparison}

theorem finished (num : Simple e)
    (stop : p.tail_action pr = .ok (.Ok .Stop, p)) :
    tail_until_invocation p e pr = .ok (.Ok (.Finished e), p) := by
  cases e with
  | mk span kind height =>
    rcases num with (⟨x, eq⟩ | ⟨i, a, eq⟩ | ⟨op, l, r, eq⟩) <;>
      simp only [Expr.kind] at eq <;> subst kind <;>
      simp only [tail_until_invocation, Expr.kind, Expr.span, Expr.height,
        core.slice.Slice.get, core.slice.index.Usize.get, stop, Std.bind_ok, Std.uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, not_true_eq_false, ite_false]

theorem taken (num : Simple e) (outside : p.first_top_function = none)
    (action : p.tail_action pr = .ok (.Ok (.Infix (.Operator (token o)) b), p))
    (move : p.bump = .ok (⟨.Operator (token o), sep⟩, q)) :
    tail_until_invocation p e pr = .ok (.Ok (.Infix e (.Operator (token o)) sep b), q) := by
  have moved : { p with first_top_function := none }.bump = .ok (⟨.Operator (token o), sep⟩, q) := by
    rw [← outside]
    exact move
  cases e with
  | mk span kind height =>
    rcases num with (⟨x, eq⟩ | ⟨i, a, eq⟩ | ⟨op, l, r, eq⟩) <;>
      simp only [Expr.kind] at eq <;> subst kind <;>
      simp only [tail_until_invocation, Expr.kind, Expr.span, Expr.height,
        core.slice.Slice.get, core.slice.index.Usize.get, action, Std.bind_ok, Std.uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, not_false_eq_true,
        massert_True, ite_true, outside, moved]

end
end Feelite.ComparisonParser
