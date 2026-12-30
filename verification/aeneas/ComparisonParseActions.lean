import ComparisonParseSpec

namespace Feelite.ComparisonParse

open Aeneas Aeneas.Std Result
open feelite.syntax.ast (Op)
open feelite.syntax.parser (Parser)
open feelite.syntax.token (Token)
open ExactComparisonSpec (Operator)
open ComparisonParseSpec (operator ReadContract)

private theorem current_token (read : ReadContract) (p : Parser) (t : Token)
    (found : p.tokens.tokens.val[p.cursor.val]? = some t) :
    Parser.current p = .ok t := by
  have added : (p.cursor + 0#usize : Result Usize) = .ok p.cursor := by
    have bounded := (UScalar.check_bounds_eq_inBounds .Usize p.cursor.val).mpr p.cursor.hBounds
    change UScalar.tryMk .Usize (p.cursor.val + (0#usize).val) = _
    simp only [show (0#usize).val = 0 from rfl, Nat.add_zero, UScalar.tryMk,
      UScalar.tryMkOpt, dite_eq_left bounded, Result.ofOption]
    exact congrArg Result.ok (UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _))
  simp only [Parser.current, Parser.peek, added, bind_ok, read p.tokens p.cursor t found]

private theorem comparison_precedence (o : Operator) :
    Op.precedence (operator o) = .ok 3#u8 := by
  cases o <;> rfl

theorem comparison_action : ComparisonParseSpec.ComparisonAction := by
  intro read p o s prec found
  simp only [Parser.tail_action, current_token read p _ found, bind_ok, comparison_precedence,
    Parser.tail_action.closure.Insts.CoreOpsFunctionFnPairInfixU8TailAction.call,
    uncurry_apply_pair, UScalar.lt_equiv, show (3#u8).val = 3 from rfl]
  by_cases allowed : prec.val ≤ 3
  · simp only [ite_eq_left allowed, ite_eq_right (Nat.not_lt.mpr allowed), bind_ok]
  · simp only [ite_eq_right allowed, ite_eq_left (Nat.lt_of_not_ge allowed), bind_ok]

theorem end_action : ComparisonParseSpec.EndAction := by
  intro read p s prec found
  simp only [Parser.tail_action, current_token read p _ found, bind_ok]

end Feelite.ComparisonParse
