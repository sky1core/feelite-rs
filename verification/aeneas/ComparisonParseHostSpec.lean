import ComparisonParseSpec

namespace Feelite.ComparisonParseSpec

open Aeneas Aeneas.Std
open feelite.syntax.ast (ExprKind)
open feelite.syntax.parser (Parser)
open feelite.syntax.token (Token)
open feelite.diagnostic (Span)
open ExactComparisonSpec (Operator)

def source : Operator → Str
  | .lt => toStr "x < y"
  | .le => toStr "x <= y"
  | .gt => toStr "x > y"
  | .ge => toStr "x >= y"
  | .eq => toStr "x = y"
  | .ne => toStr "x != y"

def xSpan : Span := ⟨0#usize, 1#usize, 1#usize, 1#usize⟩

def opSpan (o : Operator) : Span :=
  match o with
  | .lt | .gt | .eq => ⟨2#usize, 3#usize, 1#usize, 3#usize⟩
  | .le | .ge | .ne => ⟨2#usize, 4#usize, 1#usize, 3#usize⟩

def ySpan (o : Operator) : Span :=
  match o with
  | .lt | .gt | .eq => ⟨4#usize, 5#usize, 1#usize, 5#usize⟩
  | .le | .ge | .ne => ⟨5#usize, 6#usize, 1#usize, 6#usize⟩

def eofSpan (o : Operator) : Span :=
  match o with
  | .lt | .gt | .eq => ⟨5#usize, 5#usize, 1#usize, 6#usize⟩
  | .le | .ge | .ne => ⟨6#usize, 6#usize, 1#usize, 7#usize⟩

def tokens (o : Operator) : List Token :=
  [⟨.Word (toStr "x"), xSpan⟩, ⟨.Operator (operator o), opSpan o⟩,
   ⟨.Word (toStr "y"), ySpan o⟩, ⟨.Eof, eofSpan o⟩]

def Fixture (p : Parser) (o : Operator) : Prop :=
  p.source = source o ∧ p.tokens.tokens.val = tokens o ∧ p.cursor.val = 1 ∧
  p.declarations.val = [⟨toStr "x"⟩, ⟨toStr "y"⟩] ∧ p.max_depth.val = 128

def FixturesExist : Prop := ∀ o, ∃ p, Fixture p o

def HostComparison : Prop :=
  ReadContract → ∀ (p : Parser) (o : Operator), Fixture p o →
    let q := { p with cursor := 3#usize }
    let x := ExprKind.Host 0#usize ⟨toStr "x"⟩
    let y := ExprKind.Host 1#usize ⟨toStr "y"⟩
    Parser.tail_action p 1#u8 = Result.ok (.Ok (.Infix (.Operator (operator o)) 3#u8), p) ∧
    Parser.tail_action q 4#u8 = Result.ok (.Ok .Stop, q) ∧
    Parser.tail_action q 1#u8 = Result.ok (.Ok .Stop, q) ∧
    ∃ l r tree,
      Parser.leaf xSpan x = Result.ok l ∧ Describes l xSpan x 1 ∧
      Parser.leaf (ySpan o) y = Result.ok r ∧ Describes r (ySpan o) y 1 ∧
      Parser.infix_tail q l (.Operator (operator o)) r = Result.ok (.Ok tree, q) ∧
      Describes tree ⟨0#usize, (ySpan o).end, 1#usize, 1#usize⟩
        (.Binary (operator o) l r) 2

end Feelite.ComparisonParseSpec
