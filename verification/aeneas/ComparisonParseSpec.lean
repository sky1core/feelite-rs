import ComparisonInfixProbe.Funs
import Spec

namespace Feelite.ComparisonParseSpec

open Aeneas Aeneas.Std
open feelite.syntax.ast (Expr ExprKind Op)
open feelite.syntax.parser (Parser)
open feelite.syntax.token (CompileTokens Token)
open feelite.diagnostic (Span Diagnostic)
open ExactComparisonSpec (Operator)

def operator : Operator → Op
  | .lt => .Lt
  | .le => .Le
  | .gt => .Gt
  | .ge => .Ge
  | .eq => .Eq
  | .ne => .Ne

def TokenAccess (read : CompileTokens → Usize → Result Token) : Prop :=
  ∀ (ts : CompileTokens) (i : Usize) (t : Token),
    ts.tokens.val[i.val]? = some t → read ts i = Result.ok t

def ReadContract : Prop := TokenAccess «syntax».token.CompileTokens.read

def TextAccess (code : Str → Result (feelite.alloc.borrow.Cow Str String))
    (empty : Str → Result Str) (copy : Str → Result String)
    (boxString : String → Result Str) : Prop :=
  code (toStr "COMPILE_LIMIT") = Result.ok (.Borrowed (toStr "COMPILE_LIMIT")) ∧
  empty (toStr "") = Result.ok (toStr "") ∧
  copy (toStr "syntax tree exceeds the configured depth bound") =
    Result.ok "syntax tree exceeds the configured depth bound" ∧
  boxString "syntax tree exceeds the configured depth bound" =
    Result.ok (toStr "syntax tree exceeds the configured depth bound")

def TextContract : Prop :=
  TextAccess alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from
    BoxStr.Insts.CoreConvertFromShared0Str.from
    alloc.string.String.Insts.CoreConvertFromShared0Str.from alloc.string.String.into_boxed_str

def Satisfiable : Prop :=
  ∃ read code empty copy boxString, TokenAccess read ∧ TextAccess code empty copy boxString

def ComparisonAction : Prop :=
  ReadContract → ∀ (p : Parser) (o : Operator) (s : Span) (prec : U8),
    p.tokens.tokens.val[p.cursor.val]? = some ⟨.Operator (operator o), s⟩ →
    Parser.tail_action p prec = Result.ok
      (.Ok (if prec.val ≤ 3 then .Infix (.Operator (operator o)) 3#u8 else .Stop), p)

def EndAction : Prop :=
  ReadContract → ∀ (p : Parser) (s : Span) (prec : U8),
    p.tokens.tokens.val[p.cursor.val]? = some ⟨.Eof, s⟩ →
    Parser.tail_action p prec = Result.ok (.Ok .Stop, p)

def Describes (e : Expr) (s : Span) (k : ExprKind) (height : Nat) : Prop :=
  e.span = s ∧ e.kind = k ∧ e.height.val = height

def LeafResult : Prop :=
  ∀ (s : Span) (k : ExprKind),
    ∃ e, Parser.leaf s k = Result.ok e ∧ Describes e s k 1

def fullSpan (left right : Expr) : Span :=
  ⟨left.span.start, right.span.end, left.span.line, left.span.column⟩

def treeHeight (left right : Expr) : Nat := max left.height.val right.height.val + 1

def ComparisonNode : Prop :=
  ∀ (p : Parser) (o : Operator) (left right : Expr),
    p.max_depth.val ≤ U32.max → treeHeight left right ≤ p.max_depth.val →
    ∃ e, Parser.infix_tail p left (.Operator (operator o)) right =
        Result.ok (.Ok e, p) ∧
      Describes e (fullSpan left right) (.Binary (operator o) left right) (treeHeight left right)

def DepthError : Prop :=
  TextContract → ∀ (p : Parser) (o : Operator) (left right : Expr),
    p.max_depth.val < treeHeight left right → treeHeight left right ≤ U32.max →
    Parser.infix_tail p left (.Operator (operator o)) right =
      Result.ok (.Err (Diagnostic.mk (fullSpan left right)
        (.Borrowed (toStr "COMPILE_LIMIT")) (toStr "")
        (toStr "syntax tree exceeds the configured depth bound") none (toStr "")), p)

end Feelite.ComparisonParseSpec
