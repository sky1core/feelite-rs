import ComparisonParseSpec

namespace Feelite.ComparisonParse

open Aeneas Aeneas.Std
open feelite
open feelite.diagnostic (Span Diagnostic)
open feelite.syntax.ast (Expr ExprKind Op)
open feelite.syntax.parser (Parser)
open ComparisonParseSpec (fullSpan treeHeight)
open ExactComparisonSpec (Operator)

theorem fixed_depth (p : Parser) : p.max_depth.val = 128 := by
  have h : «syntax».parser.MAX_AST_DEPTH.val ≤ UScalar.max .Usize := by
    unfold «syntax».parser.MAX_AST_DEPTH
    change 128 ≤ UScalar.max .Usize
    scalar_tac
  have eq := UScalar.cast_inBounds_spec .Usize «syntax».parser.MAX_AST_DEPTH h
  simp only [Std.lift, Std.WP.spec_ok] at eq
  unfold Parser.max_depth
  rw [eq, «syntax».parser.MAX_AST_DEPTH]
  rfl

private theorem infix_tail_height (p : Parser) (op : Op) (left right : Expr)
    (hBound : treeHeight left right ≤ U32.max) :
    ∃ height : U32, height.val = treeHeight left right ∧
      Parser.infix_tail p left (.Operator op) right = (do
        let result ← Parser.finish_node p (fullSpan left right) (.Binary op left right) height
        Result.ok (result, p)) := by
  let taller := core.cmp.impls.OrdU32.max left.height right.height
  have hSum : taller.val + (1#u32).val = treeHeight left right :=
    congrArg (· + 1) (core.cmp.impls.OrdU32.max_val left.height right.height)
  have hAdd := U32.add_spec (x := taller) (y := 1#u32) (hSum ▸ hBound)
  have hSpan : diagnostic.Span.join left.span right.span = Result.ok (fullSpan left right) := rfl
  simp only [Parser.infix_tail, hSpan, Std.lift, Std.bind_ok]
  change ∃ height : U32, height.val = treeHeight left right ∧
    Std.bind (taller + 1#u32) _ = _
  revert hAdd
  cases taller + 1#u32 with
  | ret height =>
    intro hAdd
    exact ⟨height, ((Std.WP.spec_ok height).1 hAdd).trans hSum, by simp only [Std.bind_ok]⟩
  | vis _ _ => simp only [Std.WP.spec_vis, false_implies]
  | div => simp only [Std.WP.spec_div, false_implies]

theorem leaf_result : ComparisonParseSpec.LeafResult := fun _ _ => ⟨_, rfl, rfl, rfl, rfl⟩

theorem comparison_node : ComparisonParseSpec.ComparisonNode := by
  intro p op left right hDepth hAllowed
  obtain ⟨height, hHeight, hInfix⟩ :=
    infix_tail_height p (ComparisonParseSpec.operator op) left right (hAllowed.trans hDepth)
  have hFits : ¬ height > «syntax».parser.MAX_AST_DEPTH := by
    unfold «syntax».parser.MAX_AST_DEPTH
    change ¬ 128 < height.val
    rw [hHeight]
    rw [fixed_depth] at hAllowed
    exact Nat.not_lt_of_ge hAllowed
  exact ⟨⟨fullSpan left right, .Binary (ComparisonParseSpec.operator op) left right, height⟩,
    by simp only [hInfix, Parser.finish_node, Std.bind_ok, ite_eq_right hFits],
    rfl, rfl, hHeight⟩

def DepthTextAccess (code : Str → Result (feelite.alloc.borrow.Cow Str String))
    (empty : Str → Result Str) (copy : Str → Result String)
    (boxString : String → Result Str) : Prop :=
  code (toStr "COMPILE_LIMIT") = Result.ok (.Borrowed (toStr "COMPILE_LIMIT")) ∧
  empty (toStr "") = Result.ok (toStr "") ∧
  copy (toStr "syntax tree exceeds the depth bound") =
    Result.ok "syntax tree exceeds the depth bound" ∧
  boxString "syntax tree exceeds the depth bound" =
    Result.ok (toStr "syntax tree exceeds the depth bound")

def DepthTextContract : Prop :=
  DepthTextAccess alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from
    BoxStr.Insts.CoreConvertFromShared0Str.from
    alloc.string.String.Insts.CoreConvertFromShared0Str.from alloc.string.String.into_boxed_str

def DepthSatisfiable : Prop :=
  ∃ read code empty copy boxString, ComparisonParseSpec.TokenAccess read ∧ DepthTextAccess code empty copy boxString

def DepthFailure : Prop :=
  DepthTextContract → ∀ (p : Parser) (o : Operator) (left right : Expr),
    128 < treeHeight left right → treeHeight left right ≤ U32.max →
    Parser.infix_tail p left (.Operator (ComparisonParseSpec.operator o)) right =
      Result.ok (.Err (Diagnostic.mk (fullSpan left right)
        (.Borrowed (toStr "COMPILE_LIMIT")) (toStr "")
        (toStr "syntax tree exceeds the depth bound") none (toStr "")), p)

theorem depth_error : DepthFailure := by
  intro hText p op left right hExceeded hBound
  obtain ⟨height, hHeight, hInfix⟩ :=
    infix_tail_height p (ComparisonParseSpec.operator op) left right hBound
  have hExceeds : height > «syntax».parser.MAX_AST_DEPTH := by
    unfold «syntax».parser.MAX_AST_DEPTH
    change 128 < height.val
    rw [hHeight]
    exact hExceeded
  obtain ⟨hCode, hEmpty, hCopy, hBox⟩ := hText
  simp only [hInfix, Parser.finish_node, Std.bind_ok, ite_eq_left hExceeds,
    «syntax».token.limit, diagnostic.Diagnostic.new, «syntax».parser.AST_LIMIT_MESSAGE,
    core.convert.IntoFrom.into, hCode, hEmpty, hCopy, hBox]

end Feelite.ComparisonParse
