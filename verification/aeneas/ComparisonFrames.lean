import ComparisonTail

namespace Feelite.ComparisonParser

open Aeneas Aeneas.Std
open AtomExtract.«syntax».parser (Parser parse_declared)
open AtomExtract.«syntax».parser.entry (Head TailProgress ExpressionFrame PendingHead)
open AtomExtract.«syntax».parser.entry.Parser
  (arithmetic_head arithmetic_tail expression expression_head tail_until_invocation resume_expression)
open AtomExtract.«syntax».token (CompileTokens Token TokenKind)
open OutcomeCall.«syntax».ast (Expr)
open feelite.diagnostic (Span)
open alloc.vec (Vec)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token)
open TokenCursor (Lookup Ends At current advance result)

noncomputable section

open AtomExtract.«syntax».parser (MAX_AST_DEPTH)

abbrev empty := Vec.new ExpressionFrame

def single (v : ExpressionFrame) : Vec ExpressionFrame :=
  Vec.from [v] (by simp; scalar_tac)

structure Pops : Prop where
  emptyPop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global empty = .ok (none, empty)
  singlePop : ∀ v, StackExtract.alloc.vec.Vec.pop alloc.alloc.Global (single v) =
    .ok (some v, empty)

theorem push (v : ExpressionFrame) : Vec.push empty v = .ok (single v) := by
  unfold Vec.push
  dsimp only
  rw [dite_eq_left (by simp [empty]; scalar_tac)]
  rfl

variable {p q : Parser} {l r e : Expr} {sep last : Span} {o : OrderedComparison}

def branch (l : Expr) (o : OrderedComparison) (r : Expr) : Expr :=
  .mk { l.span with «end» := r.span.end } (.Binary (token o) l r) 2#u32

theorem create (p : Parser) (o : OrderedComparison)
    (left : l.height = 1#u32) (right : r.height = 1#u32) :
    p.infix_tail l (.Operator (token o)) r = .ok (.Ok (branch l o r), p) := by
  have tall : core.cmp.impls.OrdU32.max l.height r.height + 1#u32 = Result.ok 2#u32 := by
    rw [left, right]
    rfl
  have ok : ¬ 2#u32 > MAX_AST_DEPTH := by decide
  simp only [Parser.infix_tail, AtomExtract.joinSpan, Std.lift, tall, Std.bind_ok,
    Parser.finish_node, ite_eq_right ok, branch]

abbrev pendingHead (l : Expr) (o : OrderedComparison) :=
  PendingHead.Infix l (.Operator (token o)) none

theorem resumeNode {d : Expr} (member : p.membership_group = none)
    (run : p.infix_tail l (.Operator (token o)) r = .ok (.Ok d, p)) :
    resume_expression p (pendingHead l o) r = .ok (.Ok (.Complete d), p) := by
  have same : { p with membership_group := none } = p := by rw [← member]
  simp only [resume_expression, same, run, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch]

def frame (l : Expr) (o : OrderedComparison) : ExpressionFrame :=
  ⟨pendingHead l o, 1#u8, none⟩

theorem beginTail (st : Vec ExpressionFrame) (pr : U8)
    (head : expression_head p = .ok (.Ok (.Ready e), q)) :
    arithmetic_head p st pr = arithmetic_tail q st pr e := by
  rw [arithmetic_head]
  simp only [head, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem descend (lhs : Simple l) (outside : p.first_top_function = none)
    (see : p.current = .ok ⟨.Operator (token o), sep⟩)
    (move : p.bump = .ok (⟨.Operator (token o), sep⟩, q))
    {tok : Token} (seen : q.current = .ok tok)
    (member : q.membership_group = none) (stop : q.expression_stop = none) :
    arithmetic_tail p empty 1#u8 l = arithmetic_head q (single (frame l o)) 4#u8 := by
  have take := taken lhs outside (operator see) move
  have pushed := push (frame l o)
  unfold frame pendingHead at pushed
  have next : 3#u8 + 1#u8 = Result.ok 4#u8 := rfl
  rw [arithmetic_tail]
  simp only [take, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    seen, member, stop, pushed, next, frame, pendingHead]

theorem done (simple : Simple e)
    (eof : p.current = .ok ⟨.Eof, last⟩) (pr : U8) :
    tail_until_invocation p e pr = .ok (.Ok (.Finished e), p) := by
  apply finished simple
  simp only [Parser.tail_action, eof, Std.bind_ok]

theorem ascend (pop : Pops) (rhs : Simple r)
    (eof : p.current = .ok ⟨.Eof, last⟩) (stop : p.expression_stop = none)
    (member : p.membership_group = none)
    (run : p.infix_tail l (.Operator (token o)) r = .ok (.Ok e, p)) :
    arithmetic_tail p (single (frame l o)) 4#u8 r = arithmetic_tail p empty 1#u8 e := by
  have same : { p with expression_stop := none } = p := by rw [← stop]
  rw [arithmetic_tail]
  simp only [done rhs eof, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    pop.singlePop, frame, same, resumeNode member run]

theorem finish (pop : Pops) (simple : Simple e)
    (eof : p.current = .ok ⟨.Eof, last⟩) :
    arithmetic_tail p empty 1#u8 e = .ok (.Ok e, p) := by
  rw [arithmetic_tail]
  simp only [done simple eof, pop.emptyPop, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch]

end
end Feelite.ComparisonParser
