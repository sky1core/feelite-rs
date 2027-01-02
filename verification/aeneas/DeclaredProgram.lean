import CompileDeclared
import ComparisonPair
import OrderingLowering
import OrderingSteps

namespace Feelite.ComparisonCompile

open Aeneas Aeneas.Std
open PrepareInput (ArcClone InputIt Listed Lookup ShapeTable)
open PrepareInputExtract.environment (Environment)
open ProgramExtract.program (Program)
open ProgramProof (Inputs)
open CompileExtract.program (compile read_source)
open ComparisonParser (Operand Ref Tokens Pops named pair branch)
open AtomExtract.syntax.names (valid_declaration_name)
open AtomExtract.syntax.token (CompileTokens)
open DeclaredName (NamesShared host)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token label)
open OrderingEvaluation (Key readName SharedCopy orderedProgram lowering spelling)
open LinearOrderingExtract.eval.linear (LinearProgram)
open feelite.diagnostic (Span)

noncomputable section

theorem declared_program
    (share : SharedCopy) (copy : ArcClone)
    (utf : Bytes) (lexer : NumericLexer.Library) (storage : Storage)
    (lookup : TokenCursor.Lookup) (pop : Pops)
    {env : Environment} (ctx : Lookup env)
    (shapes : ShapeTable ctx) (shared : NamesShared ctx.view)
    {s sx sy : Str} (o : OrderedComparison) (valid : NumericLexer.Valid s.val) (size : Within s)
    (left : valid_declaration_name sx = .ok true) (right : valid_declaration_name sy = .ok true)
    (listedX : Listed ctx.view ctx.names sx) (listedY : Listed ctx.view ctx.names sy)
    {table : CompileTokens} (scan : LexerExtract.scan s = .ok (.Ok table))
    {a sep b eof : Span}
    (tokens : Tokens table ⟨.Word sx, a⟩ o sep ⟨.Word sy, b⟩ eof) :
    ∃ (p : Program) (j k : Usize) (x y : Key),
      ctx.Slot sx j ∧ ctx.Slot sy k ∧ readName x = .ok sx ∧ readName y = .ok sy ∧
      compile env s = .ok (.Ok p) ∧ p.environment = some env ∧ read_source p = .ok s ∧
      p.program = orderedProgram { a with «end» := b.end } a b (token o) (label o)
        (.input j x) (.input k y) ∧
      LinearProgram.lower ⟨branch (host a j x) o (host b k y), alloc.vec.Vec.new _⟩ = .ok p.program ∧
      ∃ i : Inputs p, i.source.source_id = none ∧ i.text = s := by
  obtain ⟨cb, callbacks, deref⟩ := storage.handlers env.callbacks
  have lhs : Operand ctx.names ⟨.Word sx, a⟩ (Ref ctx sx a) := named lookup shared left listedX
  have rhs : Operand ctx.names ⟨.Word sy, b⟩ (Ref ctx sy b) := named lookup shared right listedY
  obtain ⟨l, r, ⟨j, x, slotX, readX, rfl⟩, ⟨k, y, slotY, readY, rfl⟩, parsed⟩ :=
    pair lookup pop lhs rhs tokens s shapes.values cb
  have lowered := lowering share (branch (host a j x) o (host b k y))
    (host a j x) (host b k y) (token o) (label o) (.input j x) (.input k y)
    rfl rfl rfl (spelling o) trivial trivial
  obtain ⟨p, run, program, bound, content, inputs⟩ :=
    source ((storage.view env.names).trans ctx.deref) ((storage.view env.shapes).trans shapes.deref)
      utf lexer storage copy valid size scan callbacks deref parsed lowered
  exact ⟨p, j, k, x, y, slotX, slotY, readX, readY, run, bound, content, program, lowered.trans (congrArg Result.ok program.symm), inputs⟩

end
end Feelite.ComparisonCompile

#print axioms Feelite.ComparisonCompile.declared_program
