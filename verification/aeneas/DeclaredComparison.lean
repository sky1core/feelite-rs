import ComparisonLine
import ComparisonBindings
import CursorLookup

namespace Feelite.ComparisonCompile

open OrderingInput

open Aeneas Aeneas.Std
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open OrderingEvaluation (fetch matchesEnv Admitted)
open OperandCall.value (Value)
open ProgramExtract.program (Program)
open ProgramProof (Inputs)

noncomputable section

open BoundarySpec (Number)
open OutcomeCall.«syntax».ast (Expr)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token label Mismatch)
open OrderingEvaluation (Defaults LibraryCalls readName Key Answers missing SharedCopy)
open ProgramProof (mark)
open feelite.Feelite.NumberCompareTarget (toStored)
open feelite.Feelite.ExactComparisonSpec (compareExact)

open ComparisonParser (Operand Ref Fits Tokens Pops named pair branch)
open AtomExtract.«syntax».names (valid_declaration_name)
open AtomExtract.«syntax».token (CompileTokens)
open CompileExtract.program (compile read_source)
open feelite.diagnostic (Span)
open DeclaredName (host NamesShared)

open ComparisonLexer (printed Located)
open Identifier (encoded toUTF8_data_eq_encoded)

def Encodes (s : Str) (text : String) : Prop :=
  Identifier.bytes s = text.toUTF8.data.toList.map UInt8.toNat

theorem joined {s sx sy : Str} {o : OrderedComparison} {x y : String}
    (a : Encodes sx x) (b : Encodes sy y) (written : Encodes s (x ++ printed o ++ y)) :
    s.val = sx.val ++ (label o).val ++ sy.val := by
  have op : Identifier.bytes (label o) = encoded (printed o).toList := ComparisonLexer.spelling o
  apply (List.map_inj_right (fun _ _ h => UScalar.eq_of_val_eq h)).mp
  rw [List.map_append, List.map_append]
  change Identifier.bytes s = Identifier.bytes sx ++ Identifier.bytes (label o) ++ Identifier.bytes sy
  rw [written, Identifier.toUTF8_comparison_source, a, b, toUTF8_data_eq_encoded, toUTF8_data_eq_encoded, op]

def Checks.comparison : Prop :=
  ProgramProof.SlotsTake → PowerDiagnostics.Text → SharedCopy → LibraryCalls → Defaults → MapLibrary → SharedInput →
  Bytes → NumericLexer.Library → Storage → TokenCursor.Access → Pops →
  ∀ {u : Identifier.Unicode}, Identifier.Contracts u Identifier.product →
    NumericLexer.Leading → ComparisonLexer.Counts → ComparisonLexer.Search → NumericWidth.Counting →
  ∀ {T I : Type} (it : InputIt T I) {env : Environment} (ctx : Lookup env) (shapes : ShapeTable ctx),
    NamesShared ctx.view → ctx.names.val.length ≤ U32.max →
  ∀ {s sx sy : Str} (o : OrderedComparison), Within s →
    valid_declaration_name sx = .ok true → valid_declaration_name sy = .ok true →
    Listed ctx.view ctx.names sx → Listed ctx.view ctx.names sy →
  ∀ x y : String, Encodes sx x → Encodes sy y → Encodes s (x ++ printed o ++ y) →
  ∀ {input : T} {cur last : I} {rows : Arguments},
    Feed it input cur rows → it.iteratorInst.next cur = .ok (none, last) →
    (names rows).Nodup → (∀ row ∈ rows, Valid ctx shapes row) →
    ∃ p a b, compile env s = .ok (.Ok p) ∧ read_source p = .ok s ∧
      Located a 0 sx.val.length 1 ∧
      Located b (sx.val.length + (label o).val.length) sy.val.length
        (1 + x.toList.length + (label o).val.length) ∧
      Located p.program.origin.span 0 s.val.length 1 ∧ Returns it env input rows p sx sy o a b

theorem comparison : Checks.comparison := by
  intro take txt share calls defaults maps memory utf lexer storage read pop u unicode leading counts
    search numbers T I it env ctx shapes shared capacity s sx sy o size left right listedX listedY x y xBytes
    yBytes sourceBytes input cur last rows feed stop distinct accepted
  have lhs : ComparisonLexer.Name sx x.toList :=
    ⟨xBytes.trans (toUTF8_data_eq_encoded x), left⟩
  have rhs : ComparisonLexer.Name sy y.toList :=
    ⟨yBytes.trans (toUTF8_data_eq_encoded y), right⟩
  have layout := joined (o := o) xBytes yBytes sourceBytes
  obtain ⟨valid, table, a, sep, b, eof, scan, tokens, first, middle, second, atA, _, atB⟩ :=
    ComparisonLexer.line unicode lexer leading counts search numbers o lhs rhs size layout
  obtain ⟨p, run, content, span, returns⟩ :=
    fromTokens take txt share calls defaults maps memory utf lexer storage
      (TokenCursor.lookup read) pop it ctx shapes shared capacity o valid size left right listedX listedY
      scan first middle second tokens feed stop distinct accepted
  refine ⟨p, a, b, run, content, atA, atB, ?_, returns⟩
  rw [span]
  refine ⟨atA.1, ?_, atA.2.2⟩
  change b.end.val = 0 + s.val.length
  rw [atB.2.1, layout, List.length_append, List.length_append, Nat.zero_add]

end
end Feelite.ComparisonCompile

#print axioms Feelite.ComparisonCompile.comparison
