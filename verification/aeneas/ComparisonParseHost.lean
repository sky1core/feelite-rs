import ComparisonParseHostSpec
import ComparisonParseNode

namespace Feelite.ComparisonParse

open Aeneas Aeneas.Std
open feelite.syntax.ast (ExprKind)
open feelite.syntax.parser (Parser)
open feelite.syntax.token (CompileTokens)
open ComparisonParseSpec

theorem satisfiable : DepthSatisfiable := by
  refine ⟨fun ts i => match ts.tokens.val[i.val]? with
      | some t => Result.ok t
      | none => Result.fail .panic,
    fun s => Result.ok (.Borrowed s), fun s => Result.ok s,
    fun _ => Result.ok "syntax tree exceeds the depth bound",
    fun _ => Result.ok (toStr "syntax tree exceeds the depth bound"),
    ?_, rfl, rfl, rfl, rfl⟩
  intro ts i t h
  simp only [h]

open ExactComparisonSpec (Operator)

theorem fixtures_exist : FixturesExist := by
  intro o
  have ht : (tokens o).length ≤ Usize.max := by
    change 4 ≤ Usize.max
    scalar_tac
  have hd : 2 ≤ Usize.max := by scalar_tac
  let ts : CompileTokens :=
    ⟨⟨Slice.from (tokens o) ht⟩, ⟨Slice.from [] (by simp)⟩⟩
  let p : Parser := {
    source := source o, tokens := ts, cursor := 1#usize, scopes := ⟨Slice.from [] (by simp)⟩,
    functions := ⟨Slice.from [] (by simp)⟩, top_context := none, leading_groups := false, expression_stop := none,
    membership_group := none, first_top_function := none,
    declarations := Slice.from [⟨toStr "x"⟩, ⟨toStr "y"⟩] hd,
    shapes := Slice.from [] (by simp), callbacks := Slice.from [] (by simp),
    brackets := alloc.vec.Vec.new _, open_brackets := alloc.vec.Vec.new _, extent := .Whole }
  refine ⟨p, rfl, ?_, rfl, ?_, fixed_depth p⟩
  · exact Slice.from_val _ _
  · exact Slice.from_val _ _

theorem compose (action : ComparisonAction) (stop : EndAction) (leaf : LeafResult)
    (node : ComparisonNode) : HostComparison := by
  intro read p o h
  obtain ⟨_, ht, hi, _, hd⟩ := h
  let q := { p with cursor := 3#usize }
  have hop : p.tokens.tokens.val[p.cursor.val]? =
      some ⟨.Operator (operator o), opSpan o⟩ := by
    rw [ht, hi]
    rfl
  have heof : q.tokens.tokens.val[q.cursor.val]? = some ⟨.Eof, eofSpan o⟩ := by
    change p.tokens.tokens.val[3]? = _
    rw [ht]
    rfl
  refine ⟨?_, stop read q (eofSpan o) 4#u8 heof, stop read q (eofSpan o) 1#u8 heof, ?_⟩
  · have hle : (1#u8).val ≤ 3 := by decide
    simpa only [hle, ite_true] using action read p o (opSpan o) 1#u8 hop
  obtain ⟨l, hl, dl⟩ := leaf xSpan (.Host 0#usize ⟨toStr "x"⟩)
  obtain ⟨r, hr, dr⟩ := leaf (ySpan o) (.Host 1#usize ⟨toStr "y"⟩)
  have height : treeHeight l r = 2 := by
    rw [treeHeight, dl.2.2, dr.2.2]
    rfl
  have bound : q.max_depth.val = 128 := hd
  obtain ⟨e, he, de⟩ := node q o l r (by rw [bound, U32.max_eq]; decide)
    (by rw [height, bound]; decide)
  refine ⟨l, r, e, hl, dl, hr, dr, he, ?_⟩
  rw [height, fullSpan, dl.1, dr.1] at de
  exact de

end Feelite.ComparisonParse
