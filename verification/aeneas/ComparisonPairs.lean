import ComparisonWord

namespace Feelite.ComparisonLexer

open Aeneas Aeneas.Std
open NumericLexer (mark move restOf Valid Boundary suffix prefixOf Plain Library Leading)
open LexerExtract.«syntax».token (Lexer)
open AtomExtract.«syntax».token (Token TokenKind)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (label token)
open Identifier (Unicode encoded)
open NumberInputs (checked)
open alloc.vec (Vec)
open feelite.diagnostic (Span)

noncomputable section

open OperandCall.«syntax».ast (Op)
open LexerExtract.core.str.Str (starts_with)
open NumericLexer (Ascii)

abbrev arrayIter := @LexerExtract.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
abbrev iterate := LexerExtract.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator
abbrev find := @LexerExtract.core.iter.traits.iterator.Iterator.find.default
abbrev test := Lexer.next.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PairShared2StrOpBool

def comparisons : Std.Array (Str × Op) 3#usize :=
  Std.Array.make 3#usize [(toStr "!=", .Ne), (toStr "<=", .Le), (toStr ">=", .Ge)]

structure Search : Prop where
  mismatch : ∀ s p : Str, Valid s.val → Ascii p.val → ¬ p.val <+: s.val →
    starts_with s p = .ok false
  matched : ∀ s p : Str, Valid s.val → Ascii p.val → p.val <+: s.val →
    starts_with s p = .ok true
  first : ∀ {n : Usize} (a : Std.Array (Str × Op) n)
    (f : core.ops.function.FnMut Lexer.next.closure_1 (Str × Op) Bool)
    (arg : Lexer.next.closure_1) (answer : Option (Str × Op)),
    (match answer with
     | none => ∀ p ∈ a.val, f.call_mut arg p = .ok (false, arg)
     | some p => ∃ before after, a.val = before ++ p :: after ∧
         (∀ q ∈ before, f.call_mut arg q = .ok (false, arg)) ∧
         f.call_mut arg p = .ok (true, arg)) →
    ∃ it last, arrayIter a = .ok it ∧
      find (iterate (Str × Op) n) f it arg = .ok (answer, last)

def operatorBytes : OrderedComparison → List Nat
  | .Less => [60] | .LessOrEqual => [60,61] | .Greater => [62] | .GreaterOrEqual => [62,61]

theorem rejected_pair (o : OrderedComparison) (tail : List Nat)
    (second : ∀ b, tail[0]? = some b → b ≠ 61) (p : List Nat)
    (member : p ∈ [[33,61], [60,61], [62,61]]) (ne : p ≠ operatorBytes o) :
    ¬ List.IsPrefix p (operatorBytes o ++ tail) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals
    cases tail with
    | nil => cases o <;> simp [operatorBytes, List.IsPrefix] at ne ⊢
    | cons b rest =>
      have neq := second b rfl
      cases o <;> simp [operatorBytes, List.IsPrefix, Ne.symm neq] at ne ⊢

private theorem rawLabel (o : OrderedComparison) :
    (label o).val.map (fun b => b.val) = operatorBytes o := by
  cases o <;> decide +kernel

private theorem ascii_of_bytes (p : Str) (xs : List Nat)
    (bytes : p.val.map (fun t => t.val) = xs)
    (small : ∀ n ∈ xs, n < 128) : Ascii p.val := by
  intro b mem
  apply small b.val
  rw [← bytes]
  exact List.mem_map_of_mem mem

theorem ascii_label (o : OrderedComparison) : Ascii (label o).val := by
  refine ascii_of_bytes _ _ (rawLabel o) ?_
  intro n mem
  cases o <;> simp [operatorBytes] at mem <;> omega

private theorem ascii_pair (p : Str)
    (member : p.val.map (fun t => t.val) ∈ [[33,61], [60,61], [62,61]]) :
    Ascii p.val := by
  refine ascii_of_bytes _ _ rfl ?_
  intro n mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with eq | eq | eq
  all_goals rw [eq] at mem; simp at mem; omega

theorem comparison_find (h : Search) (o : OrderedComparison) (s : Str)
    (tail : List U8) (ok : Valid s.val)
    (input : s.val = (label o).val ++ tail)
    (second : ∀ b, tail[0]? = some b → b.val ≠ 61) :
    ∃ it last, arrayIter comparisons = .ok it ∧
      find (iterate (Str × Op) 3#usize) test it s =
        .ok ((if (label o).val.length = 2 then some (label o, token o) else none), last) := by
  have tailSecond : ∀ b, (tail.map (fun t => t.val))[0]? = some b → b ≠ 61 := by
    intro b atB
    cases tail with
    | nil => simp at atB
    | cons t ts =>
      have eq : t.val = b := by simpa using atB
      exact eq ▸ second t rfl
  have miss (p : Str) (tag : Op) (ascii : Ascii p.val)
      (member : p.val.map (fun t => t.val) ∈ [[33,61], [60,61], [62,61]])
      (ne : p.val.map (fun t => t.val) ≠ operatorBytes o) :
      test.call_mut s (p, tag) = .ok (false, s) := by
    have notPrefix : ¬ p.val <+: s.val := by
      rintro ⟨rest, eq⟩
      apply rejected_pair o _ tailSecond _ member ne
      refine ⟨rest.map (fun t => t.val), ?_⟩
      rw [← List.map_append, eq, input, List.map_append, rawLabel]
    change Aeneas.Std.bind (starts_with s p) (fun pass => Result.ok (pass, s)) =
      Result.ok (false, s)
    rw [h.mismatch s p ok ascii notPrefix, Std.bind_ok]
  have hit : test.call_mut s (label o, token o) = .ok (true, s) := by
    have ascii : Ascii (label o).val := ascii_label o
    change Aeneas.Std.bind (starts_with s (label o)) (fun pass => Result.ok (pass, s)) =
      Result.ok (true, s)
    rw [h.matched s (label o) ok ascii ⟨tail, input.symm⟩, Std.bind_ok]
  have testNE (ne : [33,61] ≠ operatorBytes o) :
      test.call_mut s (toStr "!=", .Ne) = .ok (false, s) :=
    miss _ _ (ascii_pair _ (by decide +kernel)) (by decide +kernel) (by
      rw [show (toStr "!=").val.map (fun t => t.val) = [33,61] by decide +kernel]; exact ne)
  have testLE (ne : [60,61] ≠ operatorBytes o) :
      test.call_mut s (toStr "<=", .Le) = .ok (false, s) :=
    miss _ _ (ascii_pair _ (by decide +kernel)) (by decide +kernel) (by
      rw [show (toStr "<=").val.map (fun t => t.val) = [60,61] by decide +kernel]; exact ne)
  have testGE (ne : [62,61] ≠ operatorBytes o) :
      test.call_mut s (toStr ">=", .Ge) = .ok (false, s) :=
    miss _ _ (ascii_pair _ (by decide +kernel)) (by decide +kernel) (by
      rw [show (toStr ">=").val.map (fun t => t.val) = [62,61] by decide +kernel]; exact ne)
  apply h.first comparisons test s
  have size := congrArg List.length (rawLabel o)
  rw [List.length_map] at size
  rw [size]
  cases o with
  | Less =>
    change ∀ p ∈ [(toStr "!=", .Ne), (toStr "<=", .Le), (toStr ">=", .Ge)],
      test.call_mut s p = .ok (false, s)
    intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact testNE (by decide +kernel)
    · exact testLE (by decide +kernel)
    · exact testGE (by decide +kernel)
  | LessOrEqual =>
    refine ⟨[(toStr "!=", .Ne)], [(toStr ">=", .Ge)], rfl, ?_, hit⟩
    intro p mem
    have eq := List.mem_singleton.mp mem
    subst p
    exact testNE (by decide +kernel)
  | Greater =>
    change ∀ p ∈ [(toStr "!=", .Ne), (toStr "<=", .Le), (toStr ">=", .Ge)],
      test.call_mut s p = .ok (false, s)
    intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact testNE (by decide +kernel)
    · exact testLE (by decide +kernel)
    · exact testGE (by decide +kernel)
  | GreaterOrEqual =>
    refine ⟨[(toStr "!=", .Ne), (toStr "<=", .Le)], [], rfl, ?_, hit⟩
    intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact testNE (by decide +kernel)
    · exact testLE (by decide +kernel)

end
end Feelite.ComparisonLexer
