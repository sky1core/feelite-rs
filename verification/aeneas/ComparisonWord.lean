import ComparisonPosition
import DeclaredHead
import IdentifierStart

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

open Identifier (product Contracts Stops key calls)
open NumericLexer (NoBom count noTrivia mark move)
open ComparisonParser (Fits)
open ComparisonCompile (Within)

variable {u : Unicode} {word s : Str} {cs tail : List Char} {xs : List U8} {l : Lexer}

def Represents (xs : List U8) (cs : List Char) :=
  xs.map (fun b => b.val) = encoded cs

structure Name (word : Str) (cs : List Char) : Prop where
  spelling : Represents word.val cs
  allowed : AtomExtract.«syntax».names.valid_declaration_name word = .ok true

def Counts : Prop :=
  ∀ (s : Str) (cs : List Char), Represents s.val cs →
    ∃ n, count ⟨⟨s, 0⟩⟩ = .ok n ∧ n.val = cs.length

theorem Name.identifier (h : Name word cs) :
    IdentifierCall.«syntax».names.identifier product word = .ok true :=
  (DeclaredName.declaration h.allowed).1

theorem Name.key (h : Name word cs) (lib : Contracts u product) :
    key u cs = true :=
  Result.ok_injective ((Identifier.accepts lib word cs h.spelling).symm.trans h.identifier)

theorem Name.nfc (h : Name word cs) (lib : Contracts u product) :
    LexerExtract.«syntax».names.nfc word = .ok true := by
  obtain ⟨_, _, _, form, _⟩ := Identifier.alphabet lib word cs h.spelling h.identifier
  rw [calls.2.1, Identifier.normalization lib word cs h.spelling, form]

theorem Represents.join {ys : List U8} (a : Represents xs cs) (b : Represents ys tail) :
    Represents (xs ++ ys) (cs ++ tail) := by
  unfold Represents at *
  simp [List.map_append, a, b, encoded]

theorem Name.starts (h : Name word cs) (lib : Contracts u product)
    {rest : Str} (more : Represents rest.val (cs ++ tail)) :
    Plain rest.val ∧ (∀ b, rest.val[0]? = some b → b.val ≠ 61) := by
  obtain ⟨b, bs, front, gt, slash, eq, bom⟩ :=
    Identifier.key_prefix_not_trivia u cs tail (h.key lib)
  have first : ∀ v, rest.val[0]? = some v → v.val = b := by
    intro v atZero
    have head : (rest.val.map (fun i => i.val))[0]? = some b := by rw [more.trans front]; rfl
    simpa [List.getElem?_map, atZero] using head
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold NoBom
    rw [more.trans front]
    exact bom
  · intro v atZero
    rw [first v atZero]
    exact ⟨gt, slash⟩
  · intro v atZero
    rw [first v atZero]
    exact eq

theorem Name.width (h : Name word cs) (lib : Contracts u product)
    {rest : Str} (eq : rest.val = word.val ++ xs) (more : Represents xs tail) (stop : Stops u tail) :
    ∃ m : Usize, LexerExtract.«syntax».names.name_prefix_len rest true = .ok m ∧
      m.val = word.val.length ∧ 0 < cs.length ∧ cs.length ≤ m.val := by
  have joined : Identifier.bytes rest = Identifier.bytes word ++ encoded tail := by
    unfold Identifier.bytes
    rw [eq, List.map_append, more]
  obtain ⟨m, run, size, _⟩ :=
    Identifier.emitted_prefix_of_accepted lib word rest cs tail h.spelling joined h.identifier stop
  obtain ⟨positive, length⟩ := Identifier.key_encoded_length u cs (h.key lib)
  have len : word.val.length = (encoded cs).length := by
    simpa using congrArg List.length h.spelling
  exact ⟨m, run, size.trans len.symm, positive, length.trans_eq size.symm⟩

theorem Name.read (h : Name word cs) (unicode : Contracts u product)
    (lib : Library) (leading : Leading) (counts : Counts) (size : Within s)
    (pos : Position s l (word.val ++ xs)) (more : Represents xs tail) (endAt : Stops u tail)
    (text : Vec String) :
    ∃ off col, l.next text = .ok (.Ok ⟨.Word word, mark l off⟩, move l off col, text) ∧
      Position s (move l off col) xs ∧ Fits (mark l off) ∧
      Advanced l off col word.val.length cs.length := by
  obtain ⟨rest, start, eq⟩ := pos.read lib
  have view : Represents rest.val (cs ++ tail) := by rw [eq]; exact h.spelling.join more
  have skip := noTrivia lib leading l rest start ⟨cs ++ tail, view⟩ (h.starts unicode view).1
  obtain ⟨n, prefixRun, length, positive, fit⟩ := h.width unicode eq more endAt
  have ne : n ≠ 0#usize := by intro zero; subst n; change cs.length ≤ 0 at fit; omega
  obtain ⟨m, chars, countEq⟩ := counts word cs h.spelling
  have bounds : Boundary rest.val n.val := by
    unfold Boundary
    rw [eq, length, List.take_left, List.drop_left]
    exact ⟨by simp, ⟨cs, h.spelling⟩, ⟨tail, more⟩⟩
  obtain ⟨t, part, bytes⟩ := lib.left rest n bounds
  have found : t = word := by
    apply Slice.ext
    rw [bytes, eq, length, List.take_left]
  subst t
  have fits : m.val ≤ word.val.length := by omega
  obtain ⟨off, col, addBytes, addChars, moved⟩ := pos.step size length fits
  obtain ⟨after, span⟩ := pos.next size ⟨cs, h.spelling⟩ ⟨tail, more⟩ fits moved
  refine ⟨off, col, ?_, after, span, by rw [← countEq]; exact moved⟩
  unfold suffix NumericLexer.fromIndex at start
  unfold prefixOf NumericLexer.toIndex at part
  unfold count at chars
  simp only [Lexer.next, skip, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, start, prefixRun, bne_iff_ne, ite_eq_left ne,
    ite_true, Lexer.span, part, h.nfc unicode, addBytes, core.str.Str.chars,
    chars, addChars, mark, move]

end
end Feelite.ComparisonLexer
