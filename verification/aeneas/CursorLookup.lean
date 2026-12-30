import CursorRead

namespace Feelite.TokenCursor

open Aeneas Aeneas.Std
open AtomExtract.«syntax».token (CompileTokens Token)

noncomputable section

abbrev fallback := CompileTokens.read.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Token

structure Access : Prop where
  present : ∀ (found : Token) t,
    AtomExtract.core.option.Option.unwrap_or_else fallback (some found) t = .ok found
  absent : ∀ t, AtomExtract.core.option.Option.unwrap_or_else fallback none t =
    fallback.call_once t ()
  last : ∀ s : Slice Token, AtomExtract.core.slice.Slice.last s = .ok s.val.getLast?

theorem lookup (lib : Access) : Lookup := by
  intro t i tok seen
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Token)
      (alloc.vec.Vec.deref t.tokens) i = .ok t.tokens.val[i.val]? := by
    change Result.ok ((alloc.vec.Vec.deref t.tokens)[i]?) = _
    rw [Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, Slice.from_val]
  simp only [CompileTokens.read, CompileTokens.readShared, get, Std.bind_ok]
  split at seen
  · rw [seen]
    exact lib.present _ _
  next outside =>
    have absent : t.tokens.val[i.val]? = none := List.getElem?_eq_none (by omega)
    rw [absent]
    refine (lib.absent t).trans ?_
    have endOfInput : AtomExtract.core.slice.Slice.last (alloc.vec.Vec.deref t.tokens) =
        .ok (some tok) := by
      rw [lib.last]
      rw [alloc.vec.Vec.deref, Slice.from_val, List.getLast?_eq_getElem?, seen]
    simp only [fallback, CompileTokens.read.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Token,
      CompileTokens.read.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Token.call_once, endOfInput,
      Std.bind_ok]
    rfl

end
end Feelite.TokenCursor
