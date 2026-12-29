import CountCallDispatch
import NumericBinding
import Batteries.Tactic.OpenPrivate

namespace Feelite.CountBinding

open Aeneas Aeneas.Std
open core.iter.traits.iterator (Iterator IteratorSliceIter)
open core.iter.adapters.zip (Zip)
open ScalarExtract.«syntax».forms (Formal)
open ScalarExtract.eval.builtin_binding (ArgumentMatch check_match)
open ScalarExtract.core.iter.adapters.copied (Copied)
open OperandCall.value (Collection Value)
open StackExtract.«syntax».forms (Form collection_forms)
open StackExtract.eval.builtin_binding
open StackExtract.core.iter.adapters.flatten (FlatMap)
open private one paired from NumericBinding

noncomputable section

structure Library : Prop extends NumericBinding.Library where
  noneOr : ∀ {A C : Type} (f : core.ops.function.FnOnce C A Bool) (c : C),
    StackExtract.core.option.Option.is_none_or f none c = .ok true
  firstFlat : ∀ {A B C : Type} (f : core.ops.function.FnMut C A (Slice B))
      (c : C) (a : A) (b : B) (xs : Slice A) (ys : Slice B),
    xs.val[0]? = some a → f.call_mut c a = .ok (ys, c) → ys.val[0]? = some b →
    ∃ it rest, StackExtract.core.iter.traits.iterator.Iterator.flat_map.default
      (IteratorSliceIter A) (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter B)
      f ⟨xs, 0⟩ c = .ok it ∧
      FlatMap.Insts.CoreIterTraitsIteratorIterator.next (IteratorSliceIter A)
        (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter B) f it = .ok (some b, rest)
  firstCopy : ∀ {I T : Type} (iter : Iterator I T) (copy : core.marker.Copy T) (i rest : I) (x : T),
    iter.next i = .ok (some x, rest) →
    ∃ it afterCopy, ScalarExtract.core.iter.traits.iterator.Iterator.copied.default iter copy iter i =
      .ok it ∧ Copied.Insts.CoreIterTraitsIteratorIterator.next iter copy it = .ok (some x, afterCopy)

def args (xs : Collection Value) : StackExtract.eval.BuiltinArguments :=
  ⟨one (.List xs), 16#u8, none⟩

private def row := one (Formal.List .Any)

private theorem direct (lib : Library) {I : Type} (it : Iterator I (Slice Formal))
    (v rest : I) (xs : Collection Value) (first : it.next v = .ok (some row, rest)) :
    match_candidates it (one (.List xs)) v = .ok .Accepted := by
  obtain ⟨state, copy, next⟩ := lib.copied ScalarExtract.«syntax».forms.Formal.Insts.CoreMarkerCopy row
  have fits : conforms (.List xs) (.List .Any) = .ok true := by
    simp only [conforms, Element.kind, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, lib.noneOr]
  have vx : core.slice.iter.IteratorSliceIter.next ⟨one (Value.List xs), 0⟩ =
      .ok (some (.List xs), ⟨one (.List xs), 1⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (by exact Nat.lt_succ_self 0)]
    rfl
  have h₀ := next 0 (by exact Nat.zero_le _)
  have h₁ := next 1 (by exact Nat.le_refl 1)
  rw [show row.val[0]? = some (.List .Any) from rfl] at h₀
  rw [show row.val[1]? = none from rfl] at h₁
  have size : (row.len != (one (Value.List xs)).len) = false := rfl
  have ok : massert True = .ok () := rfl
  simp only [match_candidates, first, Std.bind_ok, Std.uncurry_apply_pair, size,
    Bool.false_eq_true, not_false_eq_true, core.slice.Slice.iter, paired, ok, copy,
    Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, h₀, h₁, vx, fits]
  simp [core.option.Option.is_none]

def Checks.valid : Prop :=
  Library → ∀ (span : feelite.diagnostic.Span) (op : Str) (xs : Collection Value),
    validate_call span (.Collection (.List .Count)) op (args xs) = .ok (.Ok ())

theorem valid : Checks.valid := by
  intro lib span op xs
  let form : Form := ⟨one (toStr "list"), one row⟩
  let closure := check_collection_arguments.closure.Insts.CoreOpsFunctionFnMutTupleShared2FormShared3SliceShared4SliceFormal
  let it := FlatMap.Insts.CoreIterTraitsIteratorIterator (IteratorSliceIter Form)
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (Slice Formal)) closure
  let copy := ScalarExtract.Shared0T.Insts.CoreMarkerCopy (Slice Formal)
  obtain ⟨fm, rest, make, first⟩ := lib.firstFlat closure () form row
    collection_forms.LIST (one row) rfl rfl rfl
  obtain ⟨c, tail, copied, got⟩ := lib.firstCopy it copy fm rest row first
  have run := direct lib (Copied.Insts.CoreIterTraitsIteratorIterator it copy) c tail xs got
  dsimp only [it, copy, closure] at make copied run
  simp only [validate_call, check_collection_arguments, collection_contract, collection_forms, args,
    core.slice.Slice.iter, Std.bind_ok, make, copied, run, check_match,
    core.result.Result.Insts.CoreOpsTry.branch]

end
end Feelite.CountBinding

#print axioms Feelite.CountBinding.valid
