import Aeneas

namespace Feelite.PrefixCount

open Aeneas Aeneas.Std

noncomputable section

variable {T F : Type}

inductive Ends {I : Type} (ops : core.iter.traits.iterator.Iterator I T) : I → ℕ → Prop where
  | zero {it rest : I} (last : ops.next it = .ok (none, rest)) : Ends ops it 0
  | more {it rest : I} {b : T} {n : ℕ}
      (run : ops.next it = .ok (some b, rest)) (tail : Ends ops rest n) : Ends ops it (n + 1)

abbrev Iter (T F : Type) := core.iter.adapters.take_while.TakeWhile (core.slice.iter.Iter T) F

variable (test : core.ops.function.FnMut F T Bool) (f : F) (p : T → Bool)

def steps : core.iter.traits.iterator.Iterator (Iter T F) T where
  next := core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next
    (core.iter.traits.iterator.IteratorSliceIter T) test

def cursor (s : Slice T) (i : ℕ) : Iter T F := ⟨⟨s, i⟩, false, f⟩

variable (ok : ∀ b, test.call_mut f b = .ok (p b, f))
include ok

theorem next (s : Slice T) (i : ℕ) :
    (steps test).next (cursor f s i) =
      if h : i < s.val.length then
        if p s.val[i] then .ok (some s.val[i], cursor f s (i+1))
        else .ok (none, ⟨⟨s, i + 1⟩, true, f⟩)
      else .ok (none, cursor f s i) := by
  simp only [steps, cursor,
    core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
    core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
    Slice.len_val, Slice.length, Bool.false_eq_true, ite_false]
  split
  · simp only [Std.bind_ok, Std.uncurry_apply_pair, ok]
    rfl
  · simp only [Std.bind_ok, Std.uncurry_apply_pair]

theorem ends (s : Slice T) (i : ℕ) (xs : List T) (view : s.val.drop i = xs) :
    Ends (steps test) (cursor f s i) (xs.takeWhile p).length := by
  induction xs generalizing i with
  | nil =>
    have endOfInput : ¬ i < s.val.length := by
      have rem := congrArg List.length view
      rw [List.length_drop, List.length_nil] at rem
      omega
    exact .zero (rest := cursor f s i) (by rw [next test f p ok, dite_eq_right endOfInput])
  | cons b bs ih =>
    have available : i < s.val.length := by
      have rem := congrArg List.length view
      rw [List.length_drop, List.length_cons] at rem
      omega
    have same : s.val[i] = b := by
      have hd := congrArg List.head? view
      simpa [List.head?_drop, available] using hd
    have later : s.val.drop (i + 1) = bs := by
      rw [← List.drop_drop, view]; rfl
    by_cases accept : p b = true
    · rw [List.takeWhile_cons_of_pos accept, List.length_cons]
      refine .more (b := b) ?_ (ih _ later)
      rw [next test f p ok, dite_eq_left available, same, ite_eq_left accept]
    · rw [List.takeWhile_cons_of_neg accept, List.length_nil]
      refine .zero (rest := ⟨⟨s, i + 1⟩, true, f⟩) ?_
      rw [next test f p ok, dite_eq_left available, same, ite_eq_right accept]

end
end Feelite.PrefixCount
