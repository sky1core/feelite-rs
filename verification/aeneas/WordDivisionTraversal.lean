import WordDivisionInPlace
import WordDivisionModel
import Batteries.Tactic.OpenPrivate

namespace Feelite.WordDivisionTraversal

open Aeneas Aeneas.Std
open WordDivisionInPlace.div_word
open WordDivisionDigitExtract.div_word (divide_limb)
open WordDivisionModel
open private limb_correct from WordDivisionModel

private abbrev Iter := core.slice.iter.IterMut U64

section
variable {T : Type}

theorem flip_twice (it : ReverseWrite.Cursor T) : ReverseWrite.flip (ReverseWrite.flip it) = it := by
  cases it with
  | mk s i =>
    unfold ReverseWrite.flip
    simp only [Slice.from_val, List.reverse_reverse]
    exact congrArg (fun v => (⟨v,i⟩ : ReverseWrite.Cursor T)) (Slice.ext _ _ (Slice.from_val _ _))

private def update (i : ℕ) (z : ReverseWrite.Cursor T) (o : Option T) : ReverseWrite.Cursor T :=
  ReverseWrite.flip (match o with
    | none => ReverseWrite.flip z
    | some x => { ReverseWrite.flip z with slice := (ReverseWrite.flip z).slice.setAtNat i x })

theorem write (z : ReverseWrite.Cursor T) (low high : List T) (w q : T)
    (eq : z.slice.val = low ++ w :: high) :
    (update high.length z (some q)).slice.val = low ++ q :: high := by
  simp only [update, ReverseWrite.flip, Slice.setAtNat, Slice.from_val, eq, List.reverse_append,
    List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [List.set_append_right _ _ (by simp)]
  simp

theorem step (a : Slice T) (low high : List T) (w : T)
    (eq : a.val = low ++ w :: high) :
    ReverseWrite.next (⟨a, high.length⟩ : ReverseWrite.Cursor T) =
      .ok (some w, (⟨a, high.length + 1⟩ : ReverseWrite.Cursor T), update high.length) := by
  have rev : (ReverseWrite.flip (⟨a, high.length⟩ : ReverseWrite.Cursor T)).slice.val =
      high.reverse ++ w :: low.reverse := by
    simp [ReverseWrite.flip, eq]
  have lt : high.length < (ReverseWrite.flip (⟨a, high.length⟩ : ReverseWrite.Cursor T)).slice.len.val := by
    simpa using (show high.length < (ReverseWrite.flip (⟨a, high.length⟩ : ReverseWrite.Cursor T)).slice.val.length by
      rw [rev]; simp)
  have read : (ReverseWrite.flip (⟨a, high.length⟩ : ReverseWrite.Cursor T)).slice.val[high.length]'(by simpa using lt) = w := by
    rw [List.getElem_of_eq rev]
    simp [List.getElem_append_right]
  have active : (ReverseWrite.flip (⟨a, high.length⟩ : ReverseWrite.Cursor T)).i <
      (ReverseWrite.flip (⟨a, high.length⟩ : ReverseWrite.Cursor T)).slice.len.val := lt
  unfold ReverseWrite.next
  rw [core.slice.iter.IteratorIterMut.next, dite_eq_left active, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq]
  exact ⟨congrArg some read, flip_twice ⟨a, high.length+1⟩, by funext z x; cases x <;> rfl⟩

theorem stop (a : Slice T) :
    ReverseWrite.next (⟨a, a.val.length⟩ : ReverseWrite.Cursor T) =
      .ok (none, (⟨a, a.val.length⟩ : ReverseWrite.Cursor T), fun t _ => t) := by
  let it : ReverseWrite.Cursor T := ⟨a, a.val.length⟩
  have last : ¬ (ReverseWrite.flip it).i < (ReverseWrite.flip it).slice.len.val := by
    simp [it, ReverseWrite.flip]
  change ReverseWrite.next it = _
  rw [ReverseWrite.next, core.slice.iter.IteratorIterMut.next, dite_eq_right last, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, flip_twice, it]

end

theorem walk (d : U64) (a : Slice U64) (low high written : List U64)
    (back : Iter → Iter) (r : U64)
    (source : a.val = low ++ high) (used : divideWords high d = .ok (r, written))
    (small : r.val < d.val)
    (restore : ∀ (z : Iter) (tail : List U64), z.slice.val = tail ++ high →
      (back z).slice.val = tail ++ written) :
    ∃ t, div_word_in_place_loop ⟨a, high.length⟩ back d r = .ok t ∧
      divideWords a.val d = .ok (t.1, t.2.slice.val) := by
  induction low using List.reverseRecOn generalizing high written back r with
  | nil =>
    simp only [List.nil_append] at source
    subst high
    refine ⟨(r, back ⟨a, a.val.length⟩), ?_, ?_⟩
    · rw [div_word_in_place_loop, loop.eq_1]
      simp only [Std.uncurry_apply_pair, div_word_in_place_loop.body, stop, Std.bind_ok]
    · simpa only [restore ⟨a, a.val.length⟩ [] rfl, List.nil_append] using used
  | append_singleton low w ih =>
    simp only [List.append_assoc, List.singleton_append] at source
    obtain ⟨q, r', call, small', _⟩ := limb_correct w r d small
    have used' : divideWords (w :: high) d = .ok (r', q :: written) := by
      simp only [divideWords, used, Std.bind_ok, call, Std.uncurry_apply_pair]
    let back' := fun z => back (update high.length z (some q))
    have restore' (z : Iter) (tail : List U64) (eq : z.slice.val = tail ++ w :: high) :
        (back' z).slice.val = tail ++ q :: written := by
      have keep : (update high.length z (some q)).slice.val = (tail ++ [q]) ++ high := by
        rw [write z tail high w q eq, List.append_assoc, List.singleton_append]
      simpa only [List.append_assoc, List.singleton_append] using restore _ _ keep
    obtain ⟨t, go, done⟩ := ih (w :: high) (q :: written) back' r' source used' small' restore'
    refine ⟨t, ?_, done⟩
    rw [div_word_in_place_loop, loop.eq_1]
    simp only [Std.uncurry_apply_pair, div_word_in_place_loop.body, step a low high w source,
      Std.bind_ok, call]
    exact go

theorem result (a : Slice U64) (d : U64) (pos : 0 < d.val) :
    div_word_in_place a d = divWordModel a d := by
  obtain ⟨⟨r, it⟩, call, values⟩ :=
    walk d a a.val [] [] (fun z => z) 0#u64 (by simp) (by rw [divideWords]) pos
      (fun z _ eq => eq)
  change div_word_in_place_loop ⟨a,0⟩ (fun z => z) d 0#u64 = .ok (r,it) at call
  change divideWords a.val d = .ok (r,it.slice.val) at values
  simp only [div_word_in_place, core.slice.Slice.iter_mut, Std.bind_ok, Std.uncurry_apply_pair,
    call, divWordModel, values, dite_eq_left it.slice.property]
  exact congrArg (fun s => Result.ok (r,s)) (Slice.ext _ _ (Slice.from_val _ _).symm)

theorem agrees : Corresponds div_word_in_place := by
  intro a d r q pos h
  exact (result a d pos).trans h

theorem divide : Euclidean div_word_in_place :=
  euclidean_of_correspondence agrees

end Feelite.WordDivisionTraversal

#print axioms Feelite.WordDivisionTraversal.flip_twice
#print axioms Feelite.WordDivisionTraversal.write
#print axioms Feelite.WordDivisionTraversal.step
#print axioms Feelite.WordDivisionTraversal.stop
#print axioms Feelite.WordDivisionTraversal.walk
#print axioms Feelite.WordDivisionTraversal.result
#print axioms Feelite.WordDivisionTraversal.agrees
#print axioms Feelite.WordDivisionTraversal.divide
