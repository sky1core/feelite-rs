import SumReader

namespace Feelite.ExtremumChoice

open Aeneas Aeneas.Std
open OutcomeCall.«syntax».names (Extremum)

noncomputable section

variable {T K : Type} [LinearOrder K]

def improves (dir : Extremum) (o : Ordering) : Bool :=
  match dir with
  | .Minimum => o == .lt
  | .Maximum => o == .gt

def choose (dir : Extremum) (key : T → K) (best next : T) : T :=
  if improves dir (compare (key next) (key best)) then next else best

def First (dir : Extremum) (key : T → K) (xs : List T) (best : T) : Prop :=
  ∃ before after, xs = before ++ best :: after ∧
    (∀ x ∈ before, improves dir (compare (key best) (key x)) = true) ∧
    (∀ x ∈ after, improves dir (compare (key x) (key best)) = false)

private theorem ahead (d : Extremum) (x y z : K)
    (h : improves d (compare x y) = true)
    (g : improves d (compare z y) = false) : improves d (compare x z) = true := by
  cases d <;> simp [improves, compare_lt_iff_lt, compare_gt_iff_gt] at *
  · exact lt_of_lt_of_le h g
  · exact lt_of_le_of_lt g h

private theorem beats (d : Extremum) (x y z : K)
    (h : improves d (compare x y) = true)
    (g : improves d (compare y z) = true) : improves d (compare x z) = true := by
  cases d <;> simp [improves, compare_lt_iff_lt, compare_gt_iff_gt] at *
  · exact lt_trans h g
  · exact lt_trans g h

theorem extend (d : Extremum) (key : T → K) {xs : List T} {best : T} (next : T)
    (ok : First d key xs best) :
    First d key (xs ++ [next]) (choose d key best next) := by
  obtain ⟨before, after, rfl, prev, rest⟩ := ok
  unfold choose
  split
  next h =>
    refine ⟨before ++ best :: after, [], rfl, ?_, by simp⟩
    intro x member
    rcases List.mem_append.mp member with left | right
    · exact beats d _ _ _ h (prev x left)
    rcases List.mem_cons.mp right with rfl | right
    · exact h
    exact ahead d _ _ _ h (rest x right)
  next h =>
    refine ⟨before, after ++ [next], by simp, prev, ?_⟩
    intro x member
    rcases List.mem_append.mp member with left | right
    · exact rest x left
    obtain rfl := List.mem_singleton.mp right
    exact Bool.eq_false_iff.mpr h

theorem first (d : Extremum) (key : T → K) (x : T) (xs : List T) :
    First d key (x :: xs) (xs.foldl (choose d key) x) := by
  suffices ∀ (seen : List T) best, First d key seen best →
      First d key (seen ++ xs) (xs.foldl (choose d key) best) from
    this [x] x ⟨[], [], rfl, by simp, by simp⟩
  induction xs with
  | nil => exact fun _ _ h => by simpa using h
  | cons y ys ih =>
    intro seen best h
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using
      ih (seen ++ [y]) (choose d key best y) (extend d key y h)

open OperandCall.value (Value)
open core.iter.traits.iterator (IteratorSliceIter)
open SumReader (Projection Filtered FilterOf start reader)
open IteratorItems (Yields)

def Step (d : Extremum) (key : T → K) (project : Projection T)
    (run : T → Filtered → Result T) : Prop :=
  ∀ best src item next, (reader project).iteratorInst.next src = .ok (item, next) →
    run best src = match item with
    | none => .ok best
    | some x => run (choose d key best x) next

private theorem consume {d : Extremum} {key : T → K} {project : Projection T}
    {run : T → Filtered → Result T} (step : Step d key project run)
    (best : T) (src : Filtered) (xs : List T) (reads : Yields (reader project) src xs) :
    run best src = .ok (xs.foldl (choose d key) best) := by
  induction xs generalizing best src with
  | nil =>
    obtain ⟨next, stop⟩ := reads
    exact step best src none next stop
  | cons x xs ih =>
    obtain ⟨next, read, rest⟩ := reads
    rw [step best src (some x) next read]
    exact ih _ next rest

theorem selection (d : Extremum) (key : T → K) (wrap : T → Value)
    (project : Projection T) (run : T → Filtered → Result T) (filter : FilterOf T)
    (extract : ∀ x, project.call_mut () (wrap x) = .ok (some x, ()))
    (step : Step d key project run) (best : T) (tail : Slice Value) (xs : List T)
    (all : tail.val = xs.map wrap) :
    ∃ src out, start project ⟨tail, 0⟩ = .ok src ∧ run best src = .ok out ∧ First d key (best :: xs) out := by
  obtain ⟨rel, begin, stop, more⟩ := filter project
  obtain ⟨input, made, init⟩ := begin ⟨tail, 0⟩
  have reads : Yields (reader project) input (xs.map id) := by
    apply SumReader.map_slice tail xs wrap id (reader project) input rel all init stop
    intro it cur after x valid item
    exact more _ _ _ _ _ valid item (extract x)
  rw [List.map_id] at reads
  exact ⟨input, _, made, consume step best input xs reads, first d key best xs⟩

end
end Feelite.ExtremumChoice
