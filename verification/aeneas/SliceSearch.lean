import Aeneas

namespace Feelite.SliceSearch

open Aeneas Aeneas.Std

abbrev Iter (T : Type) := core.slice.iter.Iter T
abbrev Test (T : Type) := core.ops.function.FnMut Unit T Bool
abbrev Find (T : Type) := Test T → Iter T → Unit → Result (Option Usize × Iter T)

variable {T : Type}

def Last (test : T → Bool) (xs : List T) : Option Usize → Prop
  | none => ∀ w ∈ xs, test w = false
  | some i => ∃ before word after, xs = before ++ word :: after ∧
      i.val = before.length ∧ test word = true ∧ ∀ w ∈ after, test w = false

def LastIndex (find : Find T) : Prop :=
  ∀ (p : Test T) (test : T → Bool), (∀ w, p.call_mut () w = .ok (test w, ())) →
    ∀ s : Slice T, ∃ i rest, find p ⟨s, 0⟩ () = .ok (i, rest) ∧ Last test s.val i

private theorem later {test : T → Bool} {before after before' after' : List T} {word word' : T}
    (shape : before ++ word :: after = before' ++ word' :: after')
    (rest : ∀ w ∈ after, test w = false) (hit : test word' = true) :
    before'.length ≤ before.length := by
  apply Nat.le_of_not_lt
  intro lt
  have tail : (before ++ word :: after).drop (before.length + 1) = after := by
    rw [← List.singleton_append, ← List.append_assoc]
    exact List.drop_left' (by simp)
  rw [shape, List.drop_append_of_le_length lt] at tail
  have : test word' = false := rest word' (by rw [← tail]; simp)
  rw [hit] at this
  contradiction

theorem Last.unique {test : T → Bool} {xs : List T} {i j : Option Usize}
    (hi : Last test xs i) (hj : Last test xs j) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      obtain ⟨_, word, _, shape, _, hit, _⟩ := hj
      have := hi word (by simp [shape])
      rw [hit] at this
      contradiction
  | some i =>
    cases j with
    | none =>
      obtain ⟨_, word, _, shape, _, hit, _⟩ := hi
      have := hj word (by simp [shape])
      rw [hit] at this
      contradiction
    | some j =>
      obtain ⟨before, word, after, shape, index, hit, rest⟩ := hi
      obtain ⟨before', word', after', shape', index', hit', rest'⟩ := hj
      have le := later (shape.symm.trans shape') rest hit'
      have ge := later (shape'.symm.trans shape) rest' hit
      exact congrArg some (UScalar.eq_of_val_eq (by omega))

def trailing (test : T → Bool) (xs : List T) : Nat :=
  (xs.reverse.takeWhile fun w => !test w).length

theorem Last.trailing_none {test : T → Bool} {xs : List T} (h : Last test xs none) :
    trailing test xs = xs.length := by
  have all := List.takeWhile_append_of_pos (p := fun w => !test w) (l₁ := xs.reverse) (l₂ := [])
    fun w hw => by simp [h w (List.mem_reverse.mp hw)]
  simp only [List.append_nil, List.takeWhile_nil] at all
  rw [trailing, all, List.length_reverse]

theorem Last.trailing_some {test : T → Bool} {xs : List T} {i : Usize} (h : Last test xs (some i)) :
    i.val + 1 + trailing test xs = xs.length := by
  obtain ⟨before, word, after, shape, index, hit, rest⟩ := h
  rw [trailing, shape, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    List.takeWhile_append_of_pos fun w hw => by simp [rest w (List.mem_reverse.mp hw)],
    List.takeWhile_cons_of_neg (by simp [hit])]
  simp [index]
  omega

structure FromBack (skip : T → Prop) [DecidablePred skip]
    (back : Nat → Iter T → Result (Option Usize × Iter T)) : Prop where
  start : ∀ it, back 0 it = .ok (none, it)
  step : ∀ n it x rest, core.slice.iter.IteratorSliceIter.next_back it = .ok (some x, rest) →
    back (n + 1) it = if skip x then back n rest
      else .ok (some (Usize.ofNatCore rest.slice.val.length (by scalar_tac)), rest)

theorem walk (test : T → Bool) {skip : T → Prop} [DecidablePred skip]
    (skips : ∀ x, skip x ↔ test x = false) {back : Nat → Iter T → Result (Option Usize × Iter T)}
    (walks : FromBack skip back) (s : Slice T) :
    ∃ i rest, back s.val.length ⟨s, 0⟩ = .ok (i, rest) ∧ Last test s.val i ∧
      rest.slice.val = s.val.take ((i.map (·.val)).getD 0) ∧ rest.i = 0 := by
  suffices ∀ (xs : List T) (s : Slice T), s.val = xs →
      ∃ i rest, back xs.length ⟨s, 0⟩ = .ok (i, rest) ∧ Last test xs i ∧
        rest.slice.val = xs.take ((i.map (·.val)).getD 0) ∧ rest.i = 0 from this s.val s rfl
  intro xs
  induction xs using List.reverseRecOn with
  | nil => exact fun s shape => ⟨none, _, walks.start _, by simp [Last], by simp [shape], rfl⟩
  | append_singleton xs x ih =>
    intro s shape
    let pre : Slice T := Slice.from xs (by
      have size := s.property
      rw [shape, List.length_append, List.length_singleton] at size
      omega)
    have next : core.slice.iter.IteratorSliceIter.next_back ⟨s, 0⟩ =
        .ok (some x, ⟨pre, 0⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next_back
      have len : s.val.length = xs.length + 1 := by simp [shape]
      rw [dite_eq_left (by simp [len])]
      simp [Slice.getElem_Nat_eq, List.getElem_append_right, shape, pre]
    rw [List.length_append, List.length_singleton, walks.step _ _ _ _ next]
    by_cases skipped : skip x
    · obtain ⟨i, rest, run, hit, taken, start⟩ := ih pre (Slice.from_val _ _)
      have miss : ∀ w ∈ [x], test w = false := by simpa using (skips x).mp skipped
      refine ⟨i, rest, by rw [ite_eq_left skipped]; exact run, ?_, ?_, start⟩
      · cases i with
        | none => exact fun w mem => (List.mem_append.mp mem).elim (hit w) (miss w)
        | some i =>
          obtain ⟨before, word, after, eq, index, found, rest⟩ := hit
          exact ⟨before, word, after ++ [x], by simp [eq], index, found,
            fun w mem => (List.mem_append.mp mem).elim (rest w) (miss w)⟩
      · rw [taken, List.take_append_of_le_length]
        cases i with
        | none => exact Nat.zero_le _
        | some i =>
          obtain ⟨before, word, after, eq, index, _⟩ := hit
          simp only [Option.map_some, Option.getD_some, index, eq, List.length_append,
            List.length_cons]
          omega
    · refine ⟨some (Usize.ofNatCore pre.val.length (by scalar_tac)), ⟨pre, 0⟩,
        ite_eq_right skipped, ⟨xs, x, [], rfl, ?_, ?_, by simp⟩, ?_, rfl⟩
      · change pre.val.length = xs.length
        rw [Slice.from_val]
      · simpa [skips x] using skipped
      · simp only [Option.map_some, Option.getD_some, Usize.ofNatCore_val_eq]
        rw [Slice.from_val, List.take_left]

theorem agrees {find : Find T} (search : LastIndex find) (p : Test T) (test : T → Bool)
    (call : ∀ x, p.call_mut () x = .ok (test x, ())) {skip : T → Prop} [DecidablePred skip]
    (skips : ∀ x, skip x ↔ test x = false) {back : Nat → Iter T → Result (Option Usize × Iter T)}
    (walks : FromBack skip back) (s : Slice T) {i : Option Usize} {rest₀ : Iter T}
    (model : back s.val.length ⟨s, 0⟩ = .ok (i, rest₀)) :
    ∃ rest, find p ⟨s, 0⟩ () = .ok (i, rest) := by
  obtain ⟨j, rest, run, found⟩ := search p test call s
  obtain ⟨k, next, walked, last, _⟩ := walk test skips walks s
  rw [model] at walked
  simp only [Result.ok.injEq, Prod.mk.injEq] at walked
  rw [walked.1, ← Last.unique found last]
  exact ⟨rest, run⟩

def nonzeroFromBack : Nat → Iter U64 → Result (Option Usize × Iter U64)
  | 0, it => .ok (none, it)
  | remaining + 1, it => do
    let (item, rest) ← core.slice.iter.IteratorSliceIter.next_back it
    match item with
    | none => .ok (none, rest)
    | some word =>
      if word.val = 0 then nonzeroFromBack remaining rest
      else
        let index := Usize.ofNatCore rest.slice.val.length (by scalar_tac)
        .ok (some index, rest)

theorem nonzeroFromBack_walks : FromBack (fun word : U64 => word.val = 0) nonzeroFromBack :=
  ⟨fun _ => rfl, fun _ _ _ _ next => by rw [nonzeroFromBack, next, Std.bind_ok]; rfl⟩

theorem nonzeroFromBack_ok : ∀ (n : Nat) (it : Iter U64), ∃ r, nonzeroFromBack n it = .ok r
  | 0, _ => ⟨_, rfl⟩
  | n + 1, it => by
    obtain ⟨⟨item, rest⟩, step⟩ : ∃ r, core.slice.iter.IteratorSliceIter.next_back it = .ok r := by
      unfold core.slice.iter.IteratorSliceIter.next_back
      split <;> exact ⟨_, rfl⟩
    rw [nonzeroFromBack, step, Std.bind_ok]
    cases item with
    | none => exact ⟨_, rfl⟩
    | some word =>
      change ∃ r, (if word.val = 0 then nonzeroFromBack n rest
        else .ok (some (Usize.ofNatCore rest.slice.val.length (by scalar_tac)), rest)) = .ok r
      split
      · exact nonzeroFromBack_ok n rest
      · exact ⟨_, rfl⟩

def model {P : Type} (p : core.ops.function.FnMut P T Bool) :
    Nat → Iter T → P → Result (Option Usize × Iter T)
  | 0, it, _ => .ok (none, it)
  | n + 1, it, state => do
    let (item, rest) ← core.slice.iter.IteratorSliceIter.next_back it
    match item with
    | none => .ok (none, rest)
    | some x =>
      let (found, next) ← p.call_mut state x
      if found then .ok (some (Usize.ofNatCore rest.slice.val.length (by scalar_tac)), rest)
      else model p n rest next

theorem model_satisfies : LastIndex (T := T) fun p it state => model p it.slice.val.length it state := by
  intro p test call s
  have walks : FromBack (fun x => test x = false) (fun n it => model p n it ()) := by
    refine ⟨fun _ => rfl, fun n it x rest next => ?_⟩
    rw [model, next, Std.bind_ok]
    change Std.bind (p.call_mut () x) _ = _
    rw [call, Std.bind_ok]
    cases test x <;> rfl
  obtain ⟨i, rest, run, last, _⟩ := walk test (fun _ => Iff.rfl) walks s
  exact ⟨i, rest, run, last⟩

theorem val_zero_iff_bne_false (w : U64) : w.val = 0 ↔ (w != 0#u64) = false := by
  simp [UScalar.eq_equiv]

theorem model_nonzero (p : Test U64) (call : ∀ w, p.call_mut () w = .ok (w != 0#u64, ())) :
    ∀ n it, model p n it () = nonzeroFromBack n it
  | 0, _ => rfl
  | n + 1, it => by
    rw [model, nonzeroFromBack]
    congr 1
    funext pair
    obtain ⟨item, rest⟩ := pair
    cases item with
    | none => rfl
    | some w =>
      change Std.bind (p.call_mut () w) _ = _
      rw [call, Std.bind_ok]
      let index := Usize.ofNatCore rest.slice.val.length (by scalar_tac)
      change (if (w != 0#u64) = true then .ok (some index, rest) else model p n rest ()) =
        if w.val = 0 then nonzeroFromBack n rest else .ok (some index, rest)
      by_cases zero : w.val = 0
      · simp only [zero, (val_zero_iff_bne_false w).mp zero, Bool.false_eq_true, ↓reduceIte]
        exact model_nonzero p call n rest
      · have found : (w != 0#u64) = true := by
          simpa using mt (val_zero_iff_bne_false w).mpr zero
        simp only [zero, found, ↓reduceIte]

theorem nonzeroFromBack_used (f : Option Usize → Result Usize) {bound : Nat}
    (absent : f none = .ok 0#usize)
    (present : ∀ i : Usize, i.val < bound → f (some i) = i + 1#usize)
    (s : Slice U64) (hmax : s.val.length ≤ bound) :
    ∃ u, Std.bind (nonzeroFromBack s.val.length ⟨s, 0⟩) (fun (o, _) => f o) = .ok u ∧
      u.val ≤ s.val.length ∧ s.val.drop u.val = List.replicate (s.val.length - u.val) 0#u64 ∧
      ∀ last, (s.val.take u.val).getLast? = some last → last.val ≠ 0 := by
  obtain ⟨i, rest, run, hit, _⟩ :=
    walk (· != 0#u64) val_zero_iff_bne_false nonzeroFromBack_walks s
  rw [run, Std.bind_ok]
  cases i with
  | none =>
    refine ⟨0#usize, absent, Nat.zero_le _, ?_, by simp⟩
    change s.val.drop 0 = List.replicate (s.val.length - 0) 0#u64
    rw [List.drop_zero, List.eq_replicate_iff]
    exact ⟨by simp, fun w mem => by simpa using hit w mem⟩
  | some i =>
    obtain ⟨before, word, after, shape, index, found, zeros⟩ := hit
    have split : s.val = (before ++ [word]) ++ after := by simp [shape]
    have length : s.val.length = before.length + 1 + after.length := by
      simp only [split, List.length_append, List.length_singleton]
    have add := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
    obtain ⟨u, sum, value⟩ : ∃ u : Usize, i + 1#usize = Result.ok u ∧ u.val = before.length + 1 := by
      cases h : i + 1#usize with
      | ret u => rw [h] at add; exact ⟨u, rfl, by simpa [index] using (WP.spec_ok u).1 add⟩
      | vis _ _ => rw [h] at add; simp only [WP.spec_vis] at add
      | div => rw [h] at add; simp only [WP.spec_div] at add
    refine ⟨u, (present i (by omega)).trans sum, by omega, ?_, ?_⟩
    · rw [value, split, List.drop_left' (by simp), List.eq_replicate_iff]
      exact ⟨by simp only [List.length_append, List.length_singleton]; omega,
        fun w mem => by simpa using zeros w mem⟩
    · rw [value, split, List.take_left' (by simp)]
      intro last hl
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at hl
      subst hl
      have nonzero : (word != 0#u64) = true := found
      exact fun zero => by rw [(val_zero_iff_bne_false _).mp zero] at nonzero; contradiction

end Feelite.SliceSearch

#print axioms Feelite.SliceSearch.Last.unique
#print axioms Feelite.SliceSearch.walk
#print axioms Feelite.SliceSearch.agrees
#print axioms Feelite.SliceSearch.nonzeroFromBack_walks
#print axioms Feelite.SliceSearch.nonzeroFromBack_ok
#print axioms Feelite.SliceSearch.model_satisfies
#print axioms Feelite.SliceSearch.val_zero_iff_bne_false
#print axioms Feelite.SliceSearch.model_nonzero
#print axioms Feelite.SliceSearch.nonzeroFromBack_used
