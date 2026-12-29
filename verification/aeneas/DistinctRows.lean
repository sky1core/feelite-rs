import Std

namespace Feelite.DistinctRows
variable {α σ β ε : Type}
abbrev Row (α : Type) := Nat × α

def Seen (r : α → α → Prop) (xs : List α) (x : α) : Prop :=
  ∃ y ∈ xs, r x y

theorem seen_cons (r : α → α → Prop) (xs : List α) (a x : α) :
    Seen r (a :: xs) x ↔ r x a ∨ Seen r xs x := by
  simp only [Seen, List.mem_cons]
  constructor
  · rintro ⟨y, h | h, hr⟩
    · exact Or.inl (h ▸ hr)
    · exact Or.inr ⟨y, h, hr⟩
  · rintro (h | ⟨y, hm, hr⟩)
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr hm, hr⟩

theorem seen_extend_duplicate (r : α → α → Prop) (he : Equivalence r)
    (xs : List α) (a : α) (h : Seen r xs a) (x : α) :
    Seen r (a :: xs) x ↔ Seen r xs x := by
  rw [seen_cons]
  constructor
  · rintro (hxa | hseen)
    · obtain ⟨y, hy, hay⟩ := h
      exact ⟨y, hy, he.trans hxa hay⟩
    · exact hseen
  · exact Or.inr

structure Index (r : α → α → Prop) (σ : Type) where
  contains : σ → α → Prop
  empty : σ
  empty_false : ∀ x, ¬ contains empty x
  insert : σ → α → Bool × σ
  fresh : ∀ s x, (insert s x).1 = true ↔ ¬ contains s x
  saved : ∀ s x q, contains (insert s x).2 q ↔ r q x ∨ contains s q

def Covers {r : α → α → Prop} (I : Index r σ) (s : σ) (seen : List α) :=
  ∀ q, I.contains s q ↔ Seen r seen q

theorem covers_empty {r : α → α → Prop} (I : Index r σ) :
    Covers I I.empty [] := by
  intro q
  simp [Seen, I.empty_false]

theorem covers_insert {r : α → α → Prop} (I : Index r σ) (s : σ)
    (seen : List α) (a : α) (h : Covers I s seen) :
    Covers I (I.insert s a).2 (a :: seen) := by
  intro q
  rw [I.saved, h q, seen_cons]

theorem covers_skip {r : α → α → Prop} (I : Index r σ) (he : Equivalence r)
    (s : σ) (seen : List α) (a : α) (h : Covers I s seen)
    (dup : I.contains s a) : Covers I s (a :: seen) := by
  intro q
  exact (h q).trans (seen_extend_duplicate r he seen a ((h a).mp dup) q).symm

def indexed {r : α → α → Prop} (I : Index r σ) :
    σ → Nat → List α → List (Row α)
  | _, _, [] => []
  | s, i, a :: tail =>
    let (fresh, t) := I.insert s a
    if fresh then (i, a) :: indexed I t (i + 1) tail else indexed I t (i + 1) tail

def specification (r : α → α → Prop) [DecidableRel r] :
    List α → Nat → List α → List (Row α)
  | _, _, [] => []
  | seen, i, a :: tail =>
    let rest := specification r (a :: seen) (i + 1) tail
    if seen.any (r a ·) then rest else (i, a) :: rest

theorem any_seen (r : α → α → Prop) [DecidableRel r] (seen : List α) (a : α) :
    seen.any (r a ·) = true ↔ Seen r seen a := by
  simp [Seen, List.any_eq_true]

theorem indexed_correct {r : α → α → Prop} [DecidableRel r]
    (I : Index r σ) (s : σ) (seen : List α) (i : Nat) (rows : List α)
    (hc : Covers I s seen) : indexed I s i rows = specification r seen i rows := by
  induction rows generalizing s seen i with
  | nil => rfl
  | cons a tail ih =>
    have next := ih (I.insert s a).2 (a :: seen) (i + 1) (covers_insert I s seen a hc)
    have h : (I.insert s a).1 = true ↔ ¬ Seen r seen a :=
      (I.fresh s a).trans (not_congr (hc a))
    cases hb : (I.insert s a).1 with
    | false =>
      have hs : Seen r seen a := Classical.byContradiction (fun hn => by
        have he := h.mpr hn
        rw [hb] at he
        exact Bool.noConfusion he)
      simp [indexed, specification, hb, (any_seen r seen a).mpr hs, ← next]
    | true =>
      have hs : ¬ Seen r seen a := h.mp hb
      have hf : seen.any (r a ·) = false := by
        cases ht : seen.any (r a ·)
        · rfl
        · exact False.elim (hs ((any_seen r seen a).mp ht))
      simp [indexed, specification, hb, hf, ← next]

theorem index_lower_bound (r : α → α → Prop) [DecidableRel r]
    (rows : List α) (seen : List α) (i k : Nat) (x : α)
    (h : (k,x) ∈ specification r seen i rows) : i ≤ k := by
  induction rows generalizing seen i with
  | nil => simp [specification] at h
  | cons a tail ih =>
    simp only [specification] at h
    split at h
    · have h' := ih (a :: seen) (i+1) h
      omega
    · rcases List.mem_cons.mp h with he | ht
      · rw [(Prod.mk.inj he).1]
        omega
      · have h' := ih (a :: seen) (i+1) ht
        omega

theorem strictly_ordered (r : α → α → Prop) [DecidableRel r]
    (rows : List α) (seen : List α) (i : Nat) :
    (specification r seen i rows).Pairwise (fun a b => a.1 < b.1) := by
  induction rows generalizing seen i with
  | nil => simp [specification]
  | cons a tail ih =>
    simp only [specification]
    split
    · exact ih (a :: seen) (i+1)
    · apply List.Pairwise.cons _ (ih (a :: seen) (i+1))
      rintro ⟨k,x⟩ h
      have := index_lower_bound r tail (a :: seen) (i+1) k x h
      exact this

theorem index_membership {r : α → α → Prop} [DecidableRel r]
    (seen : List α) (i : Nat) (rows : List α) (j : Nat) (x : α) :
    (i + j, x) ∈ specification r seen i rows ↔
      rows[j]? = some x ∧ ¬ Seen r ((rows.take j).reverse ++ seen) x := by
  induction rows generalizing seen i j with
  | nil => simp [specification]
  | cons a tail ih =>
    simp only [specification]
    cases hj : seen.any (r a ·) with
    | false =>
      have hn : ¬ Seen r seen a := fun h => by
        have h' := (any_seen r seen a).mpr h
        rw [hj] at h'
        exact Bool.noConfusion h'
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq]
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq,
          List.take_zero, List.reverse_nil, List.nil_append, true_and]
        constructor
        · rintro (rfl | ht)
          · exact ⟨rfl, hn⟩
          · have := index_lower_bound r tail (a :: seen) (i+1) i x ht
            omega
        · exact fun h => Or.inl h.1.symm
      | succ j =>
        have same : i + (j+1) = i+1+j := by omega
        have neq : ¬ i+1+j = i := by omega
        simp [neq, same, ih, List.reverse_cons, List.append_assoc]
    | true =>
      have hs := (any_seen r seen a).mp hj
      simp only [ite_true]
      cases j with
      | zero =>
        constructor
        · intro ht
          have := index_lower_bound r tail (a :: seen) (i+1) (i+0) x ht
          omega
        · simp only [List.getElem?_cons_zero, Option.some.injEq, List.take_zero,
             List.reverse_nil, List.nil_append]
          rintro ⟨rfl, hn⟩
          exact False.elim (hn hs)
      | succ j =>
        have same : i + (j+1) = i+1+j := by omega
        simp [same, ih, List.reverse_cons, List.append_assoc]

def pushSeq (push : β → α → Except ε β) : β → List (Row α) → Except ε β
  | b, [] => .ok b
  | b, (_, x) :: tail =>
    match push b x with
    | .error e => .error e
    | .ok b' => pushSeq push b' tail

def stream {r : α → α → Prop} (I : Index r σ) (push : β → α → Except ε β) :
    σ → β → Nat → List α → Except ε β
  | _, b, _, [] => .ok b
  | s, b, i, a :: tail =>
    let (fresh, t) := I.insert s a
    if fresh then
      match push b a with
      | .error e => .error e
      | .ok b' => stream I push t b' (i+1) tail
    else stream I push t b (i+1) tail

theorem stream_indexed {r : α → α → Prop} (I : Index r σ) (push : β → α → Except ε β)
    (rows : List α) (s : σ) (b : β) (i : Nat) :
    stream I push s b i rows = pushSeq push b (indexed I s i rows) := by
  induction rows generalizing s b i with
  | nil => rfl
  | cons a tail ih =>
    simp only [stream, indexed]
    split
    · simp only [pushSeq]
      split
      · rfl
      · exact ih _ _ _
    · exact ih _ _ _

theorem stream_flatten_correct {r : α → α → Prop} [DecidableRel r] (I : Index r σ)
    (push : β → α → Except ε β) (b : β) (args : List (List α)) :
    stream I push I.empty b 0 args.flatten =
      pushSeq push b (specification r [] 0 args.flatten) := by
  rw [stream_indexed, indexed_correct I I.empty [] 0 args.flatten (covers_empty I)]

theorem push_first_error (push : β → α → Except ε β) (b b' : β)
    (before after : List (Row α)) (j : Nat) (x : α) (e : ε)
    (hp : pushSeq push b before = .ok b') (he : push b' x = .error e) :
    pushSeq push b (before ++ (j,x) :: after) = .error e := by
  induction before generalizing b with
  | nil =>
    simp [pushSeq] at hp
    simp [pushSeq, hp, he]
  | cons p tail ih =>
    cases h : push b p.2 with
    | error e' => simp [pushSeq, h] at hp
    | ok c =>
      have ht : pushSeq push c tail = .ok b' := by simpa [pushSeq, h] using hp
      simpa [pushSeq, h] using ih c ht

theorem first_index_iff {r : α → α → Prop} [DecidableRel r]
    (I : Index r σ) (rows : List α) (j : Nat) (x : α) :
    (j, x) ∈ indexed I I.empty 0 rows ↔
      rows[j]? = some x ∧ ¬ Seen r (rows.take j) x := by
  have hrev : Seen r (rows.take j).reverse x ↔ Seen r (rows.take j) x := by
    simp [Seen]
  rw [indexed_correct I I.empty [] 0 rows (covers_empty I)]
  simpa [hrev] using index_membership (r := r) [] 0 rows j x

theorem preserves_input_order {r : α → α → Prop} [DecidableRel r]
    (I : Index r σ) (rows : List α) :
    (indexed I I.empty 0 rows).Pairwise (fun a b => a.1 < b.1) := by
  rw [indexed_correct I I.empty [] 0 rows (covers_empty I)]
  exact strictly_ordered r rows [] 0

def witnessIndex (r : α → α → Prop) [DecidableRel r] (he : Equivalence r) :
    Index r (List α) where
  contains xs x := Seen r xs x
  empty := []
  empty_false := by simp [Seen]
  insert xs x := if xs.any (r x ·) then (false,xs) else (true,x::xs)
  fresh := by
    intro s x
    cases h : s.any (r x ·) with
    | false =>
      have hn : ¬ Seen r s x := fun hs => by
        have hh := (any_seen r s x).mpr hs
        rw [h] at hh
        exact Bool.noConfusion hh
      simp [hn]
    | true => simp [(any_seen r s x).mp h]
  saved := by
    intro s x q
    cases h : s.any (r x ·) with
    | false => simp [seen_cons]
    | true =>
      simp only [ite_true]
      exact (seen_extend_duplicate r he s x ((any_seen r s x).mp h) q).symm.trans
        (seen_cons r s x q)

#print axioms first_index_iff
#print axioms preserves_input_order
#print axioms indexed_correct
#print axioms index_membership
#print axioms stream_flatten_correct
#print axioms push_first_error
end Feelite.DistinctRows
