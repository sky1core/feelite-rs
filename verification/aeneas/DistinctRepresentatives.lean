import DistinctTraversal

open Std
namespace Feelite.DistinctRepresentatives

variable {α σ β ε ρ : Type}

def cmp (key : α → DistinctOrder.Tree) (x y : α) : Ordering :=
  DistinctTraversal.index (key x) (key y)

def Same (key : α → DistinctOrder.Tree) (x y : α) : Prop :=
  DistinctOrder.Ident (key x) (key y)

theorem cmp_eq (key : α → DistinctOrder.Tree) (x y : α) :
    cmp key x y = .eq ↔ Same key x y := DistinctTraversal.index_identity _ _

instance (key : α → DistinctOrder.Tree) : DecidableRel (Same key) := fun a b =>
  decidable_of_iff (cmp key a b = .eq) (cmp_eq key a b)

theorem same_equivalence (key : α → DistinctOrder.Tree) : Equivalence (Same key) :=
  ⟨fun _ => DistinctOrder.ident_equivalence.refl _,
   fun h => DistinctOrder.ident_equivalence.symm h,
   fun h j => DistinctOrder.ident_equivalence.trans h j⟩

theorem cmp_swap (key : α → DistinctOrder.Tree) (a b : α) :
    cmp key a b = (cmp key b a).swap := by
  simpa [cmp,DistinctTraversal.index_exact] using DistinctOrder.index_swap (key a) (key b)

theorem cmp_total (key : α → DistinctOrder.Tree) (a b : α) :
    cmp key a b = .lt ∨ Same key a b ∨ cmp key b a = .lt := by
  simpa [cmp,Same,DistinctTraversal.index_exact] using DistinctOrder.totality (key a) (key b)

theorem cmp_strict_trans (key : α → DistinctOrder.Tree) (a b c : α)
    (h : cmp key a b = .lt) (j : cmp key b c = .lt) : cmp key a c = .lt := by
  simp only [cmp,DistinctTraversal.index_exact] at *
  exact DistinctOrder.strict_trans _ _ _ h j

theorem cmp_strict_asymm (key : α → DistinctOrder.Tree) (a b : α) (h : cmp key a b = .lt) :
    cmp key b a ≠ .lt := by
  simp only [cmp,DistinctTraversal.index_exact] at *
  exact DistinctOrder.strict_asymm _ _ h

theorem cmp_antisymm_classes (key : α → DistinctOrder.Tree) (a b : α)
    (h : (cmp key a b).isLE) (j : (cmp key b a).isLE) : Same key a b := by
  simp only [cmp,Same,DistinctTraversal.index_exact] at *
  exact DistinctOrder.antisymm _ _ h j

def lift (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ) :
    DistinctRows.Index (Same key) σ where
  contains := I.contains
  empty := I.empty
  empty_false := I.empty_false
  insert := I.insert
  fresh := I.fresh
  saved s b a := by rw [I.saved,cmp_eq]

def select (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ) (args : List (List α)) :
    List (DistinctRows.Row α) :=
  DistinctRows.indexed (lift key I) I.empty 0 args.flatten

theorem select_iff (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ) (args : List (List α))
    (i : Nat) (x : α) :
    (i,x) ∈ select key I args ↔
      args.flatten[i]? = some x ∧ ¬ DistinctRows.Seen (Same key) (args.flatten.take i) x := by
  exact DistinctRows.first_index_iff (lift key I) args.flatten i x

theorem source_order (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ) (args : List (List α)) :
    (select key I args).Pairwise (fun a b => a.1 < b.1) :=
  DistinctRows.preserves_input_order (lift key I) args.flatten

theorem seen_earlier (key : α → DistinctOrder.Tree) (rows : List α) (j : Nat) (x : α) :
    DistinctRows.Seen (Same key) (rows.take j) x ↔
      ∃ i < j, ∃ y, rows[i]? = some y ∧ Same key x y := by
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hy
    rw [List.getElem?_take] at hi
    split at hi
    · rename_i h
      exact ⟨i,h,y,hi,hxy⟩
    · contradiction
  · rintro ⟨i,hi,y,hy,hxy⟩
    have h := List.getElem?_take_of_lt (l:=rows) hi
    exact ⟨y,List.mem_of_getElem? (h.trans hy),hxy⟩

theorem earliest_exists (key : α → DistinctOrder.Tree) (rows : List α)
    (j : Nat) (x : α) (hx : rows[j]? = some x) :
    ∃ i ≤ j, ∃ y, rows[i]? = some y ∧ Same key x y ∧
      ¬ DistinctRows.Seen (Same key) (rows.take i) y := by
  induction j using Nat.strongRecOn generalizing x with
  | ind j ih =>
    by_cases earlier : DistinctRows.Seen (Same key) (rows.take j) x
    · obtain ⟨k,hk,z,hz,hxz⟩ := (seen_earlier key rows j x).mp earlier
      obtain ⟨i,hi,y,hy,hzy,first⟩ := ih k hk z hz
      exact ⟨i,Nat.le_trans hi (Nat.le_of_lt hk),y,hy,(same_equivalence key).trans hxz hzy,first⟩
    · exact ⟨j,Nat.le_refl _,x,hx,(same_equivalence key).refl x,earlier⟩

theorem one_original_for_each_class (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ)
    (args : List (List α)) (j : Nat) (x : α) (hx : args.flatten[j]? = some x) :
    ∃ p : DistinctRows.Row α,
      p ∈ select key I args ∧ p.1 ≤ j ∧ Same key x p.2 ∧
      ∀ q ∈ select key I args, Same key x q.2 → q = p := by
  obtain ⟨i,hi,y,hy,hxy,first⟩ := earliest_exists key args.flatten j x hx
  refine ⟨(i,y),(select_iff key I args i y).mpr ⟨hy,first⟩,hi,hxy,?_⟩
  rintro ⟨k,z⟩ hq hxz
  obtain ⟨hz,hfirst⟩ := (select_iff key I args k z).mp hq
  have he := same_equivalence key
  rcases Nat.lt_trichotomy k i with h | h | h
  · exact False.elim (first ((seen_earlier key args.flatten i y).mpr
      ⟨k,h,z,hz,he.trans (he.symm hxy) hxz⟩))
  · subst k
    have he' : z = y := Option.some.inj (hz.symm.trans hy)
    subst z
    rfl
  · exact False.elim (hfirst ((seen_earlier key args.flatten k z).mpr
      ⟨i,h,y,hy,he.trans (he.symm hxz) hxy⟩))

def evaluate (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ)
    (push : β → α → Except ε β) (initial : β) (args : List (List α)) : Except ε β :=
  DistinctRows.stream (lift key I) push I.empty initial 0 args.flatten

theorem actual_originals_pushed (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ)
    (push : β → α → Except ε β) (initial : β) (args : List (List α)) :
    evaluate key I push initial args =
      DistinctRows.pushSeq push initial (select key I args) :=
  DistinctRows.stream_indexed (lift key I) push args.flatten I.empty initial 0

theorem push_error_exists (push : β → α → Except ε β)
    (b : β) (xs : List (DistinctRows.Row α)) (e : ε)
    (h : DistinctRows.pushSeq push b xs = .error e) :
    ∃ pre post p b', xs = pre ++ p :: post ∧
      DistinctRows.pushSeq push b pre = .ok b' ∧ push b' p.2 = .error e := by
  induction xs generalizing b with
  | nil => simp [DistinctRows.pushSeq] at h
  | cons p xs ih =>
    cases he : push b p.2 with
    | error err =>
      have he' : err = e := by simpa [DistinctRows.pushSeq,he] using h
      exact ⟨[],xs,p,b,rfl,rfl,he.trans (congrArg Except.error he')⟩
    | ok b' =>
      have h' : DistinctRows.pushSeq push b' xs = .error e := by
        simpa [DistinctRows.pushSeq,he] using h
      obtain ⟨pre,post,p',c,hs,hpre,herr⟩ := ih b' h'
      exact ⟨p::pre,post,p',c,by simp [hs], by simpa [DistinctRows.pushSeq,he] using hpre,herr⟩

theorem first_push_error_iff (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ)
    (push : β → α → Except ε β) (initial : β) (args : List (List α)) (e : ε) :
    evaluate key I push initial args = .error e ↔
      ∃ pre post p b', select key I args = pre ++ p :: post ∧
        DistinctRows.pushSeq push initial pre = .ok b' ∧ push b' p.2 = .error e := by
  rw [actual_originals_pushed]
  constructor
  · exact push_error_exists push initial _ e
  · rintro ⟨pre,post,⟨i,x⟩,b',hs,hpre,herr⟩
    rw [hs]
    exact DistinctRows.push_first_error push initial b' pre post i x e hpre herr

abbrev Name := List UInt8
abbrev RawEntry (ρ : Type) := Name × ρ
def before (a b : RawEntry ρ) := a.1 < b.1

structure RawContext (ρ : Type) where
  raw : List (RawEntry ρ)
  sorted : List (RawEntry ρ)
  perm : sorted.Perm raw
  strict : sorted.Pairwise before

def contextKey (valueKey : ρ → DistinctOrder.Tree) (row : RawContext ρ) :
    DistinctOrder.Tree :=
  DistinctOrder.context (row.sorted.map (fun p => (p.1,valueKey p.2)))

theorem context_key_reorder (valueKey : ρ → DistinctOrder.Tree)
    (a b : RawContext ρ) (h : a.raw.Perm b.raw) :
    Same (contextKey valueKey) a b := by
  let f : RawEntry ρ → ContextKeys.Entry DistinctOrder.Tree := fun p => (p.1,valueKey p.2)
  have ha : (a.sorted.map f).Pairwise ContextKeys.Before :=
    List.pairwise_map.mpr a.strict
  have hb : (b.sorted.map f).Pairwise ContextKeys.Before :=
    List.pairwise_map.mpr b.strict
  exact DistinctOrder.context_same_after_sort (h.map f) (a.perm.map f) (b.perm.map f) ha hb

theorem failing_push_has_source (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ)
    (push : β → α → Except ε β) (initial : β) (args : List (List α)) (e : ε)
    (h : evaluate key I push initial args = .error e) :
    ∃ pre post p b', select key I args = pre ++ p :: post ∧
      args.flatten[p.1]? = some p.2 ∧
      ¬ DistinctRows.Seen (Same key) (args.flatten.take p.1) p.2 ∧
      DistinctRows.pushSeq push initial pre = .ok b' ∧ push b' p.2 = .error e := by
  obtain ⟨pre,post,p,b',hs,hpre,herr⟩ := (first_push_error_iff key I push initial args e).mp h
  have hm : p ∈ select key I args := by rw [hs]; simp
  have hdata := (select_iff key I args p.1 p.2).mp hm
  exact ⟨pre,post,p,b',hs,hdata.1,hdata.2,hpre,herr⟩

theorem cmp_eq_equivalence (key : α → DistinctOrder.Tree) :
    Equivalence (fun a b => cmp key a b = .eq) where
  refl a := (cmp_eq key a a).mpr ((same_equivalence key).refl a)
  symm h := (cmp_eq key _ _).mpr ((same_equivalence key).symm ((cmp_eq key _ _).mp h))
  trans h j := (cmp_eq key _ _).mpr
    ((same_equivalence key).trans ((cmp_eq key _ _).mp h) ((cmp_eq key _ _).mp j))

def witnessIndex (key : α → DistinctOrder.Tree) :
    DistinctRows.Index (fun a b => cmp key a b = .eq) (List α) :=
  DistinctRows.witnessIndex _ (cmp_eq_equivalence key)

theorem equivalent_pair_keeps_first (key : α → DistinctOrder.Tree)
    (I : DistinctRows.Index (fun a b => cmp key a b = .eq) σ)
    (a b : α) (h : Same key a b) :
    select key I [[a], [], [b]] = [(0,a)] := by
  have hs : ([a] : List α).any (Same key b ·) = true :=
    (DistinctRows.any_seen _ _ _).mpr ⟨a,by simp,(same_equivalence key).symm h⟩
  unfold select
  rw [DistinctRows.indexed_correct (lift key I) I.empty [] 0 _
    (DistinctRows.covers_empty (lift key I))]
  change DistinctRows.specification (Same key) [] 0 [a,b] = [(0,a)]
  rw [DistinctRows.specification]
  change (0,a) :: DistinctRows.specification (Same key) [a] 1 [b] = [(0,a)]
  simp [DistinctRows.specification,hs]

#print axioms failing_push_has_source
#print axioms equivalent_pair_keeps_first
#print axioms cmp_eq
#print axioms cmp_total
#print axioms cmp_strict_trans
#print axioms cmp_antisymm_classes
#print axioms select_iff
#print axioms source_order
#print axioms one_original_for_each_class
#print axioms first_push_error_iff
#print axioms context_key_reorder
end Feelite.DistinctRepresentatives
