import Aeneas

namespace Feelite.IteratorOrder

open Aeneas Aeneas.Std
universe u v

/-- A finite execution of the actual dictionary's next method through its first none. -/
def Exhausts {Iter : Type u} {Item : Type v} (inst : core.iter.traits.iterator.Iterator Iter Item) :
    Iter → List Item → Prop
  | it, [] => ∃ final, inst.next it = Result.ok (none, final)
  | it, x :: xs =>
      ∃ next, inst.next it = Result.ok (some x, next) ∧ Exhausts inst next xs

/-- Short-circuiting lexicographic comparison with a fallible element comparator. -/
def compareLists {Item : Type u} (cmp : Item → Item → Result Ordering) :
    List Item → List Item → Result Ordering
  | [], [] => Result.ok .eq
  | [], _ :: _ => Result.ok .lt
  | _ :: _, [] => Result.ok .gt
  | x :: xs, y :: ys => Aeneas.Std.bind (cmp x y) fun
      | .eq => compareLists cmp xs ys
      | .lt => Result.ok .lt
      | .gt => Result.ok .gt

abbrev IteratorCmpFn :=
  ∀ {Self Input Item RightIter : Type},
    core.iter.traits.iterator.Iterator Self Item →
    core.iter.traits.collect.IntoIterator Input Item RightIter →
    core.cmp.Ord Item → Self → Input → Result Ordering
abbrev ReferenceOrdFn :=
  ∀ {Item : Type}, core.cmp.Ord Item → Item → Item → Result Ordering

def IteratorCmpPremise (f : IteratorCmpFn) : Prop :=
  ∀ {Self Input Item RightIter : Type}
    (leftInst : core.iter.traits.iterator.Iterator Self Item)
    (rightInst : core.iter.traits.collect.IntoIterator Input Item RightIter)
    (ordInst : core.cmp.Ord Item)
    (left : Self) (right : Input) (rightIter : RightIter) (xs ys : List Item)
    (order : Ordering),
    rightInst.into_iter right = Result.ok rightIter →
    Exhausts leftInst left xs → Exhausts rightInst.iteratorInst rightIter ys →
    compareLists ordInst.cmp xs ys = Result.ok order →
    f leftInst rightInst ordInst left right = Result.ok order

def ReferenceOrdPremise (f : ReferenceOrdFn) : Prop :=
  ∀ {Item : Type} (ordInst : core.cmp.Ord Item) (x y : Item),
    f ordInst x y = ordInst.cmp x y

def ReferenceOrdAt (f : ReferenceOrdFn) {Item : Type} (ordInst : core.cmp.Ord Item) : Prop :=
  ∀ x y : Item, f ordInst x y = ordInst.cmp x y

def radix : Nat := 2 ^ 64

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

theorem wordsValue_lt (words : List U64) : wordsValue words < radix ^ words.length := by
  induction words with
  | nil => decide
  | cons word words ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (radix ^ words.length)]
    change word.val + radix * wordsValue words < radix * radix ^ words.length
    have wordFits : word.val < radix := U64.lt_succ_max word
    calc
      _ < radix + radix * wordsValue words := Nat.add_lt_add_right wordFits _
      _ = radix * (wordsValue words + 1) := by rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ _ := Nat.mul_le_mul_left radix ih

theorem words_snoc (xs : List U64) (x : U64) :
    wordsValue (xs ++ [x]) = wordsValue xs + radix ^ xs.length * x.val := by
  induction xs with
  | nil => change x.val + radix * 0 = 0 + 1 * x.val; rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  | cons a xs ih =>
    change a.val + radix * wordsValue (xs ++ [x]) = a.val + radix * wordsValue xs + radix ^ (xs.length + 1) * x.val
    rw [ih, Nat.mul_add, Nat.add_assoc, Nat.pow_succ, Nat.mul_comm (radix ^ xs.length) radix, Nat.mul_assoc]

private theorem words_snoc_lt {a b : List U64} {x y : U64}
    (lengths : a.length = b.length) (top : x.val < y.val) :
    wordsValue (a ++ [x]) < wordsValue (b ++ [y]) := by
  rw [words_snoc, words_snoc, lengths]
  calc
    _ < radix ^ b.length + radix ^ b.length * x.val :=
      Nat.add_lt_add_right ((lengths ▸ wordsValue_lt a)) _
    _ = radix ^ b.length * (x.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ radix ^ b.length * y.val := Nat.mul_le_mul_left _ (Nat.lt_iff_add_one_le.mp top)
    _ ≤ _ := Nat.le_add_left ..

theorem compare_reverse (xs ys : List U64) (width : xs.length = ys.length) :
    List.compareLex (fun x y => compare x.val y.val) xs.reverse ys.reverse =
      compare (wordsValue xs) (wordsValue ys) := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    have hb : ys = [] := List.length_eq_zero_iff.mp width.symm
    subst ys
    rfl
  | append_singleton a x ih =>
    induction ys using List.reverseRecOn with
    | nil => simp at width
    | append_singleton b y _ =>
      have same : a.length = b.length := by simpa using width
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.compareLex_cons_cons]
      cases top : compare x.val y.val with
      | lt =>
        exact (Nat.compare_eq_lt.mpr (words_snoc_lt same (Nat.compare_eq_lt.mp top))).symm
      | gt =>
        exact (Nat.compare_eq_gt.mpr (words_snoc_lt same.symm (Nat.compare_eq_gt.mp top))).symm
      | eq =>
        change List.compareLex _ a.reverse b.reverse = _
        rw [ih b same, words_snoc, words_snoc, same, Nat.compare_eq_eq.mp top]
        cases low : compare (wordsValue a) (wordsValue b) with
        | lt => exact (Nat.compare_eq_lt.mpr (Nat.add_lt_add_right (Nat.compare_eq_lt.mp low) _)).symm
        | eq => exact (Nat.compare_eq_eq.mpr (congrArg (· + _) (Nat.compare_eq_eq.mp low))).symm
        | gt => exact (Nat.compare_eq_gt.mpr (Nat.add_lt_add_right (Nat.compare_eq_gt.mp low) _)).symm

theorem lexical {Item : Type} (order : core.cmp.Ord Item) {key : Item → Item → Ordering}
    (item : ∀ a b, order.cmp a b = .ok (key a b)) (xs ys : List Item) :
    compareLists order.cmp xs ys = .ok (List.compareLex key xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [compareLists, item, Std.bind_ok, List.compareLex_cons_cons]
      cases key x y <;> simp [Ordering.then, ih]

abbrev Reversed (T : Type) := core.iter.adapters.rev.Rev (core.slice.iter.Iter T)

theorem reverseExhausts {T : Type} (inst : core.iter.traits.iterator.Iterator (Reversed T) T)
    (next : ∀ it, inst.next ⟨it⟩ = Std.bind (core.slice.iter.IteratorSliceIter.next_back it)
      fun step => .ok (step.1, ⟨step.2⟩))
    (s : Slice T) : Exhausts inst ⟨⟨s, 0⟩⟩ s.val.reverse := by
  suffices ∀ (xs : List T) (s : Slice T), s.val = xs → Exhausts inst ⟨⟨s, 0⟩⟩ xs.reverse from
    this s.val s rfl
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro s shape
    refine ⟨⟨⟨s, 0⟩⟩, ?_⟩
    rw [next]
    unfold core.slice.iter.IteratorSliceIter.next_back
    rw [dite_eq_right (by simp [shape]), Std.bind_ok]
  | append_singleton xs x ih =>
    intro s shape
    let pre : Slice T := Slice.from xs (by
      have size := s.property
      rw [shape, List.length_append, List.length_singleton] at size
      omega)
    have step : core.slice.iter.IteratorSliceIter.next_back ⟨s, 0⟩ = .ok (some x, ⟨pre, 0⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next_back
      have len : s.val.length = xs.length + 1 := by simp [shape]
      rw [dite_eq_left (by simp [len])]
      simp [Slice.getElem_Nat_eq, List.getElem_append_right, shape, pre]
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
      Exhausts]
    exact ⟨⟨⟨pre, 0⟩⟩, by rw [next, step, Std.bind_ok], ih pre (Slice.from_val _ _)⟩

theorem reversedLex {T : Type} (cmp : IteratorCmpFn) (iterator : IteratorCmpPremise cmp)
    (inst : core.iter.traits.iterator.Iterator (Reversed T) T)
    (next : ∀ it, inst.next ⟨it⟩ = Std.bind (core.slice.iter.IteratorSliceIter.next_back it)
      fun step => .ok (step.1, ⟨step.2⟩))
    (order : core.cmp.Ord T) {key : T → T → Ordering} (item : ∀ a b, order.cmp a b = .ok (key a b))
    (a b : Slice T) :
    cmp inst (core.iter.traits.collect.IntoIterator.Blanket inst) order ⟨⟨a, 0⟩⟩ ⟨⟨b, 0⟩⟩ =
      .ok (List.compareLex key a.val.reverse b.val.reverse) :=
  iterator _ _ _ _ _ ⟨⟨b, 0⟩⟩ _ _ _ rfl (reverseExhausts inst next a) (reverseExhausts inst next b)
    (lexical order item _ _)

theorem reversedWordsValue (cmp : IteratorCmpFn) (iterator : IteratorCmpPremise cmp)
    (inst : core.iter.traits.iterator.Iterator (Reversed U64) U64)
    (next : ∀ it, inst.next ⟨it⟩ = Std.bind (core.slice.iter.IteratorSliceIter.next_back it)
      fun step => .ok (step.1, ⟨step.2⟩))
    (order : core.cmp.Ord U64) (word : ∀ a b, order.cmp a b = core.cmp.OrdU64.cmp a b)
    (left right : core.slice.iter.Iter U64) (leftStart : left.i = 0) (rightStart : right.i = 0)
    (width : left.slice.val.length = right.slice.val.length) :
    cmp inst (core.iter.traits.collect.IntoIterator.Blanket inst) order ⟨left⟩ ⟨right⟩ =
      .ok (compare (wordsValue left.slice.val) (wordsValue right.slice.val)) := by
  obtain ⟨xs, i⟩ := left
  obtain ⟨ys, j⟩ := right
  change i = 0 at leftStart
  change j = 0 at rightStart
  subst i j
  rw [reversedLex cmp iterator inst next order (key := fun x y => compare x.val y.val)
    (fun a b => (word a b).trans rfl), compare_reverse _ _ width]

end Feelite.IteratorOrder

#print axioms Feelite.IteratorOrder.compare_reverse
#print axioms Feelite.IteratorOrder.lexical
#print axioms Feelite.IteratorOrder.reverseExhausts
#print axioms Feelite.IteratorOrder.reversedLex
#print axioms Feelite.IteratorOrder.reversedWordsValue
