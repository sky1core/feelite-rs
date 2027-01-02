import Std
import ContextKeys
import DistinctRows
open Std
namespace Feelite.DistinctOrder

attribute [local instance] lexOrd

inductive Head
  | null | boolean (v : Bool) | number (ticks : Int) | string (bytes : List UInt8)
  | list | context (sortedKeys : List (List UInt8))
  deriving DecidableEq

mutual
  inductive Tree
    | node (label : Head) (children : Forest) : Tree
  inductive Forest
    | nil : Forest
    | cons (first : Tree) (rest : Forest) : Forest
end

def Forest.length : Forest → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

def Forest.toList : Forest → List Tree
  | .nil => []
  | .cons x rest => x :: rest.toList

abbrev RootKey := Nat × Int × List UInt8 × List (List UInt8)

def headKey : Head → Nat → RootKey
  | .null, _ => (0, 0, [], [])
  | .boolean b, _ => (1, if b then 1 else 0, [], [])
  | .number z, _ => (2, z, [], [])
  | .string bytes, _ => (3, 0, bytes, [])
  | .list, n => (4, Int.ofNat n, [], [])
  | .context names, n => (5, Int.ofNat n, [], names)

theorem headKey_label {a b : Head} {n m : Nat}
    (h : headKey a n = headKey b m) : a = b := by
  cases a <;> cases b <;> simp [headKey] at h ⊢
  all_goals first | assumption | exact h.2 | (rename_i a b; cases a <;> cases b <;> simp_all)

mutual
  inductive Ident : Tree → Tree → Prop where
    | node (h : Head) {xs ys : Forest} (children : IdentForest xs ys) :
        Ident (.node h xs) (.node h ys)
  inductive IdentForest : Forest → Forest → Prop where
    | nil : IdentForest .nil .nil
    | cons {a b : Tree} {xs ys : Forest} (first : Ident a b) (rest : IdentForest xs ys) :
        IdentForest (.cons a xs) (.cons b ys)
end

mutual
  theorem ident_self (a : Tree) : Ident a a := by
    cases a with
    | node h xs => exact .node h (identForest_self xs)
  termination_by sizeOf a
  theorem identForest_self (xs : Forest) : IdentForest xs xs := by
    cases xs with
    | nil => exact .nil
    | cons a rest => exact .cons (ident_self a) (identForest_self rest)
  termination_by sizeOf xs
end

mutual
  theorem ident_eq {a b : Tree} (h : Ident a b) : a = b := by
    cases h with
    | node h hs => rw [identForest_eq hs]
  termination_by sizeOf a
  theorem identForest_eq {xs ys : Forest} (h : IdentForest xs ys) : xs = ys := by
    cases h with
    | nil => rfl
    | cons h hs => rw [ident_eq h, identForest_eq hs]
  termination_by sizeOf xs
end

theorem ident_iff (a b : Tree) : Ident a b ↔ a = b :=
  ⟨ident_eq, fun h => h ▸ ident_self a⟩

theorem ident_equivalence : Equivalence Ident where
  refl := ident_self
  symm h := (ident_iff _ _).mpr (ident_eq h).symm
  trans h j := (ident_iff _ _).mpr ((ident_eq h).trans (ident_eq j))

mutual
  def deepCmp : Tree → Tree → Ordering
    | .node a xs, .node b ys =>
        (compare (headKey a xs.length) (headKey b ys.length)).then (forestCmp xs ys)
  termination_by a _ => sizeOf a
  def forestCmp : Forest → Forest → Ordering
    | .nil, .nil => .eq
    | .nil, .cons _ _ => .lt
    | .cons _ _, .nil => .gt
    | .cons a xs, .cons b ys => (deepCmp a b).then (forestCmp xs ys)
  termination_by a _ => sizeOf a
end

mutual
  theorem deep_eq (a b : Tree) : deepCmp a b = .eq ↔ a = b := by
    cases a with | node a xs =>
    cases b with | node b ys =>
    rw [deepCmp, Ordering.then_eq_eq, LawfulEqOrd.compare_eq_iff_eq, forest_eq]
    exact ⟨fun ⟨h,j⟩ => by rw [headKey_label h,j], fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  termination_by sizeOf a
  theorem forest_eq (xs ys : Forest) : forestCmp xs ys = .eq ↔ xs = ys := by
    cases xs <;> cases ys
    · simp [forestCmp]
    · simp [forestCmp]
    · simp [forestCmp]
    · rename_i a xs b ys
      rw [forestCmp, Ordering.then_eq_eq, Forest.cons.injEq, deep_eq a b, forest_eq xs ys]
  termination_by sizeOf xs
end

mutual
  theorem deep_swap (a b : Tree) : deepCmp a b = (deepCmp b a).swap := by
    cases a with | node a xs =>
    cases b with | node b ys =>
    rw [deepCmp,deepCmp, Ordering.swap_then,
      ← OrientedCmp.eq_swap, ← forest_swap xs ys]
  termination_by sizeOf a
  theorem forest_swap (xs ys : Forest) : forestCmp xs ys = (forestCmp ys xs).swap := by
    cases xs <;> cases ys
    · simp [forestCmp]
    · simp [forestCmp]
    · simp [forestCmp]
    · rw [forestCmp,forestCmp,Ordering.swap_then,← deep_swap,← forest_swap]
  termination_by sizeOf xs
end

structure Chain (ab bc ac : Ordering) : Prop where
  le : ab.isLE → bc.isLE → ac.isLE
  ltLeft : ab = .lt → bc.isLE → ac = .lt
  ltRight : ab.isLE → bc = .lt → ac = .lt

theorem then_chain {a b c d e f : Ordering} (h : Chain a b c) (j : Chain d e f) :
    Chain (a.then d) (b.then e) (c.then f) := by
  have le : (a.then d).isLE → (b.then e).isLE → (c.then f).isLE := by
    simp only [Ordering.isLE_then_iff_and]
    intro l r
    refine ⟨h.le l.1 r.1, ?_⟩
    rcases l.2 with lt | ld
    · exact Or.inl (h.ltLeft lt r.1)
    rcases r.2 with lt | re
    · exact Or.inl (h.ltRight l.1 lt)
    · exact Or.inr (j.le ld re)
  have left : a.then d = .lt → (b.then e).isLE → c.then f = .lt := by
    simp only [Ordering.then_eq_lt, Ordering.isLE_then_iff_and]
    rintro (l | ⟨l,ld⟩) r
    · exact Or.inl (h.ltLeft l r.1)
    rcases r.2 with rt | re
    · exact Or.inl (h.ltRight (Ordering.isLE_of_eq_eq l) rt)
    have hc := h.le (Ordering.isLE_of_eq_eq l) r.1
    rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc,j.ltLeft ld re⟩
  have right : (a.then d).isLE → b.then e = .lt → c.then f = .lt := by
    simp only [Ordering.then_eq_lt, Ordering.isLE_then_iff_and]
    rintro l (r | ⟨r,re⟩)
    · exact Or.inl (h.ltRight l.1 r)
    rcases l.2 with lt | ld
    · exact Or.inl (h.ltLeft lt (Ordering.isLE_of_eq_eq r))
    have hc := h.le l.1 (Ordering.isLE_of_eq_eq r)
    rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc,j.ltRight ld re⟩
  exact ⟨le,left,right⟩

theorem std_chain {α : Type} [Ord α] [TransOrd α] (a b c : α) :
    Chain (compare a b) (compare b c) (compare a c) :=
  ⟨TransCmp.isLE_trans,TransCmp.lt_of_lt_of_isLE,TransCmp.lt_of_isLE_of_lt⟩

mutual
  theorem deep_chain (a b c : Tree) : Chain (deepCmp a b) (deepCmp b c) (deepCmp a c) := by
    cases a with | node a xs =>
    cases b with | node b ys =>
    cases c with | node c zs =>
    simp only [deepCmp]
    exact then_chain (std_chain _ _ _) (forest_chain xs ys zs)
  termination_by sizeOf a
  theorem forest_chain (xs ys zs : Forest) :
      Chain (forestCmp xs ys) (forestCmp ys zs) (forestCmp xs zs) := by
    cases xs <;> cases ys <;> cases zs <;> simp only [forestCmp]
    case cons.cons.cons a xs b ys c zs =>
      exact then_chain (deep_chain a b c) (forest_chain xs ys zs)
    all_goals constructor <;> simp
  termination_by sizeOf xs
end

theorem forest_standard_lex (xs ys : Forest) :
    forestCmp xs ys = List.compareLex deepCmp xs.toList ys.toList := by
  cases xs with
  | nil => cases ys <;> simp [forestCmp, Forest.toList, List.compareLex_nil_nil, List.compareLex_nil_cons]
  | cons a xs =>
    cases ys with
    | nil => simp [forestCmp, Forest.toList, List.compareLex_cons_nil]
    | cons b ys => rw [forestCmp, Forest.toList, Forest.toList, List.compareLex_cons_cons, forest_standard_lex]
termination_by sizeOf xs

def Head.bytes : Head → Nat
  | .string s => s.length
  | .number _ => 41
  | .list => 0
  | .context names => (names.map List.length).sum
  | _ => 1

abbrev Usage := Nat × Nat
def plusUsage (a b : Usage) : Usage := (a.1+b.1,a.2+b.2)

mutual
  def usage : Tree → Usage
    | .node h xs => plusUsage (1,h.bytes) (forestUsage xs)
  def forestUsage : Forest → Usage
    | .nil => (0,0)
    | .cons a xs => plusUsage (usage a) (forestUsage xs)
end

theorem equal_usage {a b : Tree} (h : Ident a b) : usage a = usage b := congrArg usage (ident_eq h)

def indexCmp (a b : Tree) : Ordering := (compare (usage a) (usage b)).then (deepCmp a b)

theorem index_equal_iff (a b : Tree) : indexCmp a b = .eq ↔ Ident a b := by
  rw [indexCmp, Ordering.then_eq_eq, deep_eq, ident_iff]
  exact ⟨And.right, fun h => ⟨LawfulEqOrd.compare_eq_iff_eq.mpr (congrArg usage h),h⟩⟩

theorem index_swap (a b : Tree) : indexCmp a b = (indexCmp b a).swap := by
  rw [indexCmp,indexCmp,Ordering.swap_then,← OrientedCmp.eq_swap,← deep_swap]

theorem index_chain (a b c : Tree) : Chain (indexCmp a b) (indexCmp b c) (indexCmp a c) :=
  then_chain (std_chain (usage a) (usage b) (usage c)) (deep_chain a b c)

theorem totality (a b : Tree) : indexCmp a b = .lt ∨ Ident a b ∨ indexCmp b a = .lt := by
  cases h : indexCmp a b with
  | lt => exact Or.inl rfl
  | eq => exact Or.inr (Or.inl ((index_equal_iff a b).mp h))
  | gt =>
    have hs := index_swap b a
    rw [h] at hs
    exact Or.inr (Or.inr hs)

theorem antisymm (a b : Tree) (ab : (indexCmp a b).isLE) (ba : (indexCmp b a).isLE) :
    Ident a b := by
  rw [index_swap b a] at ba
  exact (index_equal_iff a b).mp (Ordering.eq_eq_of_isLE_of_isLE_swap ab ba)

theorem strict_asymm (a b : Tree) (ab : indexCmp a b = .lt) : indexCmp b a ≠ .lt := by
  rw [index_swap b a, ab]
  decide

theorem strict_trans (a b c : Tree) (ab : indexCmp a b = .lt) (bc : indexCmp b c = .lt) :
    indexCmp a c = .lt := (index_chain a b c).ltLeft ab (Ordering.isLE_of_eq_lt bc)

theorem distinct_labels_not_ident {h k : Head} {xs ys : Forest} (hne : h ≠ k) :
    ¬ Ident (.node h xs) (.node k ys) := by
  intro h
  cases h
  exact hne rfl

def Forest.ofList : List Tree → Forest
  | [] => .nil
  | a :: xs => .cons a (Forest.ofList xs)

theorem Forest.toList_ofList (xs : List Tree) : (Forest.ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Forest.ofList,Forest.toList,ih]

abbrev Entry := ContextKeys.Entry Tree

def context (entries : List Entry) : Tree :=
  .node (.context (ContextKeys.keys entries)) (Forest.ofList (entries.map Prod.snd))

theorem context_same_after_sort {raw reverseOrder sorted sorted' : List Entry}
    (hp : raw.Perm reverseOrder) (hs : sorted.Perm raw) (ht : sorted'.Perm reverseOrder)
    (hss : sorted.Pairwise ContextKeys.Before) (htt : sorted'.Pairwise ContextKeys.Before) :
    Ident (context sorted) (context sorted') := by
  have h := ContextKeys.sorted_perm_unique hss htt (hs.trans (hp.trans ht.symm))
  rw [h]
  exact ident_self _

theorem context_identity_iff {xs ys : List Entry}
    (sx : xs.Pairwise ContextKeys.Before) (sy : ys.Pairwise ContextKeys.Before) :
    Ident (context xs) (context ys) ↔
      ContextKeys.SameKeys xs ys ∧ xs.map Prod.snd = ys.map Prod.snd := by
  rw [ident_iff]
  constructor
  · intro h
    simp only [context, Tree.node.injEq, Head.context.injEq] at h
    refine ⟨fun k => by rw [h.1], ?_⟩
    simpa only [Forest.toList_ofList] using congrArg Forest.toList h.2
  · rintro ⟨same, eqVals⟩
    have eqKeys := ContextKeys.sorted_keys_ext sx sy same
    simp [context, eqKeys, eqVals]

theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ i j => exact i.trans j

theorem perm_usage (entries reordered : List Entry) (h : entries.Perm reordered) :
    usage (context entries) = usage (context reordered) := by
  have us (rows : List Entry) :
      forestUsage (Forest.ofList (rows.map Prod.snd)) =
        ((rows.map (fun e => (usage e.2).1)).sum,
         (rows.map (fun e => (usage e.2).2)).sum) := by
    induction rows with
    | nil => rfl
    | cons a tail ih => simp [Forest.ofList,forestUsage,ih,plusUsage]
  have hs := sum_perm (h.map (fun e => (usage e.2).1))
  have hb := sum_perm (h.map (fun e => (usage e.2).2))
  have hk := sum_perm ((h.map Prod.fst).map List.length)
  simp only [context, usage, Head.bytes, ContextKeys.keys, us, plusUsage, hs,hb,hk]

def DecimalTicks (coefficient : Int) (exponentOffset : Nat) : Int :=
  coefficient * (10 : Int)^exponentOffset

theorem ticks_shift (a : Int) (e k : Nat) :
    DecimalTicks a (e+k) = DecimalTicks (a * (10:Int)^k) e := by
  simp only [DecimalTicks,Int.pow_add]
  ac_rfl

theorem ticks_zero (e : Nat) : DecimalTicks 0 e = 0 := by simp [DecimalTicks]

theorem ticks_equal_after_alignment (a b : Int) (e f : Nat) (h : e ≤ f) :
    DecimalTicks a e = DecimalTicks b f ↔ a = b * (10:Int)^(f-e) := by
  have hf : e + (f-e) = f := by omega
  have hp : (10:Int)^e ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  rw [← hf, ticks_shift]
  simp only [Nat.add_sub_cancel_left, DecimalTicks]
  constructor
  · exact Int.eq_of_mul_eq_mul_right hp
  · intro he
    rw [he]

theorem ticks_lt_after_alignment (a b : Int) (e f : Nat) (h : e ≤ f) :
    DecimalTicks a e < DecimalTicks b f ↔ a < b * (10:Int)^(f-e) := by
  have hf : e + (f-e) = f := by omega
  have hp : 0 < (10:Int)^e := Int.pow_pos (by decide)
  rw [← hf, ticks_shift]
  simp only [Nat.add_sub_cancel_left, DecimalTicks, Int.mul_lt_mul_right hp]

instance : DecidableRel Ident := fun a b =>
  decidable_of_iff (indexCmp a b = .eq) (index_equal_iff a b)

def witness : DistinctRows.Index Ident (List Tree) :=
  DistinctRows.witnessIndex Ident ident_equivalence

def liftIndex {σ : Type}
    (I : DistinctRows.Index (fun a b => indexCmp a b = .eq) σ) :
    DistinctRows.Index Ident σ where
  contains := I.contains
  empty := I.empty
  empty_false := I.empty_false
  insert := I.insert
  fresh := I.fresh
  saved s b a := by rw [I.saved, index_equal_iff]

theorem distinct_from_order {σ : Type}
    (I : DistinctRows.Index (fun a b => indexCmp a b = .eq) σ)
    (args : List (List Tree)) :
    (DistinctRows.indexed (liftIndex I) I.empty 0 args.flatten).map Prod.snd =
      (DistinctRows.specification Ident [] 0 args.flatten).map Prod.snd :=
  congrArg (List.map Prod.snd)
    (DistinctRows.indexed_correct (liftIndex I) I.empty [] 0 args.flatten
      (DistinctRows.covers_empty (liftIndex I)))

#print axioms ticks_equal_after_alignment
#print axioms ticks_lt_after_alignment
#print axioms context_same_after_sort
#print axioms context_identity_iff
#print axioms perm_usage
#print axioms ticks_shift
#print axioms distinct_from_order
#print axioms ident_equivalence
#print axioms deep_eq
#print axioms forest_standard_lex
#print axioms equal_usage
#print axioms index_equal_iff
#print axioms totality
#print axioms antisymm
#print axioms strict_asymm
#print axioms strict_trans
end Feelite.DistinctOrder
