import ContextKeys
import ContextComparison

namespace Feelite.ContextEquality

open Feelite.ContextKeys
open Feelite.ContextComparison

abbrev Child (V : Type) := V → V → Tree

structure Prepared (raw : List (NameEntry V)) where
  sorted : List (Entry V)
  unique : (raw.map Prod.fst).Nodup
  perm : (encodeEntries raw).Perm sorted
  ordered : sorted.Pairwise Nondecreasing

theorem Prepared.length_eq {raw : List (NameEntry V)} (p : Prepared raw) :
    raw.length = p.sorted.length := by simpa [encodeEntries] using p.perm.length_eq

def build (child : Child V) (ps : List (V × V)) : Forest :=
  ps.foldr (fun p rest => .cons (child p.1 p.2) rest) .nil

theorem build_events (child : Child V) (ps : List (V × V)) :
    forestEvents (build child ps) = ps.flatMap (fun p => events (child p.1 p.2)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [build, forestEvents, List.flatMap_cons] at ih ⊢
    rw [ih]

def contextTree (id : Nat) (child : Child V)
    (left right : List (NameEntry V)) (xs ys : List (Entry V)) : Tree :=
  if left.length = right.length then
    contextPair id left.length right.length ((align xs ys).map (build child))
  else .skip id .length

def start (neg : Bool) (id : Nat) (child : Child V)
    (left right : List (NameEntry V)) (xs ys : List (Entry V)) : Option Observation :=
  compare neg (contextTree id child left right xs ys)

def listTree (id : Nat) (child : Child V) (left right : List V) : Tree :=
  if left.length = right.length then
    listPair id left.length right.length (build child (left.zip right))
  else .skip id .length

def startList (neg : Bool) (id : Nat) (child : Child V) (left right : List V) :=
  compare neg (listTree id child left right)

theorem tree_no_context_children {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (bad : ¬ SameNameKeys left right) :
    contextTree id child left right lx.sorted ry.sorted =
      .skip id (if left.length = right.length then .keySet else .length) := by
  by_cases hl : left.length = right.length
  · have hn := (matching_names_none lx.unique ry.unique lx.perm ry.perm lx.ordered ry.ordered).mpr bad
    simp [contextTree, hl, contextPair, hn]
  · simp [contextTree, hl]

theorem aligned_values {xs ys : List (Entry V)} {vs : List (V × V)}
    (h : align xs ys = some vs) : xs.length = ys.length ∧ vs = values xs ys := by
  have hkey : keys xs = keys ys := by
    by_cases hk : keys xs = keys ys
    · exact hk
    · simp [align_exact, hk] at h
  refine ⟨?_, ?_⟩
  · simpa [keys] using congrArg List.length hkey
  · simpa [align_exact, hkey, eq_comm] using h

theorem tree_context_children {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (same : SameNameKeys left right) :
    contextTree id child left right lx.sorted ry.sorted =
      .branch id (build child (values lx.sorted ry.sorted)) := by
  cases h : align lx.sorted ry.sorted with
  | none =>
    exact False.elim (((matching_names_none lx.unique ry.unique lx.perm ry.perm lx.ordered ry.ordered).mp h) same)
  | some vs =>
    obtain ⟨hs,hv⟩ := aligned_values h
    have hl := lx.length_eq.trans (hs.trans ry.length_eq.symm)
    simp [contextTree, hl, contextPair, h, hv]

theorem context_mismatch_trace {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (bad : ¬ SameNameKeys left right) :
    start false id child left right lx.sorted ry.sorted = some ([id], .unequal) ∧
    start true id child left right lx.sorted ry.sorted = some ([id], .equal) := by
  simp [start, tree_no_context_children lx ry id child bad, compare_exact, specification, ContextComparison.flip]

theorem context_length_mismatch {left right : List (NameEntry V)}
    (xs ys : List (Entry V)) (id : Nat) (child : Child V)
    (bad : left.length ≠ right.length) :
    start false id child left right xs ys = some ([id], .unequal) ∧
    start true id child left right xs ys = some ([id], .equal) := by
  simp [start, contextTree, bad, compare_exact, specification, ContextComparison.flip]

theorem context_children_trace {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (same : SameNameKeys left right) (neg : Bool) :
    start neg id child left right lx.sorted ry.sorted =
       some (ContextComparison.flip neg (specification (.branch id (build child (values lx.sorted ry.sorted))))) := by
  rw [start, tree_context_children lx ry id child same, compare_exact]

theorem context_event_order {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (same : SameNameKeys left right) :
    events (contextTree id child left right lx.sorted ry.sorted) =
      (id, .equal) :: (values lx.sorted ry.sorted).flatMap (fun p => events (child p.1 p.2)) := by
  rw [tree_context_children lx ry id child same, events, build_events]

theorem context_first_stop {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (same : SameNameKeys left right) {good rest : List Event} {culprit : Nat} {bad : Result}
    (h : events (.branch id (build child (values lx.sorted ry.sorted))) =
      good ++ (culprit,bad) :: rest)
    (hg : ∀ e ∈ good, e.2 = .equal) (hb : bad ≠ .equal) :
    start false id child left right lx.sorted ry.sorted =
      some (good.map Prod.fst ++ [culprit], bad) := by
  rw [start, tree_context_children lx ry id child same]
  exact compare_first_failure h hg hb

theorem context_all_equal {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (same : SameNameKeys left right) :
    let tree := .branch id (build child (values lx.sorted ry.sorted))
    (∀ e ∈ events tree, e.2 = .equal) ↔
      start false id child left right lx.sorted ry.sorted = some ((events tree).map Prod.fst, .equal) := by
  dsimp only
  rw [start, tree_context_children lx ry id child same]
  exact compare_equal_iff _

theorem context_order_independent
    {l₁ l₂ r₁ r₂ : List (NameEntry V)}
    (lp : l₁.Perm l₂) (rp : r₁.Perm r₂)
    (lx₁ : Prepared l₁) (lx₂ : Prepared l₂) (ry₁ : Prepared r₁) (ry₂ : Prepared r₂)
    (neg : Bool) (id : Nat) (child : Child V) :
    start neg id child l₁ r₁ lx₁.sorted ry₁.sorted =
      start neg id child l₂ r₂ lx₂.sorted ry₂.sorted := by
  have ha := matching_names_order_independent lp rp lx₁.unique ry₁.unique
    lx₁.perm lx₂.perm ry₁.perm ry₂.perm lx₁.ordered lx₂.ordered ry₁.ordered ry₂.ordered
  unfold start contextTree
  rw [lp.length_eq, rp.length_eq, ha]

theorem list_equal_lengths_trace (left right : List V) (h : left.length = right.length)
    (neg : Bool) (id : Nat) (child : Child V) :
    startList neg id child left right =
      some (ContextComparison.flip neg (specification (.branch id (build child (left.zip right))))) := by
  simp [startList, listTree, listPair, h, compare_exact]

theorem list_zip_coverage {left right : List V} (h : left.length = right.length) :
    (left.zip right).map Prod.fst = left ∧ (left.zip right).map Prod.snd = right :=
  ⟨List.map_fst_zip (Nat.le_of_eq h), List.map_snd_zip (Nat.le_of_eq h.symm)⟩

theorem list_length_rejection (left right : List V) (h : left.length ≠ right.length)
    (id : Nat) (child : Child V) :
    startList false id child left right = some ([id], .unequal) ∧
    startList true id child left right = some ([id], .equal) := by
  simp [startList, listTree, h, compare_exact, specification, ContextComparison.flip]

inductive Kind where
  | null | boolean | number | text | list | context | sourceFunction
  deriving DecidableEq

def admitted (a b : Kind) : Prop := a = .null ∨ b = .null ∨ a = b
instance (a b : Kind) : Decidable (admitted a b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def scalarLeaf (id : Nat) (a b : Kind) (scalarEq : Bool) : Tree :=
  .leaf id
    (if ¬ admitted a b then .typeError else
     match a,b with
     | .null,.null => .equal
     | .boolean,.boolean | .number,.number | .text,.text =>
       if scalarEq then .equal else .unequal
     | _,_ => .unequal)

def rootChecked (neg : Bool) (a b : Kind) (root : Tree) : Option Observation :=
  if admitted a b then compare neg root else some ([], .typeError)

theorem root_rejection_no_comparison (neg : Bool) (a b : Kind) (t : Tree)
    (h : ¬ admitted a b) : rootChecked neg a b t = some ([], .typeError) := by
  simp [rootChecked, h]

theorem scalar_null_and_guard (id : Nat) (neg : Bool) (x : Kind) (h : x ≠ .null)
    (a b : Kind) (bad : ¬ admitted a b) (s : Bool) :
    compare neg (scalarLeaf id .null .null s) = some (ContextComparison.flip neg ([id], .equal)) ∧
    compare neg (scalarLeaf id .null x s) = some (ContextComparison.flip neg ([id], .unequal)) ∧
    compare neg (scalarLeaf id a b s) = some ([id], .typeError) := by
  constructor
  · simp [scalarLeaf, admitted, compare_exact, specification]
  constructor
  · cases x <;> simp_all [scalarLeaf, admitted, compare_exact, specification]
  · simp [scalarLeaf, bad, compare_exact, specification, ContextComparison.flip]

theorem context_equal_verdict {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) (id : Nat) (child : Child V)
    (same : SameNameKeys left right) :
    let tree := .branch id (build child (values lx.sorted ry.sorted))
    (start false id child left right lx.sorted ry.sorted).map Prod.snd = some .equal ↔
      ∀ e ∈ events tree, e.2 = .equal := by
  dsimp only
  rw [context_children_trace lx ry id child same false]
  have hl := linear_all_equal (events (.branch id (build child (values lx.sorted ry.sorted))))
  rw [specification_is_linear]
  cases he : linear (events (.branch id (build child (values lx.sorted ry.sorted)))) with
  | mk trace answer => cases answer <;> simpa [he, ContextComparison.flip] using hl

theorem context_inequality_view (id : Nat) (child : Child V)
    (left right : List (NameEntry V)) (xs ys : List (Entry V)) :
    start true id child left right xs ys =
      (start false id child left right xs ys).map (ContextComparison.flip true) := by
  rw [start, start, compare_exact, compare_exact]
  cases specification (contextTree id child left right xs ys) with
  | mk trace answer => cases answer <;> rfl

theorem context_pair_identity {left right : List (NameEntry V)}
    (lx : Prepared left) (ry : Prepared right) {vs : List (V × V)}
    (h : align lx.sorted ry.sorted = some vs) (a b : NameEntry V) :
    (encodeEntry a, encodeEntry b) ∈ lx.sorted.zip ry.sorted ↔
      a ∈ left ∧ b ∈ right ∧ a.1 = b.1 :=
  matching_names_iff lx.unique ry.unique lx.perm ry.perm lx.ordered ry.ordered h a b

#print axioms context_event_order
#print axioms context_equal_verdict
#print axioms context_inequality_view
#print axioms context_pair_identity
#print axioms context_mismatch_trace
#print axioms context_children_trace
#print axioms context_first_stop
#print axioms context_all_equal
#print axioms context_order_independent
#print axioms list_equal_lengths_trace
#print axioms list_zip_coverage
#print axioms root_rejection_no_comparison
#print axioms scalar_null_and_guard

end Feelite.ContextEquality
