import ScalarCalls
import OperatorOperands

namespace Feelite.NumericBinding

open Aeneas Aeneas.Std
open core.slice.iter (Iter)
open core.iter.traits.iterator (Iterator IteratorSliceIter)
open core.iter.adapters.zip (Zip)
open ScalarExtract.core.iter.adapters.copied (Copied)
open ScalarExtract.eval.builtin_binding
open ScalarExtract.«syntax».forms (Formal)
open OperandCall.value (Value)
open OperatorOperands (inject)
open BoundarySpec (Number)

noncomputable section

structure Library : Prop where
  copied : ∀ {T : Type} (copy : core.marker.Copy T) (xs : Slice T),
    ∃ state : Nat → Copied (Iter T),
      ScalarExtract.core.iter.traits.iterator.Iterator.copied.default
        (IteratorSliceIter T) copy (IteratorSliceIter T) ⟨xs, 0⟩ = .ok (state 0) ∧
      ∀ i, i ≤ xs.val.length →
        ScalarExtract.core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next
          (IteratorSliceIter T) copy (state i) = .ok (xs.val[i]?, state (i + 1))

private def two {T : Type} (x y : T) : Slice T :=
  Slice.from [x, y] (by simp; scalar_tac)

private def one {T : Type} (x : T) : Slice T :=
  Slice.from [x] (by simp; scalar_tac)

private def values (x : Value) (y : Option Value) :=
  match y with
  | none => one x
  | some z => two x z

private def row (y : Option Value) :=
  match y with
  | none => one Formal.Number
  | some _ => two Formal.Number Formal.Number

private def table : NumericArity → Slice (Slice Formal)
  | .One => one (one .Number)
  | .Two => one (two .Number .Number)
  | .OneOrTwo => two (one .Number) (two .Number .Number)

private theorem paired {T : Type} (a : T) (xs : Slice Value)
    (it : Iterator T Formal) :
    core.iter.traits.iterator.Iterator.zip.trait_default it
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Value) a xs =
      .ok ⟨a, ⟨xs, 0⟩⟩ := by
  simp only [Iterator.zip.trait_default, Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]

private theorem direct (lib : Library) {T : Type} (it : Iterator T (Slice Formal))
    (v rest : T) (x : Value) (y : Option Value)
    (hx : conforms x .Number = .ok true) (hy : ∀ z, y = some z → conforms z .Number = .ok true)
    (first : it.next v = .ok (some (row y), rest)) :
    match_candidates it (values x y) v = .ok .Accepted := by
  obtain ⟨state, copy, next⟩ := lib.copied ScalarExtract.«syntax».forms.Formal.Insts.CoreMarkerCopy (row y)
  have size : ((row y).len != (values x y).len) = false := by cases y <;> rfl
  have ok : massert True = .ok () := rfl
  simp only [match_candidates, first, Std.bind_ok, Std.uncurry_apply_pair, size,
    Bool.false_eq_true, ↓reduceIte, core.slice.Slice.iter, paired, copy]
  have vx : core.slice.iter.IteratorSliceIter.next ⟨values x y, 0⟩ =
      .ok (some x, ⟨values x y, 1⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (by cases y <;> simp [values, one, two])]
    cases y <;> rfl
  have h₀ := next 0 (by exact Nat.zero_le _)
  have h₁ := next 1 (by cases y <;> simp [row, one, two])
  rw [show (row y).val[0]? = some .Number by cases y <;> rfl] at h₀
  simp only [Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, h₀, h₁, vx, Std.bind_ok,
    Std.uncurry_apply_pair, hx, ok]
  cases y with
  | none =>
    simp only [show (row none).val[1]? = none from rfl, Std.bind_ok, Std.uncurry_apply_pair]
    simp [core.option.Option.is_none]
  | some z =>
    have vy : core.slice.iter.IteratorSliceIter.next ⟨values x (some z), 1⟩ =
        .ok (some z, ⟨values x (some z), 2⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (by exact Nat.lt_succ_self 1)]
      rfl
    have h₂ := next 2 (by exact Nat.le_refl 2)
    rw [show (row (some z)).val[2]? = none from rfl] at h₂
    rw [show (row (some z)).val[1]? = some .Number from rfl]
    simp only [h₂, vy, Std.bind_ok, Std.uncurry_apply_pair, hy z rfl, ok]
    simp [core.option.Option.is_none]

private theorem next_signature {T : Type} (it : Iterator T (Slice Formal)) (v rest last : T)
    (x y : Value) (first : it.next v = .ok (some (one .Number), rest))
    (second : it.next rest = .ok (some (two .Number .Number), last)) :
    match_candidates it (two x y) v = match_candidates it (two x y) rest := by
  have skip : ((one Formal.Number).len != (two x y).len) = true := rfl
  have same : ((two Formal.Number .Number).len != (two x y).len) = false := rfl
  simp only [match_candidates, first, Std.bind_ok, Std.uncurry_apply_pair, skip, ↓reduceIte,
    second, same, Bool.false_eq_true, show massert (¬ False) = .ok () from rfl]

private theorem number (x : Option Number) : conforms (inject x) .Number = .ok true := by
  cases x <;> simp only [inject, conforms, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem accepted (lib : Library) (s : feelite.diagnostic.Span) (op : Str)
    (a : NumericArity) (x : Option Number) (y : Option (Option Number))
    (oneArg : a = .One → y = none) (twoArgs : a = .Two → y ≠ none) :
    check_numeric_arguments s op a (values (inject x) (y.map inject)) = .ok (.Ok ()) := by
  let copy := ScalarExtract.Shared0T.Insts.CoreMarkerCopy (Slice Formal)
  let it := ScalarExtract.core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator
    (IteratorSliceIter (Slice Formal)) copy
  obtain ⟨state, copied, next⟩ := lib.copied copy (table a)
  have hy : ∀ v, y.map inject = some v → conforms v .Number = .ok true := by
    rintro z h
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact number b
  have run : match_candidates it (values (inject x) (y.map inject)) (state 0) = .ok .Accepted := by
    have first := next 0 (by exact Nat.zero_le _)
    by_cases skip : a = .OneOrTwo ∧ y ≠ none
    · obtain ⟨rfl, ne⟩ := skip
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp ne
      have second := next 1 (by decide)
      change match_candidates it (two (inject x) (inject b)) (state 0) = _
      rw [next_signature it (state 0) (state 1) (state 2) (inject x) (inject b) first second]
      exact direct lib it (state 1) (state 2) (inject x) (some (inject b)) (number x) hy second
    · apply direct lib it (state 0) (state 1) _ _ (number x) hy
      rw [show (table a).val[0]? = some (row (y.map inject)) by
        cases a <;> cases y <;> first | rfl | simp_all] at first
      exact first
  have eq : check_numeric_arguments s op a (values (inject x) (y.map inject)) = (do
      let i ← core.slice.Slice.iter (table a)
      let c ← ScalarExtract.core.iter.traits.iterator.Iterator.copied.default
        (IteratorSliceIter (Slice Formal)) copy (IteratorSliceIter (Slice Formal)) i
      let result ← match_candidates it (values (inject x) (y.map inject)) c
      check_match s op result) := by
    cases a <;> simp only [check_numeric_arguments, lift, Std.bind_ok] <;> rfl
  rw [eq, core.slice.Slice.iter, Std.bind_ok, copied, Std.bind_ok, run, Std.bind_ok, check_match]

def Checks.pair : Prop :=
  Library → ∀ (s : feelite.diagnostic.Span) (op : Str) (x y : Option Number),
    check_numeric_arguments s op .Two (two (inject x) (inject y)) = .ok (.Ok ())

theorem pair : Checks.pair := by
  intro lib s op x y
  exact accepted lib s op .Two x (some y) (by simp) (by simp)

def Checks.single : Prop :=
  Library → ∀ (s : feelite.diagnostic.Span) (op : Str) (x : Option Number),
    check_numeric_arguments s op .One (one (inject x)) = .ok (.Ok ())

theorem single : Checks.single := by
  intro lib s op x
  exact accepted lib s op .One x none (by simp) (by simp)

def Checks.flexible : Prop :=
  Library → ∀ (s : feelite.diagnostic.Span) (op : Str) (x : Option Number)
      (y : Option (Option Number)),
    check_numeric_arguments s op .OneOrTwo (values (inject x) (y.map inject)) = .ok (.Ok ())

theorem flexible : Checks.flexible := by
  intro lib s op x y
  exact accepted lib s op .OneOrTwo x y (by simp) (by simp)

end
end Feelite.NumericBinding

#print axioms Feelite.NumericBinding.pair
#print axioms Feelite.NumericBinding.single
#print axioms Feelite.NumericBinding.flexible
