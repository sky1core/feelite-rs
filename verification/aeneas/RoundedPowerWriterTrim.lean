import PowerWriterProbe
import RoundedPowerExtractedSpec
import SliceSearch

namespace Feelite.RoundedPowerWriterTrim

open Aeneas Aeneas.Std Result
open PowerWriter.feelite_decnum
open Feelite.RoundedPowerExtracted (limbs)

noncomputable section

def usedWords : List U64 → Nat
  | [] => 0
  | w :: ws =>
    if usedWords ws = 0 ∧ w = 0#u64 then 0 else usedWords ws + 1

theorem used_bound (xs : List U64) : usedWords xs ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => simp only [usedWords, List.length_cons]; split <;> omega

private theorem limbs_cons (w : U64) (ws : List U64) :
    limbs (w :: ws) = w.val + 18446744073709551616 * limbs ws := rfl

theorem used_zero (xs : List U64) : usedWords xs = 0 ↔ limbs xs = 0 := by
  induction xs with
  | nil => simp [usedWords, limbs]
  | cons w ws ih =>
    rw [usedWords, limbs_cons]
    have zeroW : w = 0#u64 ↔ w.val = 0 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    split
    · rename_i h
      rw [ih.mp h.1, zeroW.mp h.2]
    · rename_i h
      constructor
      · omega
      · intro z
        exact False.elim (h ⟨ih.mpr (by omega), zeroW.mpr (by omega)⟩)

theorem trim_value (xs : List U64) : limbs (xs.take (usedWords xs)) = limbs xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : usedWords (w :: ws) = 0
    · have hz := (used_zero _).mp h
      rw [h, List.take_zero, hz]
      rfl
    · simp only [usedWords] at h ⊢
      split
      · rename_i hh
        exact False.elim (h (ite_eq_left hh))
      · rw [List.take_succ_cons, limbs_cons, limbs_cons, ih]

theorem trimmed_tail_zero (xs : List U64) : limbs (xs.drop (usedWords xs)) = 0 := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : usedWords (w :: ws) = 0
    · have hz := (used_zero _).mp h
      simpa [h] using hz
    · simp only [usedWords] at h ⊢
      split
      · rename_i hh
        exact False.elim (h (ite_eq_left hh))
      · rw [List.drop_succ_cons, ih]

abbrev WordIter := core.slice.iter.Iter U64

private def rightmost (s : Slice U64) : Option Usize :=
  if h : usedWords s.val = 0 then none else
  some (Usize.ofNatCore (usedWords s.val - 1) (by
    have := (used_bound s.val).trans s.property
    scalar_tac))

private theorem empty (xs : List U64) (all : ∀ w ∈ xs, (w != 0#u64) = false) :
    usedWords xs = 0 := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    have hz : w = 0#u64 := by simpa using all w List.mem_cons_self
    rw [usedWords, ite_eq_left ⟨ih (fun x h => all x (List.mem_cons_of_mem w h)), hz⟩]

private theorem prepend (xs ys : List U64) (active : usedWords ys ≠ 0) :
    usedWords (xs ++ ys) = xs.length + usedWords ys := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    rw [List.cons_append, usedWords, ih, ite_eq_right (by omega), List.length_cons]
    omega

theorem position (s : Slice U64) {i} (h : SliceSearch.Last (· != 0#u64) s.val i) :
    i = rightmost s := by
  cases i with
  | none => simp [rightmost, empty s.val h]
  | some i =>
    obtain ⟨xs, w, ys, shape, index, hit, rest⟩ := h
    have nonzero : w ≠ 0#u64 := by simpa using hit
    have one : usedWords (w :: ys) = 1 := by
      rw [usedWords, ite_eq_right (fun bad => nonzero bad.2), empty ys rest]
    have len : usedWords s.val = xs.length + 1 := by
      rw [shape, prepend xs (w :: ys) (by omega), one]
    unfold rightmost
    rw [dite_eq_right (by omega)]
    apply congrArg some
    apply UScalar.eq_of_val_eq
    change i.val = usedWords s.val - 1
    omega

abbrev RightmostFn := WordIter → Result (Option Usize × WordIter)
abbrev MapOrFn :=
  core.ops.function.FnOnce Unit Usize Usize → Option Usize → Usize → Unit → Result Usize

abbrev extractedRightmost : RightmostFn := fun it =>
  PowerWriter.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (PowerWriter.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (PowerWriter.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
    it ()

abbrev extractedMapOr : MapOrFn := fun inst o d captures =>
  PowerWriter.feelite_decnum.core.option.Option.map_or inst o d captures

structure StdContractsFor (rposition : RightmostFn) (mapOr : MapOrFn) : Prop where
  rightmostResult : ∀ s, ∃ next, rposition ⟨s, 0⟩ = .ok (rightmost s, next)
  mapOrResult : ∀ inst o d captures, mapOr inst o d captures =
    (match o with
    | none => .ok d
    | some i => inst.call_once captures i)

abbrev StdContracts := StdContractsFor extractedRightmost extractedMapOr

private def rightmostModel : RightmostFn := fun it =>
  let pos := rightmost it.slice
  let rest := it.slice.val.take (pos.map (·.val) |>.getD 0)
  .ok (pos, ⟨Slice.from rest ((List.length_take_le' _ _).trans it.slice.property), it.i⟩)

private def mapOrModel : MapOrFn := fun inst o d captures => match o with
  | none => .ok d
  | some i => inst.call_once captures i

theorem standardPremisesSatisfiable : ∃ r m, StdContractsFor r m :=
  ⟨rightmostModel, mapOrModel, ⟨fun _ => ⟨_, rfl⟩, fun _ _ _ _ => rfl⟩⟩

private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem integer_words_correct (std : StdContracts) (s : Slice U64) :
    ∃ u, payload.integer_words s = .ok u ∧ u.val = usedWords s.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  obtain ⟨_, hr⟩ := std.rightmostResult s
  change ∃ u, Std.bind (extractedRightmost ⟨s, 0⟩) _ = .ok u ∧ _
  rw [hr, Std.bind_ok]
  change ∃ u, extractedMapOr _ (rightmost s) 0#usize () = .ok u ∧ _
  rw [std.mapOrResult]
  by_cases h : usedWords s.val = 0
  · simp [rightmost, h]
  · unfold rightmost
    rw [dite_eq_right h]
    let i := Usize.ofNatCore (usedWords s.val - 1) (by
      have := (used_bound s.val).trans s.property
      scalar_tac)
    have hiv : i.val = usedWords s.val - 1 := rfl
    obtain ⟨u, hu, hv⟩ := checked
      (Usize.add_spec (x := i) (y := 1#usize) (by
        have := (used_bound s.val).trans s.property
        scalar_tac))
    change ((i + 1#usize) : Result Usize) = .ok u at hu
    change u.val = i.val + 1 at hv
    exact ⟨u, hu, by omega⟩

#print axioms integer_words_correct
#print axioms standardPremisesSatisfiable

end

end Feelite.RoundedPowerWriterTrim
