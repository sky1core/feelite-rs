import DivisionFinalStatementTypes
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

namespace Feelite.DivisionProof
open Aeneas Aeneas.Std Result
open DivisionCorePremises DivisionSpec
open feelite_decnum
open private extractedMapOr extractedRPosition extractedIterCmp from DivisionCorePremises

theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem coefficient_words (a : Uint256) : coefficientValue a = wordsValue a.val := rfl

@[simp] theorem slice_array_val {n : Usize} (a : Array U64 n) :
    a.to_slice.val = a.val := by simp [Array.to_slice]

theorem uint256_length (a : Uint256) : a.val.length = 4 := by exact a.property

theorem uint256_slice_length (a : Uint256) : a.to_slice.val.length = 4 := by
  rw [slice_array_val, uint256_length]

theorem coefficient_bound (a : Uint256) : coefficientValue a < capacity :=
  coefficientValue_lt a

@[simp] theorem words_cons (x : U64) (xs : List U64) :
    wordsValue (x :: xs) = x.val + radix * wordsValue xs := rfl

@[simp] theorem words_nil : wordsValue [] = 0 := rfl

theorem wordsValue_injective {left right : List U64}
    (lengths : left.length = right.length) (values : wordsValue left = wordsValue right) :
    left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a left ih =>
    cases right with
    | nil => simp at lengths
    | cons b right =>
      have ha : a.val < radix := U64.lt_succ_max a
      have hb : b.val < radix := U64.lt_succ_max b
      have low := congrArg (fun n => n % radix) values
      simp only [words_cons, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at low
      have same : a = b := (UScalar.eq_equiv a b).2 low
      subst b
      have tail : wordsValue left = wordsValue right := by
        simp only [words_cons] at values
        have products := Nat.add_left_cancel values
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < radix) products
      have lengths' : left.length = right.length := by simpa using lengths
      exact congrArg (List.cons a) (ih lengths' tail)

theorem words_append (xs ys : List U64) :
    wordsValue (xs ++ ys) = wordsValue xs + radix ^ xs.length * wordsValue ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append, words_cons, ih, words_cons, List.length_cons, pow_succ]
    ring

theorem words_zero (xs : List U64) : wordsValue xs = 0 ↔ ∀ w ∈ xs, w = 0#u64 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.forall_mem_cons, ← ih, words_cons, UScalar.eq_equiv, Nat.add_eq_zero_iff,
      Nat.mul_eq_zero]
    simp [radix]

@[simp] theorem words_replicate_zero (n : Nat) :
    wordsValue (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, words_cons, ih]
    exact Nat.add_zero 0

theorem four_words (xs : List U64) (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩ := xs
  all_goals simp_all

theorem or_zero (a b : U64) :
    (a ||| b) = 0#u64 ↔ a = 0#u64 ∧ b = 0#u64 := by
  simp only [UScalar.eq_equiv_bv_eq]
  exact BitVec.or_eq_zero_iff

theorem is_zero_correct (x : Uint256) :
    Uint256.is_zero x = .ok (decide (coefficientValue x = 0)) := by
  obtain ⟨a,b,c,d,hw⟩ := four_words x.val x.property
  unfold Uint256.is_zero
  simp only [Array.index_usize, Array.getElem?_Usize_eq, hw,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.lift, Std.bind_ok]
  apply congrArg Result.ok
  simp only [coefficient_words, hw]
  rw [decide_eq_decide]
  simp only [words_zero, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, or_zero, and_assoc]

def Trimmed (xs : List U64) (n : Nat) : Prop :=
  n ≤ xs.length ∧ xs.drop n = List.replicate (xs.length - n) 0#u64 ∧
  (∀ last, (xs.take n).getLast? = some last → last.val ≠ 0)

theorem Trimmed.value {xs : List U64} {n : Nat} (h : Trimmed xs n) :
    wordsValue (xs.take n) = wordsValue xs := by
  conv_rhs => rw [← List.take_append_drop n xs]
  rw [words_append, h.2.1, words_replicate_zero, Nat.mul_zero, Nat.add_zero]

theorem search_used_by (f : Option Usize → Result Usize) {bound : Nat}
    (mapOr : f none = .ok 0#usize ∧
      ∀ i, i.val < bound → f (some i) = mapOrModel (some i))
    (xs : List U64) (s : Slice U64) (hs : s.val = xs) (hmax : xs.length ≤ bound) :
    ∃ u, Std.bind (Feelite.SliceSearch.nonzeroFromBack xs.length ⟨s, 0⟩)
      (fun (o, _) => f o) = .ok u ∧ Trimmed xs u.val := by
  subst hs
  exact Feelite.SliceSearch.nonzeroFromBack_used f mapOr.1 mapOr.2 s hmax

private theorem search_used {bound : Nat}
    (mapOr : extractedMapOr none = .ok 0#usize ∧
      ∀ i, i.val < bound → extractedMapOr (some i) = mapOrModel (some i))
    (xs : List U64) (s : Slice U64) (hs : s.val = xs) (hmax : xs.length ≤ bound) :
    ∃ u, Std.bind (Feelite.SliceSearch.nonzeroFromBack xs.length ⟨s, 0⟩)
      (fun (o, _) => extractedMapOr o) = .ok u ∧ Trimmed xs u.val :=
  search_used_by extractedMapOr mapOr xs s hs hmax

theorem search_bind {β : Type} {f : WordIter → Result (Option Usize × WordIter)} {it : WordIter}
    (search : ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, f it = .ok (i, rest))
    (k : Option Usize × WordIter → Result β) (index : ∀ o rest rest', k (o, rest) = k (o, rest')) :
    Std.bind (f it) k = Std.bind (rPositionModel it) k := by
  obtain ⟨⟨i, rest₀⟩, model⟩ := Feelite.SliceSearch.nonzeroFromBack_ok it.slice.val.length it
  obtain ⟨rest, hr⟩ := search i rest₀ model
  rw [hr, show rPositionModel it = _ from model, Std.bind_ok, Std.bind_ok, index]

theorem integer_words_correct (c : Contracts) (s : Slice U64)
    (hsize : s.val.length = 4 ∨ s.val.length = 8) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [search_bind (f := extractedRPosition) (c.1.rPosition ⟨s, 0⟩ rfl hsize) _ fun _ _ _ => rfl]
  simpa only [rPositionModel] using
    search_used (bound := 8) c.1.mapOr s.val s rfl (by omega)

end Feelite.DivisionProof
