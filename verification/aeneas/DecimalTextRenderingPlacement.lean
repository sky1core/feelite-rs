import DecimalTextRenderingSpec
import Mathlib.Data.List.TakeWhile

namespace Feelite.DecimalTextRenderingPlacement

open DecimalTextRenderingSpec

def trimmed (raw : List Nat) : List Nat :=
  (raw.reverse.dropWhile (· == 48)).reverse

def adjusted (raw : List Nat) (e : Int) : Int :=
  e + (raw.length - (trimmed raw).length : Nat)

def place (negative : Bool) (digits : List Nat) (e : Int) : List Nat :=
  let point := (digits.length : Int) + e
  (if negative then [45] else []) ++
    if 0 ≤ e then digits ++ List.replicate e.toNat 48
    else if 0 < point then digits.take point.toNat ++ 46 :: digits.drop point.toNat
    else [48, 46] ++ List.replicate (-point).toNat 48 ++ digits

structure DigitShape (raw : List Nat) (e : Int) : Prop where
  leading : raw.head? ≠ none ∧ raw.head? ≠ some 48
  decimal : ∀ d ∈ raw, 48 ≤ d ∧ d ≤ 57
  width : 1 ≤ (trimmed raw).length ∧ (trimmed raw).length ≤ 38
  integer : ((trimmed raw).length : Int) + adjusted raw e ≤ 38
  fractional : -38 ≤ adjusted raw e

def placed (negative : Bool) (raw : List Nat) (e : Int) : List Nat :=
  place negative (trimmed raw) (adjusted raw e)

private theorem place_eq (negative : Bool) (ds : List Nat) (e : Int) (hne : ds ≠ []) :
    place negative ds e =
      let places := (-e).toNat
      let unsigned := List.replicate (places + 1 - ds.length) 48 ++ ds ++
        List.replicate e.toNat 48
      let split := unsigned.length - places
      (if negative then [45] else []) ++ unsigned.take split ++
        if places = 0 then [] else 46 :: unsigned.drop split := by
  have hlen := List.length_pos_iff.mpr hne
  by_cases he : 0 ≤ e
  · have hn : (-e).toNat = 0 := by omega
    have hz : 0 + 1 - ds.length = 0 := by omega
    simp only [place, ite_eq_left he, hn, hz, List.replicate_zero, List.nil_append,
      Nat.sub_zero, List.take_length, ite_true, List.append_nil]
  have hint : e.toNat = 0 := by omega
  have hn : (-e).toNat ≠ 0 := by omega
  by_cases hp : 0 < (ds.length : Int) + e
  · have hz : (-e).toNat + 1 - ds.length = 0 := by omega
    have hs : ds.length - (-e).toNat = (ds.length + e : Int).toNat := by omega
    simp only [place, ite_eq_right he, ite_eq_left hp, ite_eq_right hn, hint, hz, List.replicate_zero,
      List.append_nil, List.nil_append, hs, List.append_assoc]
  · have hz : (-e).toNat + 1 - ds.length = (-(ds.length + e : Int)).toNat + 1 := by omega
    have hs : (List.replicate ((-(ds.length + e : Int)).toNat + 1) 48 ++ ds).length -
        (-e).toNat = 1 := by
      rw [List.length_append, List.length_replicate]
      omega
    simp only [place, ite_eq_right he, ite_eq_right hp, ite_eq_right hn, hint, hz, List.replicate_zero,
      List.append_nil, hs]
    simp [List.replicate_succ, List.append_assoc]

theorem place_normal (m e : Int) (hm : m ≠ 0) :
    place (decide (m < 0)) ((Nat.digits 10 m.natAbs).reverse.map (48 + ·)) e =
      normalCodes m e := by
  have h : Nat.digits 10 m.natAbs ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  rw [place_eq _ _ _ (by simp [h])]
  simp only [normalCodes, decide_eq_true_eq]

theorem placed_length {raw : List Nat} {e : Int} (s : DigitShape raw e) (negative : Bool) :
    (placed negative raw e).length ≤ 41 := by
  have hs : (if negative then [45] else ([] : List Nat)).length ≤ 1 := by
    cases negative <;> decide
  have hi := s.integer
  have hf := s.fractional
  have hw := s.width
  unfold placed place
  rw [List.length_append]
  split_ifs <;>
    simp only [List.length_append, List.length_replicate, List.length_take, List.length_drop,
      List.length_cons, List.length_nil] <;> omega

theorem placed_ascii {raw : List Nat} {e : Int} (s : DigitShape raw e) (negative : Bool) :
    ∀ c ∈ placed negative raw e, c < 128 := by
  have digits : ∀ c ∈ trimmed raw, c < 128 := by
    intro c hc
    have h := List.mem_reverse.mp hc
    have hn : c ∈ raw := List.mem_reverse.mp ((List.dropWhile_sublist (· == 48)).subset h)
    have := s.decimal c hn
    omega
  intro c hc
  unfold placed place at hc
  rcases List.mem_append.mp hc with h | h
  · split at h <;> simp_all
  split_ifs at h
  · rcases List.mem_append.mp h with h | h
    · exact digits c h
    · have := (List.mem_replicate.mp h).2
      omega
  · rcases List.mem_append.mp h with h | h
    · exact digits c (List.mem_of_mem_take h)
    · rcases List.mem_cons.mp h with h | h
      · omega
      · exact digits c (List.mem_of_mem_drop h)
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · simp at h
        omega
      · have := (List.mem_replicate.mp h).2
        omega
    · exact digits c h

end Feelite.DecimalTextRenderingPlacement
