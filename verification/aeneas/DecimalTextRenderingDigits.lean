import DecimalTextRenderingPlacement
import PublicClassificationWriter
import PublicClassificationSpecEquivalence

namespace Feelite.DecimalTextRenderingDigits

open Aeneas.Std
open PublicClassificationPremises (CoefficientDigitsFn DigitBuffer)
open PublicClassificationSpec (coefficientValue)
open PublicClassificationSpecIndependent (Decimal signedValue IsNormalForm stripTens)
open DecimalTextRenderingPlacement
open feelite.feelite_decnum (Uint256)

def digits (c : Nat) : List Nat :=
  (Nat.digits 10 c).reverse.map (48 + ·)

def Frame (writer : CoefficientDigitsFn) (c : Uint256) (raw : List Nat) : Prop :=
  let buffer : DigitBuffer := Aeneas.Std.Array.repeat 78#usize 0#u8
  ∃ i updated, writer c buffer = .ok (i, updated) ∧ i.val + raw.length = 78 ∧
    updated.val.take i.val = buffer.val.take i.val ∧
    (updated.val.drop i.val).map (fun b => b.val) = raw

theorem frame_unique {writer : CoefficientDigitsFn} {c : Uint256} {a b : List Nat}
    (ha : Frame writer c a) (hb : Frame writer c b) : a = b := by
  obtain ⟨i, u, h, _, _, eq⟩ := ha
  obtain ⟨j, v, h', _, _, eq'⟩ := hb
  rw [h] at h'
  cases Result.ok_injective h'
  exact eq.symm.trans eq'

theorem writer_frame {writer : CoefficientDigitsFn} (hw : PublicClassificationWriter.WriterResult writer)
    {c : Uint256} (hc : coefficientValue c ≠ 0) :
    Frame writer c (digits (coefficientValue c)) := by
  obtain ⟨i, u, bs, top, h, split, hi, hp, hd⟩ :=
    hw c (Aeneas.Std.Array.repeat 78#usize 0#u8)
  have hs := PublicClassificationWriter.split_digits split
  rw [ite_eq_right hc] at hs
  rw [hs] at hi hd
  exact ⟨i, u, h, by simpa only [digits, List.length_map, List.length_reverse] using hi, hp, hd⟩

theorem digits_shape {c : Nat} (hc : c ≠ 0) :
    ((digits c).head? ≠ none ∧ (digits c).head? ≠ some 48) ∧
      ∀ d ∈ digits c, 48 ≤ d ∧ d ≤ 57 := by
  constructor
  · have hn : Nat.digits 10 c ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hc
    rw [digits, List.head?_map, List.head?_reverse, List.getLast?_eq_some_getLast hn]
    have := Nat.getLast_digit_ne_zero 10 hc
    simp [this]
  · intro d hd
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hd
    have := Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hn)
    omega

private theorem trim_pow {m : Nat} (k : Nat) (hm : ¬10 ∣ m) (e : Int) :
    trimmed (digits (m * 10 ^ k)) = digits m ∧
    adjusted (digits (m * 10 ^ k)) e = e + (k : Int) := by
  have hn : m ≠ 0 := by omega
  have hd : Nat.digits 10 (m * 10 ^ k) = List.replicate k 0 ++ Nat.digits 10 m := by
    rw [mul_comm, Nat.digits_base_pow_mul (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]
  have ht : trimmed (digits (m * 10 ^ k)) = digits m := by
    simp only [trimmed, digits, hd, List.map_reverse, List.reverse_reverse, List.map_append,
      List.map_replicate]
    rw [List.dropWhile_append_of_pos (by simp),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    have : m % 10 ≠ 0 := by omega
    simp [this]
  refine ⟨ht, ?_⟩
  rw [adjusted, ht]
  simp only [digits, hd, List.length_map, List.length_reverse, List.length_append,
    List.length_replicate, Nat.add_sub_cancel]

private theorem coeff_eq (c : Uint256) :
    PublicClassificationSpecIndependent.coefficientValue c = coefficientValue c := by
  unfold PublicClassificationSpecIndependent.coefficientValue coefficientValue
  induction c.val with
  | nil => rfl
  | cons w rest ih => simp only [PublicClassificationSpecIndependent.limbsValue, List.foldr_cons, ih]

theorem signed_zero {d : Decimal} (h : coefficientValue d.coefficient = 0) :
    signedValue d = 0 := by
  simp [signedValue, PublicClassificationSpecIndependent.exactValue, coeff_eq, h, PublicClassificationSpecIndependent.valueOf]

theorem normalized_digits {d : Decimal} (hc : coefficientValue d.coefficient ≠ 0) :
    let raw := digits (coefficientValue d.coefficient)
    ∃ m : Int, IsNormalForm (signedValue d) m (adjusted raw d.exponent.val) ∧
      trimmed raw = digits m.natAbs ∧ d.negative = decide (m < 0) := by
  let c := coefficientValue d.coefficient
  let m := (stripTens c c).1
  let k := (stripTens c c).2
  have hm : ¬10 ∣ m := PublicClassificationSpecIndependent.stripTens_not_dvd c c hc le_rfl
  have hn : m ≠ 0 := by omega
  have hc' : c = m * 10 ^ k := PublicClassificationSpecIndependent.stripTens_eq c c
  have ht : trimmed (digits c) = digits m ∧
      adjusted (digits c) d.exponent.val = d.exponent.val + k := by
    rw [hc']
    exact trim_pow k hm _
  have hnf : IsNormalForm (PublicClassificationSpecIndependent.exactValue d.coefficient d.exponent) m
      (adjusted (digits c) d.exponent.val) := by
    rw [ht.2, PublicClassificationSpecIndependent.exactValue, coeff_eq]
    exact PublicClassificationSpecIndependent.valueOf_normalForm c d.exponent.val hc
  dsimp only
  cases hsign : d.negative
  · refine ⟨(m : Int), ?_, ?_, ?_⟩
    · simpa only [signedValue, hsign, Bool.false_eq_true, ite_false, one_mul] using hnf
    · exact ht.1
    · simp
  · refine ⟨-(m : Int), ?_, ?_, ?_⟩
    · rw [signedValue, hsign, ite_eq_left rfl, neg_one_mul]
      exact (PublicClassificationSpecIndependent.isNormalForm_neg _ _ _).mpr hnf
    · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using ht.1
    · simp [Nat.pos_of_ne_zero hn]

end Feelite.DecimalTextRenderingDigits
