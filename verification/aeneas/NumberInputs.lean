import NumberConstructionFinalStatementTypes
import PublicClassificationSpecEquivalence
import PublicClassificationProof

namespace Feelite.NumberInputs

open Aeneas Aeneas.Std
open PublicClassificationSpecIndependent NumberConstructionSpec
open feelite.feelite_decnum (Uint256)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open feelite.number (Number)

theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem filled {T : Type} (copy : core.clone.Clone T) (x : T) (n : Usize)
    (same : copy.clone x = .ok x) :
    alloc.vec.Vec.resize copy (.new T) n x ⦃ v => v.val = List.replicate n.val x ∧ v.length = n.val ⦄ := by
  obtain ⟨v, run, contents⟩ := checked (alloc.vec.Vec.resize_spec copy (.new T) n x same)
  rw [run, WP.spec_ok]
  have items : v.val = List.replicate n.val x := by simpa [List.resize] using contents
  exact ⟨items, by simpa [alloc.vec.Vec.length] using congrArg List.length items⟩

theorem zero (a : Uint256) :
    Uint256.is_zero a = .ok (decide (coefficientValue a = 0)) := by
  rw [PublicClassificationProof.is_zero_eq_decide, coefficientValue_eq]

theorem parts (d : Decimal) :
    ∃ n, FixedExactDecimal.from_parts d.coefficient d.exponent d.negative = .ok n ∧
      signedValue n = signedValue d := by
  unfold FixedExactDecimal.from_parts
  rw [zero, bind_ok]
  by_cases hc : coefficientValue d.coefficient = 0
  · simp [hc, signedValue, exactValue, valueOf]
  · simp [hc]

private theorem parsed_fields (c : U128) (e : I32) (negative : Bool) :
    ∃ n, Number.from_parsed_literal c e negative = .ok n ∧
      RestatementView.IsNarrow n ∧ signedValue (RestatementView.stored n).1 =
        parsedValue c e negative ∧ (RestatementView.stored n).2 = .Ok () := by
  obtain ⟨high, hh, hv, _⟩ :=
    checked (U128.ShiftRight_IScalar_spec c 64#i32 (by decide) (by decide))
  change high.val = c.val >>> 64 at hv
  rw [Nat.shiftRight_eq_div_pow] at hv
  have bound : high.val < 2 ^ 64 := by
    rw [hv, Nat.div_lt_iff_lt_mul (by decide)]
    exact c.hBounds
  let words := Array.make 2#usize [UScalar.cast .U64 c, UScalar.cast .U64 high]
  have magnitude :
      coefficientValue (Array.make 4#usize (words.val ++ [0#u64, 0#u64])) = c.val := by
    change (UScalar.cast .U64 c).val + 2 ^ 64 * (UScalar.cast .U64 high).val = c.val
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 high bound, UScalar.cast_val_eq]
    change c.val % 2 ^ 64 + 2 ^ 64 * high.val = c.val
    rw [hv, Nat.mod_add_div]
  have exponent : (⟨BitVec.ofInt 64 e.val⟩ : I64).val = e.val := by
    apply IScalar.ofInt_val_eq
    have hb : -(2 ^ 31 : Int) ≤ e.val ∧ e.val < 2 ^ 31 := e.hBounds
    change -(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63
    omega
  cases negative with
  | false =>
    refine ⟨.Narrow ⟨.Positive, e, words⟩, ?_, trivial, ?_, rfl⟩
    · simp only [Number.from_parsed_literal, hh, lift, bind_ok, feelite.number.NarrowNumber.new,
        feelite.number.NarrowFlags.new, Bool.false_eq_true, ite_false, words]
    · simp only [signedValue, exactValue, RestatementView.stored, RestatementView.narrowFields,
        RestatementView.narrowNegative, magnitude, exponent, parsedValue]
      rfl
  | true =>
    refine ⟨.Narrow ⟨.Negative, e, words⟩, ?_, trivial, ?_, rfl⟩
    · simp only [Number.from_parsed_literal, hh, lift, bind_ok, feelite.number.NarrowNumber.new,
        feelite.number.NarrowFlags.new, ite_true, words]
    · simp only [signedValue, exactValue, RestatementView.stored, RestatementView.narrowFields,
        RestatementView.narrowNegative, magnitude, exponent, parsedValue]

theorem parsed : Parsed Number.from_parsed_literal := by
  intro c e negative isPublic
  obtain ⟨n, run, _, same, domain⟩ := parsed_fields c e negative
  exact ⟨n, run, same, domain ▸ isPublic⟩

theorem parsed_is_narrow :
    ∀ (c : U128) (e : I32) (negative : Bool), ∃ n,
      Number.from_parsed_literal c e negative = .ok n ∧ RestatementView.IsNarrow n := by
  intro c e negative
  obtain ⟨n, run, narrow, _, _⟩ := parsed_fields c e negative
  exact ⟨n, run, narrow⟩

private theorem bounded (m len : Nat) (e : Int) (hl : len ≤ 38) (hm : m < 10 ^ len)
    (he : -38 ≤ e) (hi : (len : Int) + e ≤ 38) : Publishable (valueOf m e) := by
  rw [publishable_iff]
  by_cases hz : m = 0
  · exact Or.inl hz
  have hlen : digitCount m ≤ len := (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr hm
  have hpos : 0 < digitCount m :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hz)
  have hmin := (magnitude_at_least m e (-38) hz).mpr (by omega)
  have hmax : ¬(10 : ℚ) ^ (38 : Int) ≤ |valueOf m e| := by
    rw [magnitude_at_least m e 38 hz]
    omega
  have hstrip : (stripTens m m).1 ≤ m := calc
    _ ≤ (stripTens m m).1 * 10 ^ (stripTens m m).2 := Nat.le_mul_of_pos_right _ (by positivity)
    _ = m := (stripTens_eq m m).symm
  refine Or.inr ⟨⟨hmin, lt_of_not_ge hmax⟩, ?_, hmax, ?_⟩
  · exact not_le_of_gt ((hstrip.trans_lt hm).trans_le (Nat.pow_le_pow_right (by decide) hl))
  · unfold publicDigits
    omega

theorem small (m : Nat) (hm : m < 10 ^ 38) : Publishable (m : ℚ) := by
  simpa only [valueOf, zpow_zero, mul_one] using bounded m 38 0 le_rfl hm (by decide) (by decide)

theorem literalBounds : LiteralBounds := by
  intro d hd he
  let m := Nat.ofDigits 10 (prefixDigits d).reverse
  have h : Publishable (valueOf m d.exponent.val) := by
    rcases he with empty | ⟨he, hi⟩
    · apply Or.inl
      rw [valueOf_eq_zero]
      simp [m, prefixDigits, empty]
    · have hm := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (prefixDigits d).reverse)
        (by decide) (by simpa only [List.mem_reverse] using hd.2)
      have hlen : (prefixDigits d).reverse.length ≤ d.kept.val := by
        simp only [List.length_reverse, prefixDigits, List.length_map, List.length_take, min_le_left]
      exact bounded m d.kept.val d.exponent.val hd.1
        (hm.trans_le (Nat.pow_le_pow_right (by decide) hlen)) he hi
  change Publishable ((if d.negative then -1 else 1) * valueOf m d.exponent.val)
  split <;> simp only [neg_mul, one_mul, publishable_neg] <;> exact h

end Feelite.NumberInputs
