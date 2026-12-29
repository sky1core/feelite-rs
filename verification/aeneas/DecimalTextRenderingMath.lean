import DecimalTextRenderingSpec

namespace Feelite.DecimalTextRenderingMath

open PublicClassificationSpecIndependent (IsNormalForm Publishable normalForm_unique ten_zpow_ne)
open DecimalTextRenderingSpec (Plain normalCodes)

private theorem normal_mantissa_ne_zero {q : ℚ} {m t : Int} (h : IsNormalForm q m t) :
    m ≠ 0 := by
  rintro rfl
  exact h.1 (dvd_zero 10)

private theorem normal_value_ne_zero {q : ℚ} {m t : Int} (h : IsNormalForm q m t) :
    q ≠ 0 := by
  rw [h.2]
  exact mul_ne_zero (by exact_mod_cast normal_mantissa_ne_zero h) (ten_zpow_ne t)

theorem plain_unique {q : ℚ} {a b : List Nat} (ha : Plain q a) (hb : Plain q b) : a = b := by
  rcases ha with ⟨hq, rfl⟩ | ⟨m, t, ha, rfl⟩
  · rcases hb with ⟨_, rfl⟩ | ⟨_, _, hb, _⟩
    · rfl
    · exact (normal_value_ne_zero hb hq).elim
  · rcases hb with ⟨hq, _⟩ | ⟨m', t', hb, rfl⟩
    · exact (normal_value_ne_zero ha hq).elim
    · obtain ⟨rfl, rfl⟩ := normalForm_unique ha hb
      rfl

private theorem padded_digits_ascii {digits : List Nat} (h : ∀ d ∈ digits, d < 128)
    {before after c : Nat} (hc : c ∈ List.replicate before 48 ++ digits ++
      List.replicate after 48) : c < 128 := by
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · rw [List.eq_of_mem_replicate hc]
    decide
  · exact h c hc
  · rw [List.eq_of_mem_replicate hc]
    decide

private theorem normal_codes_ascii (m t : Int) (c : Nat) (hc : c ∈ normalCodes m t) :
    c < 128 := by
  have hd : ∀ d ∈ (Nat.digits 10 m.natAbs).reverse.map (48 + ·), d < 128 := by
    intro d hd
    obtain ⟨digit, hmem, rfl⟩ := List.mem_map.mp hd
    have := Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hmem)
    omega
  unfold normalCodes at hc
  simp only [List.mem_append] at hc
  rcases hc with (hsign | htake) | hfrac
  · split at hsign <;> simp_all
  · exact padded_digits_ascii hd (List.mem_of_mem_take htake)
  · split at hfrac
    · simp at hfrac
    · rcases List.mem_cons.mp hfrac with rfl | hdrop
      · decide
      · exact padded_digits_ascii hd (List.mem_of_mem_drop hdrop)

theorem plain_ascii {q : ℚ} {codes : List Nat} (h : Plain q codes) : ∀ c ∈ codes, c < 128 := by
  rcases h with ⟨_, rfl⟩ | ⟨m, t, _, rfl⟩
  · simp
  · exact normal_codes_ascii m t

theorem normal_bounds {q : ℚ} {m t : Int} (hp : Publishable q) (h : IsNormalForm q m t) :
    (Nat.digits 10 m.natAbs).length ≤ 38 ∧
    (((Nat.digits 10 m.natAbs).length : Nat) : Int) + t ≤ 38 ∧ -38 ≤ t := by
  rcases hp with hzero | ⟨hrange, hsignificant, _, hfractional⟩
  · exact (normal_value_ne_zero h hzero).elim
  let digits := (Nat.digits 10 m.natAbs).length
  have hsignificant' : digits ≤ 38 := le_of_not_gt fun hd => hsignificant ⟨m, t, h, hd⟩
  have hfractional' : -t ≤ 38 := le_of_not_gt fun ht => hfractional ⟨m, t, h, ht⟩
  have hdigits : 0 < digits := by
    apply List.length_pos_iff.mpr
    exact Nat.digits_ne_nil_iff_ne_zero.mpr (by simpa using normal_mantissa_ne_zero h)
  have hlower : 10 ^ (digits - 1) ≤ m.natAbs :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mp (by omega)
  have habs : |q| = (m.natAbs : ℚ) * 10 ^ t := by
    rw [h.2, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) t),
      Nat.cast_natAbs, Int.cast_abs]
  have hpow : (10 : ℚ) ^ ((digits : Int) + t - 1) ≤ |q| := by
    rw [show (digits : Int) + t - 1 = ((digits - 1 : Nat) : Int) + t by omega,
      zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast, habs]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlower)
      (zpow_nonneg (by norm_num) _)
  have hwidth := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 10)).mp
    (hpow.trans_lt hrange.2)
  exact ⟨hsignificant', by omega, by omega⟩

theorem plain_length {q : ℚ} {codes : List Nat} (hp : Publishable q) (h : Plain q codes) :
    1 ≤ codes.length ∧ codes.length ≤ 41 := by
  rcases h with ⟨_, rfl⟩ | ⟨m, t, h, rfl⟩
  · decide
  · obtain ⟨hdigits, hwidth, hfractional⟩ := normal_bounds hp h
    unfold normalCodes
    simp only [List.length_append, List.length_take, List.length_replicate,
      List.length_map, List.length_reverse]
    split_ifs <;> simp <;> omega

private theorem ascii_utf8_encode {codes : List Nat} (h : ∀ c ∈ codes, c < 128) :
    ((codes.map Char.ofNat).utf8Encode.data.toList.map UInt8.toNat) = codes := by
  induction codes with
  | nil => simp
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have hvalid : c.isValidChar := Or.inl (by omega)
    have hval : (Char.ofNat c).val.toNat = c := by
      rw [Char.ofNat, dite_eq_left hvalid]
      rfl
    have hsize : (Char.ofNat c).utf8Size = 1 := by
      rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le, hval]
      exact Nat.le_of_lt_succ hc
    have hbyte : (Char.ofNat c).val.toUInt8.toNat = c := by
      rw [UInt32.toNat_toUInt8, hval, Nat.mod_eq_of_lt (by omega)]
    rw [List.map_cons, List.utf8Encode_cons, List.utf8Encode_singleton,
      String.utf8EncodeChar_eq_singleton hsize, ByteArray.toList_data_append,
      List.toList_data_toByteArray, List.map_append, List.map_cons, List.map_nil, hbyte,
      List.singleton_append, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]

theorem plain_utf8 {q : ℚ} {codes : List Nat} (h : Plain q codes) :
    (String.ofList (codes.map Char.ofNat)).toUTF8.data.toList.map UInt8.toNat = codes := by
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact ascii_utf8_encode (plain_ascii h)

theorem plain_utf8_size {q : ℚ} {codes : List Nat} (h : Plain q codes) :
    (String.ofList (codes.map Char.ofNat)).toUTF8.size = codes.length := by
  simpa only [List.length_map, Array.length_toList, ByteArray.size_data] using
    congrArg List.length (plain_utf8 h)

end Feelite.DecimalTextRenderingMath
