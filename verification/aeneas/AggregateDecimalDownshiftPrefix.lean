import AggregateDecimalDownshiftSpec

namespace Feelite.AggregateDecimalDownshift

open AggregateDecimalDownshiftSpec
open Aeneas Aeneas.Std
open DivisionCorePremises (WordIter mapOrModel rPositionModel wordsValue)
open DivisionProof (Trimmed checked words_append words_replicate_zero)
open feelite_decnum
open private extractedMapOr extractedRPosition from DivisionCorePremises
open private search_used from DivisionWordProofs

structure ContractsUpTo (W S : Nat) : Prop where
  searchLast : ∀ it : WordIter, it.i = 0 → it.slice.val.length ≤ S →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest)
  usedLength : extractedMapOr none = .ok 0#usize ∧
    ∀ i : Usize, i.val < Usize.max → extractedMapOr (some i) = mapOrModel (some i)
  division : ∀ (words : Words) (divisor : U64), 0 < words.val.length →
    words.val.length ≤ W →
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 19 ∧ divisor.val = 10 ^ k) →
    ∃ r q, div_word.div_word_in_place words divisor = .ok (r, q) ∧
      q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * divisor.val + r.val ∧ r.val < divisor.val

theorem ContractsUpTo.of_full {W : Nat} (c : Contracts) : ContractsUpTo W W :=
  ⟨fun it start _ => c.searchLast it start, c.usedLength, fun w d h _ k => c.division w d h k⟩

theorem used_correct_bounded {W : Nat} (c : ContractsUpTo W W)
    (s : Words) (width : s.val.length ≤ W) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [DivisionProof.search_bind (f := extractedRPosition) (c.searchLast ⟨s, 0⟩ rfl width) _
    fun _ _ _ => rfl]
  simpa only [rPositionModel] using
    search_used (bound := Usize.max) c.usedLength s.val s rfl s.property

theorem used_correct (c : Contracts) (s : Words) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val :=
  used_correct_bounded (ContractsUpTo.of_full (W := Usize.max) c) s s.property

theorem small_power10_correct (p : U32) (h : p.val ≤ 19) :
    ∃ d, decimal_limb.small_power10 p = .ok d ∧ d.val = 10 ^ p.val := by
  obtain ⟨index, hCast, hValue⟩ := checked
    (UScalar.cast_inBounds_spec .Usize p (by scalar_tac))
  change index.val = p.val at hValue
  simp only [decimal_limb.small_power10, decimal_limb.WORD_POWERS10, hCast, Std.bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, Array.make_val, hValue]
  interval_cases hp : p.val <;> simp

theorem prefix_division_bounded {W : Nat} (c : ContractsUpTo W W)
    (s : Slice U64) (width : s.val.length ≤ W) (u : Usize)
    (hu : Trimmed s.val u.val) (hn : 0 < u.val)
    (k : U32) (hk : 1 ≤ k.val) (hk' : k.val ≤ 19) :
    ∃ (pre : Slice U64) (back : Slice U64 → Slice U64) (d r : U64) (q : Slice U64) (u' : Usize),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64) s
        ⟨u⟩ = .ok (pre, back) ∧
      decimal_limb.small_power10 k = .ok d ∧
      div_word.div_word_in_place pre d = .ok (r, q) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
        (back q) ⟨u⟩ = .ok q ∧
      payload.integer_words q = .ok u' ∧
      (back q).val.length = s.val.length ∧ Trimmed (back q).val u'.val ∧
      wordsValue s.val = wordsValue (back q).val * 10 ^ k.val + r.val ∧
      r.val < 10 ^ k.val := by
  have hRange : u ≤ s.length := hu.1
  obtain ⟨⟨pre, back⟩, hIndexMut, hPrefix, hPrefixLen, hBack⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨u⟩ s hRange)
  change pre.val = s.val.slice 0 u.val at hPrefix
  rw [List.slice_zero_j] at hPrefix
  change pre.val.length = u.val at hPrefixLen
  obtain ⟨d, hPower, hDivisor⟩ := small_power10_correct k hk'
  obtain ⟨r, q, hDivision, hQuotientLen, hEquation, hRemainder⟩ :=
    c.division pre d (hPrefixLen.symm ▸ hn) (hPrefixLen.symm ▸ (hu.1.trans width))
      ⟨k.val, hk, hk', hDivisor⟩
  have hQuotientLen := hQuotientLen.trans hPrefixLen
  obtain ⟨u', hUsed, hTrim⟩ := used_correct_bounded c q
    (hQuotientLen.symm ▸ (hu.1.trans width))
  have hQuotientFits : q.val.length ≤ s.val.length := hQuotientLen ▸ hu.1
  have hUpdated : (back q).val = q.val ++ s.val.drop u.val := by
    rw [hBack, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
      Nat.min_eq_left hQuotientFits, List.take_of_length_le le_rfl, hQuotientLen]
  have hUpdatedLen : (back q).val.length = s.val.length := by
    rw [hBack, List.length_setSlice!]
  have hUpdatedValue : wordsValue (back q).val = wordsValue q.val := by
    rw [hUpdated, words_append, hu.2.1, words_replicate_zero, Nat.mul_zero, Nat.add_zero]
  have hReadRange : u ≤ (back q).length := by
    change u.val ≤ (back q).val.length
    rw [hUpdatedLen]
    exact hu.1
  obtain ⟨readBack, hIndex, hReadValue, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ (back q) hReadRange)
  have hReadBack : readBack = q := by
    apply Slice.ext
    change readBack.val = (back q).val.slice 0 u.val at hReadValue
    rw [hReadValue, List.slice_zero_j, hUpdated, ← hQuotientLen, List.take_append]
    simp
  subst readBack
  refine ⟨pre, back, d, r, q, u', hIndexMut, hPower, hDivision, hIndex, hUsed, hUpdatedLen,
    ?_, ?_, hDivisor ▸ hRemainder⟩
  · refine ⟨hUpdatedLen.symm ▸ hTrim.1.trans hQuotientFits, ?_, ?_⟩
    · rw [hUpdatedLen, hUpdated, List.drop_append_of_le_length hTrim.1, hTrim.2.1, hu.2.1,
        List.replicate_append_replicate, hQuotientLen]
      have hTrimLen := hTrim.1.trans_eq hQuotientLen
      have hUsedLen := hu.1
      congr 1
      omega
    · rw [hUpdated, List.take_append_of_le_length hTrim.1]
      exact hTrim.2.2
  · rw [hUpdatedValue, ← hDivisor, ← hEquation, hPrefix, hu.value]

theorem prefix_division (c : Contracts) (s : Slice U64) (u : Usize)
    (hu : Trimmed s.val u.val) (hn : 0 < u.val)
    (k : U32) (hk : 1 ≤ k.val) (hk' : k.val ≤ 19) :
    ∃ (pre : Slice U64) (back : Slice U64 → Slice U64) (d r : U64) (q : Slice U64) (u' : Usize),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64) s
        ⟨u⟩ = .ok (pre, back) ∧
      decimal_limb.small_power10 k = .ok d ∧
      div_word.div_word_in_place pre d = .ok (r, q) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
        (back q) ⟨u⟩ = .ok q ∧
      payload.integer_words q = .ok u' ∧
      (back q).val.length = s.val.length ∧ Trimmed (back q).val u'.val ∧
      wordsValue s.val = wordsValue (back q).val * 10 ^ k.val + r.val ∧
      r.val < 10 ^ k.val :=
  prefix_division_bounded (ContractsUpTo.of_full (W := Usize.max) c) s s.property u hu hn k hk hk'

end Feelite.AggregateDecimalDownshift
