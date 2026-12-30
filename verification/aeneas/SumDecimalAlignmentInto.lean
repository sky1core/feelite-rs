import SumDecimalAlignmentSpec

namespace Feelite.SumDecimalAlignment

open SumDecimalAlignmentSpec
open Aeneas Aeneas.Std Result
open DivisionCorePremises (radix wordsValue wordsValue_lt rPositionModel)
open DivisionProof (Trimmed checked words_append words_cons words_nil)
open feelite_decnum
open private extractedMapOr extractedRPosition from DivisionCorePremises
open private search_used from DivisionWordProofs

private theorem used_correct (c : ContractsFor extracted) (s : Words) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [DivisionProof.search_bind (f := extractedRPosition) (c.rPosition ⟨s, 0⟩ rfl) _
    fun _ _ _ => rfl]
  simpa only [rPositionModel] using
    search_used (bound := Usize.max) c.mapOr s.val s rfl s.property

private theorem last_nonzero_iff (xs : List U64) (hne : xs ≠ []) :
    (∀ w, xs.getLast? = some w → w.val ≠ 0) ↔
      radix ^ (xs.length - 1) ≤ wordsValue xs := by
  induction xs using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton xs last _ =>
    have hlast : (xs ++ [last]).getLast? = some last := by simp
    rw [hlast, words_append, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      words_cons, words_nil, Nat.mul_zero, Nat.add_zero]
    constructor
    · intro hn
      have hone : 1 ≤ last.val := Nat.pos_of_ne_zero (hn last rfl)
      calc
        radix ^ xs.length = radix ^ xs.length * 1 := (Nat.mul_one _).symm
        _ ≤ radix ^ xs.length * last.val := Nat.mul_le_mul_left _ hone
        _ ≤ wordsValue xs + radix ^ xs.length * last.val := Nat.le_add_left ..
    · intro h w hw hz
      cases Option.some.inj hw
      simp only [hz, Nat.mul_zero, Nat.add_zero] at h
      exact (Nat.not_le_of_gt (wordsValue_lt xs)) h

private theorem clean_of_full {xs : List U64} {u n : Nat} (h : Full xs u)
    (hvalue : wordsValue (xs.take u) = n) : Clean xs u n := by
  obtain ⟨hu, hsize, hfull⟩ := h
  have hlength := List.length_take_of_le hsize
  have hne : xs.take u ≠ [] := by
    intro he
    rw [he, List.length_nil] at hlength
    omega
  have hn : 0 < n := by
    rw [← hvalue]
    exact (Nat.pow_pos (by decide : 0 < radix)).trans_le hfull
  refine ⟨hsize, hvalue, by simp [hu.ne', hn.ne'], (last_nonzero_iff _ hne).2 ?_⟩
  rwa [hlength]

theorem into (c : ContractsFor extracted) (scale : Scaling feelite_decnum.decimal_limb.scale_words) :
    Target feelite_decnum.wide.mean.limb_workspace.scale_into := by
  intro input d output hCapacity
  obtain ⟨used, hUsed, hTrim⟩ := used_correct c input
  have hUsedLength := hTrim.1
  have hFits : used.val ≤ output.val.length := by omega
  obtain ⟨⟨outPrefix, back⟩, hIndexMut, _, hOutLength, hBack⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨used⟩ output hFits)
  obtain ⟨inPrefix, hIndex, hPrefix, hInLength⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ input hUsedLength)
  obtain ⟨copied, hCopy, hCopyEq⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 outPrefix inPrefix
      (hOutLength.trans hInLength.symm))
  subst copied
  change inPrefix.val = input.val.slice 0 used.val at hPrefix
  rw [List.slice_zero_j] at hPrefix
  have hPrefixLength : inPrefix.val.length = used.val := hInLength
  have hLength : (back inPrefix).val.length = output.val.length := by
    rw [hBack, List.length_setSlice!]
  have hCopied : (back inPrefix).val.take used.val = input.val.take used.val := by
    have hSplice : (back inPrefix).val = inPrefix.val ++ output.val.drop used.val := by
      rw [hBack, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
        Nat.min_eq_left (show inPrefix.val.length ≤ output.val.length by rwa [hPrefixLength]),
        List.take_length, hPrefixLength]
    rw [hSplice, List.take_left' hPrefixLength, hPrefix]
  simp only [wide.mean.limb_workspace.scale_into, hUsed, Std.bind_ok,
    Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hIndexMut,
    Slice.index_SliceIndexRangeToUsizeSliceInst, hIndex]
  change ∃ v out, Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64
    outPrefix inPrefix) _ = .ok (v, out) ∧ _
  rw [hCopy, Std.bind_ok]
  by_cases hZero : used = 0#usize
  · have hValue : wordsValue input.val = 0 := by
      simpa only [hZero, show (0#usize).val = 0 from rfl, List.take_zero, words_nil]
        using hTrim.value.symm
    refine ⟨0#usize, back inPrefix, by rw [ite_eq_left hZero], hLength, ?_⟩
    simp [Clean, hValue, show (0#usize).val = 0 from rfl]
  · have hPos : 0 < used.val := Nat.pos_of_ne_zero (fun hv => hZero ((UScalar.eq_equiv ..).2 hv))
    have hPrefixNonempty : inPrefix.val ≠ [] := by
      intro he
      rw [he, List.length_nil] at hPrefixLength
      omega
    have hFull : Full (back inPrefix).val used.val := by
      refine ⟨hPos, by rwa [hLength], ?_⟩
      rw [hCopied, ← hPrefix, ← hPrefixLength]
      apply (last_nonzero_iff _ hPrefixNonempty).1
      rw [hPrefix]
      exact hTrim.2.2
    obtain ⟨v, out, hScale, hOutSize, hOutFull, hValue⟩ :=
      scale (back inPrefix) used d hFull (by rw [hLength]; omega)
    rw [hCopied, hTrim.value] at hValue
    refine ⟨v, out, ?_, hOutSize.trans hLength, clean_of_full hOutFull hValue⟩
    rw [ite_eq_right hZero, hScale, Std.bind_ok]
    change Std.bind (massert (0#u64 = 0#u64)) _ = _
    rw [(massert_ok _).2 rfl, Std.bind_ok]

end Feelite.SumDecimalAlignment
