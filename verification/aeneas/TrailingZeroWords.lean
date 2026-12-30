import DecimalNormalizeExtract
import DivisionWordProofs

namespace Feelite.DecimalNormalization
set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]
open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionProof
open Feelite.DivisionSpec (coefficientValue)

abbrev NormalizeBack := Slice U64 → Slice U64 → Slice U64 × Slice U64

def TrailingZerosContract : Prop :=
  ∀ w : U64, ∃ n : U32, DecimalNormalizeExtract.core.num.U64.trailing_zeros w = .ok n ∧
    n.val ≤ 64 ∧ ∀ k ≤ 64, 2 ^ k ∣ w.val ↔ k ≤ n.val

def U32ToI128Contract : Prop :=
  ∀ u : U32, ∃ i : I128, DecimalNormalizeExtract.I128.Insts.CoreConvertFromU32.from u = .ok i ∧
    i.val = u.val

def SeparateDivContractFor (W : Nat) : Prop :=
  ∀ (words out : Slice U64) (d : U64), 0 < words.val.length → words.val.length ≤ W →
    (∃ k : Nat, 0 < k ∧ k ≤ 19 ∧ d.val = 10 ^ k) → words.val.length ≤ out.val.length →
    ∃ rem written, DecimalNormalizeExtract.div_word.div_word words d out = .ok (rem, written) ∧
      written.val.length = out.val.length ∧
      wordsValue words.val =
        wordsValue (written.val.take words.val.length) * d.val + rem.val ∧ rem.val < d.val

def InPlaceDivContractFor (W : Nat) : Prop :=
  ∀ (words : Slice U64) (d : U64), 0 < words.val.length → words.val.length ≤ W →
    (∃ k : Nat, 0 < k ∧ k ≤ 19 ∧ d.val = 10 ^ k) →
    ∃ rem q, DecimalNormalizeExtract.div_word.div_word_in_place words d = .ok (rem, q) ∧
      q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * d.val + rem.val ∧ rem.val < d.val

def TrimContractFor (W : Nat) : Prop :=
  ∀ words : Slice U64, words.val.length ≤ W →
    ∃ used, DecimalNormalizeExtract.payload.integer_words words = .ok used ∧ Trimmed words.val used.val

abbrev SeparateDivContract := SeparateDivContractFor 4
abbrev InPlaceDivContract := InPlaceDivContractFor 4
abbrev TrimContract := TrimContractFor 4

abbrev WordSliceIndex := core.slice.index.SliceIndexRangeToUsizeSlice U64

def NonzeroEnd (xs : List U64) : Prop :=
  ∀ last, xs.getLast? = some last → last.val ≠ 0

structure PrefixRun (w : Slice U64) (k : Usize) (q : Slice U64) : Prop where
  run : core.slice.index.Slice.index WordSliceIndex w { «end» := k } = .ok q
  val : q.val = w.val.take k.val
  length : q.val.length = k.val

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem prefixSlice (w : Slice U64) (k : Usize) (h : k.val ≤ w.val.length) :
    ∃ q, PrefixRun w k q := by
  obtain ⟨q, run, val, len⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨k⟩ w h)
  exact ⟨q, ⟨run, by simpa [List.slice] using val, len⟩⟩

structure MutPrefixRun (w : Slice U64) (k : Usize) (q : Slice U64) (back : Slice U64 → Slice U64) : Prop where
  run : core.slice.index.Slice.index_mut WordSliceIndex w { «end» := k } = .ok (q, back)
  val : q.val = w.val.take k.val
  length : q.val.length = k.val
  restored : ∀ part, (back part).val.length = w.val.length

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem mutPrefix (w : Slice U64) (k : Usize) (h : k.val ≤ w.val.length) :
    ∃ q back, MutPrefixRun w k q back := by
  obtain ⟨⟨q, back⟩, run, val, len, restored⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨k⟩ w h)
  exact ⟨q, back, ⟨run, by simpa [List.slice] using val, len, fun part => by
    rw [restored part, List.length_setSlice!]⟩⟩

theorem trim_written_prefix {W : Nat} (trim : TrimContractFor W) (written : Slice U64) (k : Usize)
    (size : k.val ≤ W) (bound : k.val ≤ written.val.length) :
    ∃ pre used output back, PrefixRun written k pre ∧
      DecimalNormalizeExtract.payload.integer_words pre = .ok used ∧
      MutPrefixRun written used output back ∧
      output.val.length ≤ k.val ∧ NonzeroEnd output.val ∧
      wordsValue output.val = wordsValue (written.val.take k.val) := by
  obtain ⟨pre, hpre⟩ := prefixSlice written k bound
  obtain ⟨used, run, hused⟩ := trim pre (hpre.length.trans_le size)
  have hle : used.val ≤ k.val := hused.1.trans hpre.length.le
  obtain ⟨output, back, hout⟩ := mutPrefix written used (hle.trans bound)
  have same : output.val = pre.val.take used.val := by
    rw [hout.val, hpre.val, List.take_take, min_eq_left hle]
  refine ⟨pre, used, output, back, hpre, run, hout, hout.length.trans_le hle, ?_, ?_⟩
  · unfold NonzeroEnd
    rw [same]
    exact hused.2.2
  · rw [same, hused.value, hpre.val]

theorem trim_full {W : Nat} (trim : TrimContractFor W) (w : Slice U64) (h : w.val.length ≤ W) :
    ∃ used output back,
      DecimalNormalizeExtract.payload.integer_words w = .ok used ∧ MutPrefixRun w used output back ∧
      output.val.length ≤ w.val.length ∧ NonzeroEnd output.val ∧
      wordsValue output.val = wordsValue w.val := by
  obtain ⟨used, run, hused⟩ := trim w h
  obtain ⟨output, back, hout⟩ := mutPrefix w used hused.1
  refine ⟨used, output, back, run, hout, hout.length.trans_le hused.1, ?_, ?_⟩
  · unfold NonzeroEnd
    rw [hout.val]
    exact hused.2.2
  · rw [hout.val, hused.value]

structure OuterContractsFor (W : Nat) : Prop where
  tz : TrailingZerosContract
  convert : U32ToI128Contract
  separate : SeparateDivContractFor W
  inPlace : InPlaceDivContractFor W
  trim : TrimContractFor W

abbrev OuterContracts := OuterContractsFor 4

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem coefficient_copy
    (words : Slice U64) (short : words.val.length ≤ 4) :
    ∃ (pre : Slice U64) (back : Slice U64 → Array U64 4#usize),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) (Array.repeat 4#usize 0#u64)
        { «end» := Slice.len words } = .ok (pre, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU64 pre words = .ok words ∧
      (back words).val = words.val ++ List.replicate (4 - words.val.length) 0#u64 := by
  let a := Array.repeat 4#usize 0#u64
  let sl := a.to_slice
  have h : (Slice.len words).val ≤ sl.length := by
    change words.length ≤ sl.length
    simpa [sl, a, Slice.length, Array.val_to_slice, Array.repeat_val] using short
  obtain ⟨⟨sub, back⟩, indexed, _, sub_len, remap⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨Slice.len words⟩ sl h)
  have copyLength : sub.length = words.length := sub_len
  obtain ⟨out, copyRun, out_eq⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 sub words copyLength)
  subst out
  have idx : (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U64)).index_mut
      sl { «end» := Slice.len words } = ok (sub, back) := indexed
  refine ⟨sub, fun v => a.from_slice (back v), ?_, copyRun, ?_⟩
  · change core.array.Array.index_mut _ a _ = _
    unfold core.array.Array.index_mut
    change Std.bind _ _ = _
    change (do
      let (s, b) ← (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U64)).index_mut
        sl { «end» := Slice.len words }
      pure (s, fun v => a.from_slice (b v))) = _
    rw [idx, Std.bind_tc_ok]
    rfl
  · change (a.from_slice (back words)).val = _
    have content := remap words
    rw [show sl.val = a.val from Array.val_to_slice _, show a.val = List.replicate 4 0#u64 from
      Array.repeat_val _ _] at content
    have length : (back words).val.length = (4#usize).val := by rw [content, List.length_setSlice!]; rfl
    rw [Array.from_slice_val _ _ length, content, List.setSlice!]
    simp only [Nat.sub_zero, Nat.zero_add, List.take_zero, List.nil_append, List.length_replicate, min_eq_left short,
      List.take_length, List.drop_replicate]

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem coefficient_copy_value (w : Slice U64) (short : w.val.length ≤ 4) :
    ∃ (pre : Slice U64) (back : Slice U64 → feelite_decnum.Uint256),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) (Array.repeat 4#usize 0#u64)
        { «end» := Slice.len w } = .ok (pre, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU64 pre w = .ok w ∧
      coefficientValue (back w) = wordsValue w.val := by
  obtain ⟨pre, back, index, copy, val⟩ := coefficient_copy w short
  refine ⟨pre, back, index, copy, ?_⟩
  rw [coefficient_words, val, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]

#print axioms trim_written_prefix
#print axioms trim_full
end Feelite.DecimalNormalization
