import DecimalVariance
import RootCallers
import SignedSumAccumulatorProof
import DivisionExtractedWords.ActiveLimbMultiplyOuter

namespace Feelite.VarianceWords

open Aeneas Aeneas.Std Result
open DivisionCorePremises (radix wordsValue)
open SignedSumAccumulatorSpec (Normal signed)
open SumDecimalAlignmentSpec (Clean Words)
open DivisionProof (checked)
open feelite_decnum
open wide.mean.limb_workspace (SignedWords)
open RootCall.feelite_decnum.wide.mean.limb_workspace
open private used_correct last_nonzero_iff from SumDecimalAlignmentInto
open private alignment from DecimalVariance

def Written (call : Result (Usize × Words)) (width n : ℕ) : Prop :=
  ∃ u out, call = .ok (u, out) ∧ out.val.length = width ∧ Clean out.val u.val n

def Combine (f : Words → Words → radix_carry.LimbOp → Words → Result (Usize × Words)) : Prop :=
  ∀ (a b : Words) (sub : Bool) (dest : Words),
    b.val.length ≤ a.val.length → (sub → wordsValue b.val ≤ wordsValue a.val) →
    a.val.length + (if sub then 0 else 1) ≤ dest.val.length →
    Written (f a b (radix_carry.LimbOp.ofSub sub) dest) dest.val.length
      (if sub then wordsValue a.val - wordsValue b.val else wordsValue a.val + wordsValue b.val)

theorem clean_empty (xs : List U64) : Clean xs 0 0 := by
  simp [Clean, DivisionProof.words_nil]

theorem clean_trimmed {xs : List U64} {u : ℕ} (clean : DivisionProof.Trimmed xs u) :
    Clean xs u (wordsValue xs) := by
  refine ⟨clean.1, clean.value, ?_, clean.2.2⟩
  constructor
  · intro h
    rw [← clean.value, h, List.take_zero, DivisionProof.words_nil]
  · intro h
    by_contra nz
    have pos : xs.take u ≠ [] := by
      intro nil
      have len' := List.length_take_of_le clean.1
      rw [nil, List.length_nil] at len'
      exact nz len'.symm
    have le := (last_nonzero_iff _ pos).mp clean.2.2
    rw [clean.value, h] at le
    exact (Nat.pow_pos (by decide : 0 < radix)).not_ge le

theorem size {xs : List U64} {u n k : ℕ} (clean : Clean xs u n) (fits : n < radix ^ k) :
    u ≤ k := by
  by_contra! h
  have len := List.length_take_of_le clean.1
  have ne : xs.take u ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at len
    omega
  have top := (last_nonzero_iff _ ne).mp clean.2.2.2
  rw [len, clean.2.1] at top
  exact fits.not_ge ((Nat.pow_le_pow_right (by decide : 0 < radix) (by omega : k ≤ u - 1)).trans top)

theorem readPrefix (xs : Words) (u : Usize) (hu : u.val ≤ xs.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
      xs { «end» := u } = .ok s ∧ s.val = xs.val.take u.val := by
  obtain ⟨s, call, eq, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ xs hu)
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
  exact ⟨s, call, by simpa only [List.slice_zero_j] using eq⟩

theorem multiply (arithmetic : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (a b dest : Words) (room : a.val.length + b.val.length ≤ dest.val.length) :
    Written (multiply_into a b dest) dest.val.length (wordsValue a.val * wordsValue b.val) := by
  have empty (xs : Words) : core.slice.Slice.is_empty xs = .ok (decide (xs.val.length = 0)) := rfl
  unfold multiply_into
  by_cases ha : a.val.length = 0
  · simp only [empty, ha, decide_true, Std.bind_ok, ite_true]
    rw [List.length_eq_zero_iff.mp ha, DivisionProof.words_nil, zero_mul]
    exact ⟨_, _, rfl, rfl, clean_empty _⟩
  by_cases hb : b.val.length = 0
  · simp only [empty, ha, hb, decide_false, decide_true, Std.bind_ok, Bool.false_eq_true,
      ite_false, ite_true]
    rw [List.length_eq_zero_iff.mp hb, DivisionProof.words_nil, mul_zero]
    exact ⟨_, _, rfl, rfl, clean_empty _⟩
  obtain ⟨width, hadd, hwidth⟩ := checked
    (Usize.add_spec (x := a.len) (y := b.len) (by simpa only [Slice.len_val] using room.trans dest.property))
  have hw : width.val = a.val.length + b.val.length := hwidth
  have cap : width.val ≤ dest.val.length := hw ▸ room
  obtain ⟨⟨init, back⟩, index, _, hlen, hback⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨width⟩ dest cap)
  obtain ⟨zeros, fill, zlen, zval⟩ := checked
    (core.slice.Slice.fill.spec core.clone.CloneU64 init 0#u64 ((WP.spec_ok _).2 rfl))
  have zsize : zeros.val.length = width.val := zlen.trans hlen
  obtain ⟨r, mul, rlen, value⟩ := mulActiveExact mac b a zeros (by omega) (by
    intro w hw'
    rw [zval, List.mem_replicate] at hw'
    rw [hw'.2]
    rfl)
  have len : r.val.length = width.val := rlen.trans zsize
  have val : wordsValue r.val = wordsValue a.val * wordsValue b.val := by
    rw [Nat.mul_comm]; exact value
  obtain ⟨u, trim, clean⟩ := used_correct (alignment arithmetic) r
  have restored : (back r).val = r.val ++ dest.val.drop width.val := by
    rw [hback, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
      Nat.min_eq_left (len.trans_le cap), List.take_length, len]
  have result : Clean (back r).val u.val (wordsValue a.val * wordsValue b.val) := by
    rw [restored, ← val]
    have heq : (r.val ++ dest.val.drop width.val).take u.val = r.val.take u.val :=
      List.take_append_of_le_length clean.1
    have taken := clean_trimmed clean
    unfold Clean
    rw [heq]
    exact ⟨le_trans clean.1 (by simp), taken.2⟩
  simp only [empty, ha, hb, decide_false, Std.bind_ok, Bool.false_eq_true, ite_false, hadd,
    Slice.index_mut_SliceIndexRangeToUsizeSliceInst, index, Std.uncurry_apply_pair, fill, mul, trim]
  exact ⟨u, back r, rfl, by rw [restored, List.length_append, List.length_drop, len]; omega, result⟩

theorem add_magnitude (combine : Combine combine_ordered) (a b out : Words)
    (left : a.val.length < out.val.length) (right : b.val.length < out.val.length) :
    Written (add_magnitudes a b out) out.val.length (wordsValue a.val + wordsValue b.val) := by
  simp only [add_magnitudes]
  by_cases lt : a.len < b.len
  · have h : a.val.length < b.val.length := lt
    rw [ite_eq_left lt, Std.bind_ok, Nat.add_comm]
    exact combine b a false out h.le (by simp) right
  · have h : b.val.length ≤ a.val.length := Nat.le_of_not_lt lt
    rw [ite_eq_right lt, Std.bind_ok]
    exact combine a b false out h (by simp) left

theorem subtract (combine : Combine combine_ordered) (a b out : Words)
    (hb : Normal b.val) (le : wordsValue b.val ≤ wordsValue a.val)
    (room : a.val.length ≤ out.val.length) :
    Written (subtract_ordered_magnitudes a b out) out.val.length
      (wordsValue a.val - wordsValue b.val) :=
  combine a b true out (Nat.le_of_not_lt fun short => le.not_gt (SignedSumAccumulator.shorter hb short))
    (fun _ => le) room

def SignedResult (call : Result ((Usize × Bool) × Words)) (width : ℕ) (z : ℤ) : Prop :=
  ∃ u neg out, call = .ok ((u, neg), out) ∧ out.val.length = width ∧
    Clean out.val u.val z.natAbs ∧ signed (out.val.take u.val) neg = z

private theorem ordered (combine : Combine combine_ordered) (a b : SignedWords) (out : Words)
    (enough : a.words.val.length < out.val.length)
    (width : b.words.val.length ≤ a.words.val.length)
    (le : (a.negative != b.negative) → wordsValue b.words.val ≤ wordsValue a.words.val) :
    SignedResult (do
      let (used, v) ← combine_ordered a.words b.words (radix_carry.LimbOp.ofSub (a.negative != b.negative)) out
      if used != 0#usize then ok ((used, a.negative), v) else ok ((used, false), v))
      out.val.length (signed a.words.val a.negative + signed b.words.val b.negative) := by
  obtain ⟨u, v, h, len, clean⟩ := combine a.words b.words (a.negative != b.negative) out width le
    (by split <;> omega)
  have magnitude :
      (signed a.words.val a.negative + signed b.words.val b.negative).natAbs =
        if a.negative != b.negative then wordsValue a.words.val - wordsValue b.words.val
        else wordsValue a.words.val + wordsValue b.words.val := by
    cases ha : a.negative <;> cases hb : b.negative <;>
      simp [ha, hb, signed] at le ⊢ <;> omega
  rw [h, Std.bind_ok, Std.uncurry_apply_pair]
  have value : signed (v.val.take u.val) a.negative =
      signed a.words.val a.negative + signed b.words.val b.negative := by
    unfold signed
    rw [clean.2.1]
    cases ha : a.negative <;> cases hb : b.negative <;>
      simp [ha, hb] at le ⊢ <;> omega
  rw [← magnitude] at clean
  by_cases zero : u = 0#usize
  · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine ⟨_, _, _, rfl, len, zero ▸ clean, ?_⟩
    rw [zero] at value
    simpa [signed, DivisionProof.words_nil, show (0#usize).val = 0 from rfl] using value
  · rw [ite_eq_left (bne_iff_ne.mpr zero)]
    exact ⟨_, _, _, rfl, len, clean, value⟩

theorem add (combine : Combine combine_ordered) (compareWords : SignedSumAccumulatorSpec.Comparison)
    (a b : SignedWords) (out : Words) (ha : Normal a.words.val) (hb : Normal b.words.val)
    (left : a.words.val.length < out.val.length) (right : b.words.val.length < out.val.length) :
    SignedResult (add_into a b out) out.val.length
      (signed a.words.val a.negative + signed b.words.val b.negative) := by
  let lt := if a.negative != b.negative then wordsValue a.words.val < wordsValue b.words.val
    else a.words.val.length < b.words.val.length
  let cmp := if a.negative != b.negative then compare (wordsValue a.words.val) (wordsValue b.words.val)
    else compare a.words.val.length b.words.val.length
  have lt_iff : cmp = .lt ↔ lt := by unfold cmp lt; split <;> exact Nat.compare_eq_lt
  have chosen := SignedSumAccumulator.order_by_op SignedSumAccumulator.lexical SignedSumAccumulator.shorter compareWords a b ha hb
  change wide.mean.limb_workspace.signed_order.byOp a b =
    .ok (cmp, radix_carry.LimbOp.ofSub (a.negative != b.negative)) at chosen
  simp only [add_into, chosen, Std.bind_ok, Std.uncurry_apply_pair]
  by_cases h : cmp = .lt
  · have bigger := lt_iff.mp h
    have width : a.words.val.length ≤ b.words.val.length := by
      unfold lt at bigger
      split at bigger
      · exact Nat.le_of_not_lt fun short => bigger.not_ge (SignedSumAccumulator.shorter ha short).le
      · exact bigger.le
    have enough : (b.negative != a.negative) → wordsValue a.words.val ≤ wordsValue b.words.val := by
      intro sub
      rw [bne_comm] at sub
      unfold lt at bigger
      rw [ite_eq_left sub] at bigger
      exact bigger.le
    simp only [h, Std.bind_ok, Std.uncurry_apply_pair, ite_true]
    rw [add_comm, bne_comm]
    exact ordered combine b a out right width enough
  · have small := mt lt_iff.mpr h
    have width : b.words.val.length ≤ a.words.val.length := by
      unfold lt at small
      split at small
      · exact Nat.le_of_not_lt fun short => small (SignedSumAccumulator.shorter hb short)
      · exact Nat.le_of_not_lt small
    have enough : (a.negative != b.negative) → wordsValue b.words.val ≤ wordsValue a.words.val := by
      intro sub
      unfold lt at small
      rw [ite_eq_left sub] at small
      exact Nat.le_of_not_lt small
    cases eq : cmp with
    | lt => exact (h eq).elim
    | eq | gt =>
      simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]
      exact ordered combine a b out left width enough

end Feelite.VarianceWords
