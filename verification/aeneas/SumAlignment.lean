import AggregateCallDispatch
import IteratorItems
import IteratorOrder
import DivisionWordProofs

namespace Feelite.SumAlignment

open Aeneas Aeneas.Std
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open StackExtract.feelite_decnum.fixed_exact.sum (Alignment)
open DivisionProof (checked)
open IteratorOrder (words_snoc wordsValue wordsValue_lt radix)

def nonzero (refs : List ExactDecimalRef) : List ExactDecimalRef :=
  refs.filter fun x => !x.coefficient.val.isEmpty

def Valid (refs : List ExactDecimalRef) : Prop :=
  ∀ x ∈ refs, x.coefficient.val.length ≤ 4 ∧
    ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0

structure Bounds (refs : List ExactDecimalRef) (a : Alignment) : Prop where
  count : a.nonzero.val = (nonzero refs).length
  bits : a.bits.val ≤ 256
  terms : ∀ x ∈ nonzero refs,
    a.minimum.val ≤ x.exponent.val ∧ x.exponent.val ≤ a.maximum.val ∧
      wordsValue x.coefficient.val < 2 ^ a.bits.val

private theorem leading_zeros_value (w : U64) (pos : 0 < w.val) :
    (core.num.U64.leading_zeros w).val = 64 - w.val.log2 - 1 := by
  have hzero : w.bv ≠ 0 := fun h => Nat.ne_of_gt pos (BitVec.toNat_inj.mpr h)
  change (BitVec.ofNat 32 (BitVec.leadingZeros w.bv)).toNat = _
  rw [BitVec.toNat_ofNat]
  unfold BitVec.leadingZeros
  rw [ite_eq_right hzero]
  change (64 - Nat.log 2 w.val - 1) % 2 ^ 32 = _
  rw [← Nat.log2_eq_log_two, Nat.mod_eq_of_lt (by omega)]

private theorem words_last_bounds (xs : List U64) (last : U64)
    (endWord : xs.getLast? = some last) (positive : 0 < last.val) :
    2 ^ (64 * (xs.length - 1) + last.val.log2) ≤ wordsValue xs ∧
      wordsValue xs < 2 ^ (64 * (xs.length - 1) + last.val.log2 + 1) := by
  have shape := List.dropLast_append_getLast? (l := xs) last (by simp [endWord])
  have length : xs.dropLast.length = xs.length - 1 := List.length_dropLast
  have value : wordsValue xs = wordsValue xs.dropLast + radix ^ (xs.length - 1) * last.val := by
    conv_lhs => rw [← shape]
    simp only [words_snoc, length]
  have hprev := wordsValue_lt xs.dropLast
  rw [length, radix, ← pow_mul] at hprev
  have lower := Nat.log2_self_le (Nat.ne_of_gt positive)
  have upper := Nat.lt_log2_self (n := last.val)
  rw [value, radix, ← pow_mul]
  simp only [pow_add, pow_one, Nat.mul_assoc]
  exact ⟨(Nat.mul_le_mul_left _ lower).trans (Nat.le_add_left _ _), by
    generalize (2 : Nat) ^ (64 * (xs.length - 1)) = r at *
    calc
      _ < r * (last.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ r * (2 ^ last.val.log2 * 2) := Nat.mul_le_mul_left r (by
        rw [← pow_succ]
        exact upper)⟩

private theorem words_bit_len (d : ExactDecimalRef)
    (size : d.coefficient.val.length ≤ 4) (last : U64)
    (endWord : d.coefficient.val.getLast? = some last) (positive : 0 < last.val) :
    ∃ bits, ExactDecimalRef.bit_len d = .ok bits ∧ bits.val ≤ 256 ∧
      wordsValue d.coefficient.val < 2 ^ bits.val ∧
      2 ^ (64 * (d.coefficient.val.length - 1)) ≤ wordsValue d.coefficient.val := by
  let s := d.coefficient
  have nonempty : s.val ≠ [] := by intro h; change s.val.getLast? = _ at endWord; simp [h] at endWord
  have len : 0 < (Slice.len s).val := by
    change 0 < s.val.length
    exact List.length_pos_iff.mpr nonempty
  obtain ⟨i, subRun, iv, _⟩ := checked (Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by
    change 1 ≤ (Slice.len s).val
    omega))
  change i.val = s.val.length - 1 at iv
  have iBound : i.val < s.val.length := by change 0 < s.val.length at len; omega
  let j := UScalar.cast .U32 i
  have jValue : j.val = i.val := by
    rw [show j = UScalar.cast .U32 i from rfl, UScalar.cast_val_eq]
    change i.val % 2 ^ 32 = i.val
    exact Nat.mod_eq_of_lt (by change s.val.length ≤ 4 at size; omega)
  obtain ⟨w, read, wv⟩ := checked (Slice.index_usize_spec s i iBound)
  have same : w = last := by
    change s.val.getLast? = _ at endWord
    rw [List.getLast?_eq_getElem?, ← iv, List.getElem?_eq_getElem iBound, ← wv] at endWord
    exact Option.some.inj endWord
  subst w
  let zeros := core.num.U64.leading_zeros last
  have kz : zeros.val = 64 - last.val.log2 - 1 := leading_zeros_value last positive
  have lastUpper : last.val < 2 ^ 64 := U64.lt_succ_max last
  have logUpper := (Nat.log2_lt (Nat.ne_of_gt positive)).mpr lastUpper
  obtain ⟨base, mulRun, baseValue⟩ := checked (U32.mul_spec (x := j) (y := 64#u32) (by
    rw [U32.max, U32.numBits, UScalarTy.numBits]
    change j.val * 64 ≤ 4294967295
    change s.val.length ≤ 4 at size
    omega))
  change base.val = j.val * 64 at baseValue
  obtain ⟨top, addRun, topValue⟩ := checked (U32.add_spec (x := base) (y := 64#u32) (by
    rw [U32.max, U32.numBits, UScalarTy.numBits]
    change base.val + 64 ≤ 4294967295
    change s.val.length ≤ 4 at size
    omega))
  change top.val = base.val + 64 at topValue
  obtain ⟨out, outRun, outValue, _⟩ := checked (U32.sub_spec (x := top) (y := zeros) (by
    omega))
  change out.val = top.val - zeros.val at outValue
  have exactBits : out.val = 64 * (s.val.length - 1) + last.val.log2 + 1 := by omega
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · unfold ExactDecimalRef.bit_len
    simp only [Std.lift, Std.bind_ok, show d.coefficient = s from rfl, subRun,
      show UScalar.cast .U32 i = j from rfl, mulRun, addRun, read, same]
    exact outRun
  · change s.val.length ≤ 4 at size
    omega
  · rw [exactBits]
    exact (words_last_bounds _ _ endWord positive).2
  · exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans
      (words_last_bounds _ _ endWord positive).1


private theorem inspect_loop {I : Type} (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (it : I) (refs : List ExactDecimalRef) (lo hi : I64) (bits : U32) (count : Usize)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (valid : Valid refs) (width : bits.val ≤ 256) (capacity : count.val + refs.length ≤ 2 ^ 20) :
    ∃ a : Alignment,
      Alignment.inspect_loop reader it lo hi bits count = .ok (a.minimum, a.maximum, a.bits, a.nonzero) ∧
      a.nonzero.val = count.val + (nonzero refs).length ∧ a.bits.val ≤ 256 ∧
      a.minimum.val ≤ lo.val ∧ hi.val ≤ a.maximum.val ∧ bits.val ≤ a.bits.val ∧
      ∀ x ∈ nonzero refs, a.minimum.val ≤ x.exponent.val ∧ x.exponent.val ≤ a.maximum.val ∧
        wordsValue x.coefficient.val < 2 ^ a.bits.val := by
  induction refs generalizing it lo hi bits count with
  | nil =>
    obtain ⟨after, stop⟩ := items
    change reader.next it = .ok (none, after) at stop
    refine ⟨⟨lo, hi, bits, count⟩, ?_, by simp [nonzero], width, le_rfl, le_rfl, le_rfl, by simp [nonzero]⟩
    rw [Alignment.inspect_loop, loop.eq_1]
    simp only [Alignment.inspect_loop.body, stop, Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    obtain ⟨it', step, rest⟩ := items
    change reader.next it = .ok (some x, it') at step
    have tailValid : Valid xs := fun y hy => valid y (List.mem_cons_of_mem x hy)
    by_cases empty : x.coefficient.val = []
    · obtain ⟨a, call, n, b, low, high, grow, terms⟩ :=
        ih it' lo hi bits count rest tailValid width (by simp only [List.length_cons] at capacity; omega)
      refine ⟨a, ?_, by simpa [nonzero, empty] using n, b, low, high, grow,
        by simpa [nonzero, empty] using terms⟩
      have zero : ExactDecimalRef.is_zero x = .ok true := by
        simp [ExactDecimalRef.is_zero, core.slice.Slice.is_empty, empty]
      rw [Alignment.inspect_loop, loop.eq_1]
      simp only [Alignment.inspect_loop.body, step, zero, Std.bind_ok, Std.uncurry_apply_pair, ite_true]
      exact call
    · let last := x.coefficient.val.getLast empty
      have atLast : x.coefficient.val.getLast? = some last := List.getLast?_eq_some_getLast empty
      obtain ⟨n, bitRun, cap, termBound, _⟩ := words_bit_len x (valid x List.mem_cons_self).1
        last atLast (Nat.pos_of_ne_zero ((valid x List.mem_cons_self).2 last atLast))
      let low := core.cmp.impls.OrdI64.min lo x.exponent
      let high := core.cmp.impls.OrdI64.max hi x.exponent
      let bound := core.cmp.impls.OrdU32.max bits n
      let next := core.num.Usize.saturating_add count 1#usize
      have lowVal : low.val = min lo.val x.exponent.val := core.cmp.impls.OrdI64.min_val _ _
      have highVal : high.val = max hi.val x.exponent.val := core.cmp.impls.OrdI64.max_val _ _
      have boundVal : bound.val = max bits.val n.val := core.cmp.impls.OrdU32.max_val _ _
      have nextVal : next.val = count.val + 1 := by
        have space : count.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          simp only [List.length_cons] at capacity
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change min (UScalar.max .Usize) (count.val + (1#usize).val) % 2 ^ UScalarTy.Usize.numBits = _
        rw [show (1#usize).val = 1 from rfl, Nat.min_eq_right (by rw [UScalar.max_def]; omega),
          Nat.mod_eq_of_lt space]
      obtain ⟨a, call, countVal, cap', low', high', grow, terms⟩ :=
        ih it' low high bound next rest tailValid (by rw [boundVal]; exact max_le width cap)
          (by simp only [nextVal, List.length_cons] at *; omega)
      have zero : ExactDecimalRef.is_zero x = .ok false := by
        simp [ExactDecimalRef.is_zero, core.slice.Slice.is_empty, empty]
      have keeps : nonzero (x :: xs) = x :: nonzero xs := by
        simp [nonzero, List.isEmpty_eq_false_iff, empty]
      refine ⟨a, ?_, ?_, cap', ?_, ?_, ?_, ?_⟩
      · rw [Alignment.inspect_loop, loop.eq_1]
        simp only [Alignment.inspect_loop.body, step, zero, Std.bind_ok, Std.uncurry_apply_pair,
          ExactDecimalRef.parts, Bool.false_eq_true, ite_false, Std.lift, bitRun]
        simpa only [Alignment.inspect_loop, Alignment.inspect_loop.body, ExactDecimalRef.parts,
          Std.bind_ok, Std.uncurry_apply_pair, Std.lift] using call
      · rw [keeps, List.length_cons, countVal, nextVal]
        omega
      · exact low'.trans (lowVal ▸ min_le_left ..)
      · exact (highVal ▸ le_max_left ..).trans high'
      · exact (boundVal ▸ le_max_left ..).trans grow
      · intro y member
        rw [keeps, List.mem_cons] at member
        rcases member with rfl | member
        · refine ⟨low'.trans (lowVal ▸ min_le_right ..),
            (highVal ▸ le_max_right ..).trans high', termBound.trans_le ?_⟩
          exact Nat.pow_le_pow_right (by decide) ((boundVal ▸ le_max_right ..).trans grow)
        · exact terms y member

theorem inspect {I : Type} (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef)
    (it : I) (refs : List ExactDecimalRef)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (valid : Valid refs) (capacity : refs.length ≤ 2 ^ 20) :
    ∃ a, Alignment.inspect reader it = .ok a ∧ Bounds refs a := by
  obtain ⟨a, run, count, bits, _, _, _, terms⟩ := inspect_loop reader it refs core.num.I64.MAX
    core.num.I64.MIN 0#u32 0#usize items valid (by decide) (by simpa using capacity)
  exact ⟨a, by simp only [Alignment.inspect, run, Std.bind_ok, Std.uncurry_apply_pair],
    ⟨by simpa using count, bits, terms⟩⟩

end Feelite.SumAlignment
