import PowerStageProbe
import DivisionProof
import MutableSliceZip
import RoundedPowerFromWordsProof
import RoundedPowerStageBoundArithmetic

namespace Feelite.PowerDigitWrite

open Aeneas Aeneas.Std Result
open PowerStage.feelite_decnum
open PowerDigitZip (Pair)
open DivisionProof (checked)

noncomputable section

private def left : core.iter.traits.iterator.Iterator PowerDigitZip.Left U8 where
  next := MutableSliceZip.forwardNext

private abbrev right : core.iter.traits.iterator.Iterator PowerDigitZip.Right U8 :=
  core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8)

theorem init (a : PowerDigitZip.Left) (b : PowerDigitZip.Right) :
    (do
      let (z, _) ← PowerDigitZip.init a b
      ok z) = core.iter.traits.iterator.Iterator.zip.trait_default left
        (core.iter.traits.collect.IntoIterator.Blanket right) a b := by
  simp only [PowerDigitZip.init, Std.bind_ok, Std.uncurry_apply_pair,
    core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]

theorem forward (z : Pair) :
    (do
      let (item, z', _) ← PowerDigitZip.next z
      ok (item, z')) =
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next left right z := by
  unfold PowerDigitZip.next core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  simp only [left, MutableSliceZip.forwardNext, Std.bind_assoc]
  congr 1
  funext ⟨oa, a, update⟩
  cases oa with
  | none => simp only [Std.uncurry_apply_pair, Std.bind_ok]
  | some x =>
    simp only [Std.uncurry_apply_pair, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨ob, b⟩
    cases ob <;> simp only [Std.uncurry_apply_pair, Std.bind_ok]

private theorem step (a s t : Slice U8) (i : ℕ) (x : U8)
    (hi : i < a.val.length)
    (back : core.slice.iter.IteratorSliceIter.next_back
        (⟨s, 0⟩ : core.slice.iter.Iter U8) = .ok (some x, ⟨t, 0⟩)) :
    PowerDigitZip.next ⟨⟨a,i⟩,⟨⟨s,0⟩⟩⟩ =
      .ok (some (a.val[i],x), ⟨⟨a,i+1⟩,⟨⟨t,0⟩⟩⟩,
        fun z opt => match opt with
          | none => z
          | some p => { z with fst := { z.fst with slice := z.fst.slice.setAtNat i p.1 } }) := by
  unfold PowerDigitZip.next core.slice.iter.IteratorIterMut.next
  have hv : i < (Slice.len a).val := hi
  rw [dite_eq_left hv]
  simp only [Std.bind_ok, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    back]
  simp
  exact ⟨rfl, rfl⟩

private theorem walk (a s : Slice U8) (i : ℕ) (back : Pair → Pair)
    (width : i + s.val.length = a.val.length)
    (small : ∀ v ∈ s.val.reverse, 48 ≤ v.val) :
    ∃ data z, s.val.reverse.mapM (m := Result) (fun byte => byte - 48#u8) = .ok data ∧
      rounded_power.write_bytes_loop ⟨⟨a,i⟩,⟨⟨s,0⟩⟩⟩ back = .ok (back z) ∧
      z.fst.slice.val = a.val.take i ++ data ∧ data.length = s.val.length := by
  generalize h : s.val.reverse = xs at small ⊢
  induction xs generalizing i s back with
  | nil =>
    have empty := List.reverse_eq_nil_iff.mp h
    rw [empty, List.length_nil, Nat.add_zero] at width
    have hi : ¬ i < (Slice.len a).val := Nat.not_lt.mpr width.ge
    refine ⟨[], ⟨⟨a,i⟩,⟨⟨s,0⟩⟩⟩, rfl, ?_, ?_⟩
    · rw [rounded_power.write_bytes_loop, loop.eq_1]
      simp only [rounded_power.write_bytes_loop.body, Std.uncurry_apply_pair,
        PowerDigitZip.next, core.slice.iter.IteratorIterMut.next, hi, ↓reduceDIte, Std.bind_ok]
    · simp [width, empty]
  | cons x xs ih =>
    have shape : s.val = xs.reverse ++ [x] := by
      simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse h
    have pos : 0 < s.val.length := by simp [shape]
    have hi : i < a.val.length := by omega
    obtain ⟨⟨o, ⟨t, j⟩⟩, rev, last, taken, idx⟩ := checked
      (core.slice.iter.IteratorSliceIter.next_back.spec (⟨s, 0⟩ : core.slice.iter.Iter U8) pos)
    change j = 0 at idx
    subst j
    have hx : o = some x := by simpa [shape] using last
    subst o
    have tail : t.val.reverse = xs := by
      have ht : t.val = xs.reverse := by simpa [shape] using taken
      rw [ht, List.reverse_reverse]
    have ht : i + 1 + t.val.length = a.val.length := by
      have e := congrArg List.length tail
      simp only [shape, List.length_append, List.length_reverse, List.length_singleton] at width e
      omega
    have hb := small x (by simp)
    obtain ⟨d, sub, _⟩ := checked (U8.sub_spec (x := x) (y := 48#u8) (by scalar_tac))
    let update : Pair → Pair := fun z => {z with fst := {z.fst with slice := z.fst.slice.setAtNat i d}}
    obtain ⟨data,z,decoded,run,written,size⟩ := ih t (i+1) (fun z => back (update z)) ht tail
      (fun v hv => small v (by simp [hv]))
    refine ⟨d :: data, update z, ?_, ?_, ?_⟩
    · rw [List.mapM_cons]
      change Std.bind (x - 48#u8) (fun d =>
        Std.bind (xs.mapM (m := Result) (fun byte => byte - 48#u8))
          (fun ds => .ok (d :: ds))) = .ok (d :: data)
      rw [sub, Std.bind_ok, decoded, Std.bind_ok]
    · rw [rounded_power.write_bytes_loop, loop.eq_1]
      simp only [rounded_power.write_bytes_loop.body, Std.uncurry_apply_pair, step a s t i x hi rev,
        sub, Std.bind_ok]
      exact run
    · refine ⟨?_, by simp only [List.length_cons]; omega⟩
      simp only [update, Slice.setAtNat, Slice.from_val]
      have len : (a.val.take i).length = i := by
        rw [List.length_take, Nat.min_eq_left hi.le]
      rw [written, List.take_succ_eq_append_getElem hi, List.append_assoc,
        List.set_append_right i d len.le, len, Nat.sub_self]
      rfl

theorem write (a s : Slice U8) (width : s.val.length = a.val.length)
    (small : ∀ v ∈ s.val.reverse, 48 ≤ v.val) :
    ∃ data out, s.val.reverse.mapM (m := Result) (fun byte => byte - 48#u8) = .ok data ∧
      rounded_power.write_bytes ⟨a,0⟩ s = .ok out ∧ out.slice.val = data ∧ data.length = a.val.length := by
  obtain ⟨data, z, decoded, run, written⟩ := walk a s 0 id (by omega) small
  refine ⟨data, z.fst, decoded, ?_, ?_⟩
  · unfold rounded_power.write_bytes
    simp only [core.slice.Slice.iter, Std.bind_ok,
      core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, PowerDigitZip.init, Std.uncurry_apply_pair]
    change Std.bind (rounded_power.write_bytes_loop ⟨⟨a,0⟩,⟨⟨s,0⟩⟩⟩ id)
      (fun r => .ok r.fst) = _
    rw [run, Std.bind_ok]
    rfl
  · simpa [width] using written

open RoundedPowerStageBoundProof (RangeLenFor extractedLen)
open RoundedPowerFromWords (fromWordsModel StdContracts)
open TrailingZeroDigits (trimZeros trimZeros_le)
open RoundedPowerDigitWriter (WriterResult)
open RoundedPowerExtracted (limbs)
open PowerStage.feelite_decnum.rounded_power (Bound)
open RoundedPowerFromWords (range_holds)

private theorem exponent (exp : I64) (trailing : Usize) (le : trailing.val ≤ 78) :
    ∃ total, (core.convert.num.FromI128I64.from exp +
      UScalar.hcast .I128 trailing : Result I128) = .ok total ∧
      total.val = exp.val + (trailing.val : ℤ) := by
  have hv : (UScalar.hcast IScalarTy.I128 trailing).val = trailing.val := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (trailing.val : ℤ) (2 ^ 128) = _
    apply Int.bmod_eq_of_le_mul_two <;> omega
  have he := exp.hBounds
  change -9223372036854775808 ≤ exp.val ∧ exp.val < 9223372036854775808 at he
  have lo : I128.min = -2 ^ 127 := by scalar_tac
  have hi : I128.max = 2 ^ 127 - 1 := by scalar_tac
  obtain ⟨total, run, val⟩ := checked
    (I128.add_spec (x := core.convert.num.FromI128I64.from exp)
      (y := UScalar.hcast .I128 trailing)
      (by rw [core.convert.num.FromI128I64.from_val_eq, hv, lo]; omega)
      (by rw [core.convert.num.FromI128I64.from_val_eq, hv, hi]; omega))
  exact ⟨total, run, by rwa [core.convert.num.FromI128I64.from_val_eq, hv] at val⟩

theorem construct (std : StdContracts) (length : RangeLenFor extractedLen)
    (writer : WriterResult PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal)
    (storage : Slice U8) (words : Array U64 4#usize) (exp : I64)
    (pos : 0 < limbs words.val) (cap : 78 ≤ storage.val.length) :
    Bound.from_nonzero_words storage words exp = fromWordsModel storage words exp := by
  obtain ⟨r, ascii, hr, start, vals, stop⟩ :=
    range_holds std writer words (Array.repeat 78#usize 0#u8) pos
  have z := trimZeros_le (ascii.val.drop r.start.val)
  have hs : r.start.val ≤ r.end.val := by omega
  have he : r.end.val ≤ 78 := by omega
  obtain ⟨n, hn, nv⟩ := length r hs
  have count : n.val ≤ storage.val.length := by omega
  have len : (Slice.len ascii.to_slice).val = 78 := by
    rw [Slice.len_val, Array.length_to_slice]
    rfl
  obtain ⟨trailing, htr, tv, _⟩ := checked
    (Usize.sub_spec (x := Slice.len ascii.to_slice) (y := r.end) (by omega))
  rw [len] at tv
  obtain ⟨total, add, et⟩ := exponent exp trailing (by omega)
  rw [tv] at et
  obtain ⟨⟨a, back⟩, index, _, size, written⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨n⟩ storage count)
  obtain ⟨s, get, sv, sl⟩ := checked
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec r ascii.to_slice
      ((UScalar.le_equiv _ _).mpr hs) (by rw [Array.length_to_slice]; exact he))
  have arr : ascii.to_slice.val = ascii.val := by simp [Array.to_slice]
  rw [arr, List.slice] at sv
  have width : s.val.length = a.val.length := by
    change s.length = a.length
    rw [sl, size, nv]
  have low : ∀ v ∈ s.val.reverse, 48 ≤ v.val := by
    intro v hv
    rw [sv] at hv
    have mem := List.mem_of_mem_take (List.mem_reverse.mp hv)
    have hm := List.mem_map_of_mem (f := fun b : U8 => b.val) mem
    rw [vals] at hm
    obtain ⟨d, _, hd⟩ := List.mem_map.mp hm
    omega
  obtain ⟨ds, out, decoded, run, digits, length⟩ := write a s width low
  change a.val.length = n.val at size
  rw [size, nv] at length
  rw [sv] at decoded
  have stored : (back out.slice).val = ds ++ storage.val.drop (r.end.val - r.start.val) := by
    have fits : ds.length ≤ storage.val.length := by omega
    rw [written, digits, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
      Nat.min_eq_left fits, List.take_of_length_le le_rfl, length]
  have fit : r.end.val - r.start.val ≤ storage.val.length ∧ r.end.val ≤ 78 := by omega
  unfold extractedLen at hn
  simp only [Bound.from_nonzero_words, fromWordsModel, hr, hn, Std.bind_ok, Std.uncurry_apply_pair,
    Std.lift, htr, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, index, core.slice.Slice.iter_mut,
    core.array.Array.index, core.ops.index.IndexSlice, Slice.index_SliceIndexRangeUsizeSliceInst,
    get, run, add, fit, and_self, ↓reduceDIte, decoded, length]
  congr 3
  · apply (Slice.eq_iff _ _).mpr
    rw [stored, Slice.from_val]
  · exact UScalar.eq_of_val_eq nv
  · apply IScalar.eq_of_val_eq
    simpa using et

theorem fromWords (std : StdContracts) (length : RangeLenFor extractedLen)
    (writer : WriterResult PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal)
    (storage : Slice U8) (words : Array U64 4#usize) (exp : I64)
    (pos : 0 < limbs words.val) (cap : 78 ≤ storage.val.length) :
    ∃ out back e, Bound.from_nonzero_words storage words exp = .ok (out, back) ∧
      RoundedPowerExtracted.Denotes out e ∧ out.digits.val.length = storage.val.length ∧
      out.len.val ≤ 78 ∧ e.value = RoundedPowerArithmetic.endpointValue (limbs words.val) exp.val ∧
      e.coefficient ≤ limbs words.val ∧ exp.val ≤ e.exponent ∧ e.exponent ≤ exp.val + 78 ∧
      ¬ 10 ∣ e.coefficient := by
  rw [construct std length writer storage words exp pos cap]
  exact RoundedPowerFromWords.from_words_model std writer storage words exp pos cap

end

end Feelite.PowerDigitWrite

#print axioms Feelite.PowerDigitWrite.init
#print axioms Feelite.PowerDigitWrite.forward
#print axioms Feelite.PowerDigitWrite.write
#print axioms Feelite.PowerDigitWrite.construct
#print axioms Feelite.PowerDigitWrite.fromWords
