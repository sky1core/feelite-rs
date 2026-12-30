import DivisionEntry
import DecimalPowerTable
import ScalarRewrites

namespace Feelite.DivisionQuantumScalarWidth

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open feelite_decnum feelite_decnum.fixed_exact.normalized

private theorem wordBounds (x : U64) :
    bitWidth x.val ≤ 64 ∧ x.val < 2 ^ bitWidth x.val := by
  unfold bitWidth
  by_cases zero : x.val = 0
  · simp [zero]
  · rw [ite_eq_right zero]
    have limit : x.val < 2 ^ 64 := x.hBounds
    exact ⟨by have := (Nat.log2_lt zero).mpr limit; omega,
      (Nat.log2_lt zero).mp (Nat.lt_succ_self _)⟩

private theorem topBounds (words : List U64) (j : Nat) (hj : j < words.length)
    (nonzero : words[j].val ≠ 0) :
    2 ^ (64 * j) ≤ wordsValue (words.take (j + 1)) ∧
      wordsValue (words.take (j + 1)) < 2 ^ (64 * j + bitWidth words[j].val) := by
  have pre := wordsValue_lt (words.take j)
  rw [List.length_take, Nat.min_eq_left hj.le] at pre
  have w := wordBounds words[j]
  rw [List.take_succ_eq_append_getElem hj, words_append, List.length_take, Nat.min_eq_left hj.le,
    words_cons, words_nil, Nat.mul_zero, Nat.add_zero]
  have powEq : radix ^ j = 2 ^ (64 * j) := by rw [pow_mul]; rfl
  rw [← powEq, pow_add, ← powEq]
  have lo := Nat.mul_le_mul_left (radix ^ j) (Nat.one_le_iff_ne_zero.mpr nonzero)
  have hi := Nat.mul_le_mul_left (radix ^ j) (Nat.succ_le_of_lt w.2)
  rw [Nat.mul_one] at lo
  rw [Nat.mul_succ] at hi
  omega

private theorem widthArith (j : U32) (word : U64) (hj : j.val ≤ 3) :
    ∃ result, (do
      let offset ← j * 64#u32
      let extended ← offset + 64#u32
      extended - core.num.U64.leading_zeros word) = .ok result ∧
      result.val = 64 * j.val + bitWidth word.val := by
  obtain ⟨offset, mulRun, mulVal⟩ := checked
    (U32.mul_spec (x := j) (y := 64#u32) (by scalar_tac))
  obtain ⟨extended, addRun, addVal⟩ := checked
    (U32.add_spec (x := offset) (y := 64#u32) (by scalar_tac))
  obtain ⟨w, wRun, wVal⟩ := checked (ScalarRewrites.bits_sub_leading_zeros word)
  change offset.val = j.val * 64 at mulVal
  change extended.val = offset.val + 64 at addVal
  have zeros : (core.num.U64.leading_zeros word).val ≤ 64 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros word.bv)).toNat ≤ 64
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    split <;> omega
  obtain ⟨result, subRun, subVal, _⟩ := checked
    (U32.sub_spec (x := extended) (y := core.num.U64.leading_zeros word) (by omega))
  refine ⟨result, ?_, ?_⟩
  · simp only [Std.bind_tc_eq, mulRun, addRun, subRun, Std.bind_ok]
  · change w.val = bitWidth word.val at wVal
    have smallSub := checked (U32.sub_spec (x := core.num.U64.BITS)
      (y := core.num.U64.leading_zeros word) zeros)
    obtain ⟨w', run', eq', _⟩ := smallSub
    have raw : w.val = 64 - (core.num.U64.leading_zeros word).val := by
      have equal : w' = w := Result.ok_injective (run'.symm.trans wRun)
      exact equal ▸ eq'
    omega

theorem operand_width (c : Contracts) (d : DivisionSpec.FixedExactDecimal) (nonzero : exactValue d ≠ 0) :
    ∃ x bits, operand d = .ok x ∧ x.exponent = d.exponent ∧ x.negative = d.negative ∧
      x.bit_len = .ok bits ∧ 0 < x.coefficient.val.length ∧ x.coefficient.val.length ≤ 4 ∧
      wordsValue x.coefficient.val = coefficientValue d.coefficient ∧
      2 ^ (64 * (x.coefficient.val.length - 1)) ≤ coefficientValue d.coefficient ∧
      coefficientValue d.coefficient < 2 ^ bits.val ∧ bits.val ≤ 256 := by
  obtain ⟨x, run, exponent, sign, used, trim, data⟩ := operand_correct c d
  have value : wordsValue x.coefficient.val = coefficientValue d.coefficient := by
    rw [data, trim.value, coefficient_words]
  have len : x.coefficient.val.length = used := by
    rw [data, List.length_take, Nat.min_eq_left trim.1]
  have lenBound : used ≤ 4 := trim.1.trans d.coefficient.property.le
  have positive : 0 < x.coefficient.val.length := by
    by_contra! empty
    have contents : x.coefficient.val = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero empty)
    apply nonzero
    apply (exactValue_zero_iff d).2
    rw [← value, contents, words_nil]
  let j := x.coefficient.val.length - 1
  have jBound : j < x.coefficient.val.length := by omega
  let word := x.coefficient.val[j]
  have top : word.val ≠ 0 := by
    have last : x.coefficient.val.getLast? = some word := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem jBound]
    rw [data] at last
    exact trim.2.2 _ last
  obtain ⟨lower, upper⟩ := topBounds x.coefficient.val j jBound top
  have full : x.coefficient.val.take (j + 1) = x.coefficient.val := by
    apply List.take_of_length_le
    omega
  rw [full, value] at lower upper
  let size := Slice.len x.coefficient
  have sizeVal : size.val = x.coefficient.val.length := Slice.len_val _
  obtain ⟨last, lastRun, lastVal, _⟩ := checked
    (Usize.sub_spec (x := size) (y := 1#usize) (by change 1 ≤ size.val; omega))
  have lastEq : last.val = j := lastVal
  let idx := UScalar.cast .U32 last
  have idxVal : idx.val = j := by
    change (UScalar.cast .U32 last).val = j
    rw [UScalar.cast_val_eq, lastEq]
    exact Nat.mod_eq_of_lt (by change j < 4294967296; omega)
  obtain ⟨usedWord, read, wordVal⟩ := checked
    (Slice.index_usize_spec x.coefficient last (by
      change last.val < x.coefficient.val.length
      omega))
  have wordEq : usedWord = word := by
    simpa [word, lastEq] using wordVal
  subst usedWord
  obtain ⟨bits, bitsRun, bitsVal⟩ := widthArith idx word (by omega)
  refine ⟨x, bits, run, exponent, sign, ?_, positive, by omega, value, lower, ?_, ?_⟩
  · simp only [ExactDecimalRef.bit_len, ← show size = Slice.len x.coefficient from rfl,
      lastRun, Std.bind_ok, Std.lift, read]
    simpa only [Std.bind_tc_eq, Std.bind_ok, idx, word, lastEq] using bitsRun
  · simpa only [bitsVal, idxVal] using upper
  · rw [bitsVal, idxVal]
    have bound := (wordBounds word).1
    omega

private theorem powersBridge : decimal_limb.POWERS10 = LimbDigitsCall.decimal_limb.POWERS10 := by
  unfold decimal_limb.POWERS10 LimbDigitsCall.decimal_limb.POWERS10
    decimal_limb.powers10 LimbDigitsCall.decimal_limb.powers10
    decimal_limb.powers10_loop0 LimbDigitsCall.decimal_limb.powers10_loop0
    decimal_limb.powers10_loop0.body LimbDigitsCall.decimal_limb.powers10_loop0.body
    decimal_limb.powers10_loop0_loop0 LimbDigitsCall.decimal_limb.powers10_loop0_loop0
    decimal_limb.powers10_loop0_loop0.body LimbDigitsCall.decimal_limb.powers10_loop0_loop0.body
  rfl

theorem powers10_correct :
    ∃ table : Array Uint256 78#usize, decimal_limb.POWERS10 = .ok table ∧
      ∀ i (bound : i < 78),
        wordsValue (table.val[i]'(by simpa [Array.length_eq] using bound)).val = 10 ^ i := by
  rw [powersBridge]
  exact Feelite.DecimalPowerTable.powers10_correct

private theorem lastPowerWord (index : Usize) (row : Uint256)
    (read : (do
      let table ← decimal_limb.POWERS10
      table.index_usize index) = .ok row)
    (positive : 0 < wordsValue row.val) :
    ∃ j, decimal_limb.power10_bits_loop0_loop0 index 3#usize = .ok j ∧
      ∃ h : j.val < row.val.length,
        row.val[j.val].val ≠ 0 ∧ wordsValue (row.val.take (j.val + 1)) = wordsValue row.val := by
  let inv (j : Usize) : Prop := j.val < row.val.length ∧
    wordsValue (row.val.take (j.val + 1)) = wordsValue row.val
  let post (j : Usize) : Prop := ∃ h : j.val < row.val.length,
    row.val[j.val].val ≠ 0 ∧ wordsValue (row.val.take (j.val + 1)) = wordsValue row.val
  have loopRun : decimal_limb.power10_bits_loop0_loop0 index 3#usize ⦃ post ⦄ := by
    unfold decimal_limb.power10_bits_loop0_loop0
    apply loop.spec_decr_nat (fun j : Usize => j.val) inv post
    · intro j step
      obtain ⟨bound, whole⟩ := step
      have prefixWords : wordsValue (row.val.take (j.val + 1)) =
          wordsValue (row.val.take j.val) + radix ^ j.val * row.val[j.val].val := by
        rw [List.take_succ_eq_append_getElem bound, words_append,
          List.length_take, Nat.min_eq_left bound.le, words_cons, words_nil, Nat.mul_zero, Nat.add_zero]
      obtain ⟨word, wordRun, wordValue⟩ := checked (Array.index_usize_spec row j bound)
      unfold decimal_limb.power10_bits_loop0_loop0.body
      rw [← Std.bind_assoc, show Std.bind decimal_limb.POWERS10
        (fun t => t.index_usize index) = .ok row from read, Std.bind_ok, wordRun, Std.bind_ok]
      by_cases zero : word = 0#u64
      · have wordZero : row.val[j.val].val = 0 := by rw [← wordValue, zero]; rfl
        have smaller : wordsValue (row.val.take j.val) = wordsValue row.val := by
          simpa only [wordZero, Nat.mul_zero, Nat.add_zero] using prefixWords.symm.trans whole
        have jPos : 0 < j.val := by
          by_contra! h
          rw [Nat.eq_zero_of_le_zero h, List.take_zero, words_nil] at smaller
          omega
        obtain ⟨prev, subRun, subVal, _⟩ := checked
          (Usize.sub_spec (x := j) (y := 1#usize) (by change 1 ≤ j.val; omega))
        change prev.val = j.val - 1 at subVal
        simp only [zero, ite_true, subRun, Std.bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rwa [show prev.val + 1 = j.val by omega]
      · rw [ite_eq_right zero, WP.spec_ok]
        exact ⟨bound, fun equal => zero (UScalar.eq_of_val_eq (wordValue ▸ equal)), whole⟩
    · exact ⟨by rw [row.property]; decide, by rw [List.take_of_length_le (by rw [row.property]; decide)]⟩
  exact checked loopRun

private theorem powerBitEntry (index : Usize) (bound : index.val < 78) :
    ∃ width, (do
      let wordIndex ← decimal_limb.power10_bits_loop0_loop0 index 3#usize
      let off ← lift (UScalar.cast .U32 wordIndex)
      let prefixBits ← 64#u32 * off
      let upperBits ← prefixBits + 64#u32
      let table ← decimal_limb.POWERS10
      let row ← table.index_usize index
      let word ← row.index_usize wordIndex
      upperBits - core.num.U64.leading_zeros word) = .ok width ∧
      10 ^ index.val < 2 ^ width.val ∧ width.val ≤ 256 := by
  obtain ⟨table, tableRun, tableValues⟩ := powers10_correct
  obtain ⟨row, rowRun, rowEq⟩ := checked (Array.index_usize_spec table index (by change index.val < table.val.length; rwa [table.property]))
  have power : wordsValue row.val = 10 ^ index.val := by
    rw [rowEq]
    exact tableValues _ bound
  have read : (do
      let powers ← decimal_limb.POWERS10
      powers.index_usize index) = .ok row := by
    simp only [tableRun, Std.bind_tc_eq, Std.bind_ok, rowRun]
  obtain ⟨j, jRun, jBound, nz, trimmed⟩ := lastPowerWord index row read (power ▸ Nat.pow_pos (by decide))
  let off := UScalar.cast .U32 j
  have jLe : j.val ≤ 3 := by rw [row.property] at jBound; change j.val < 4 at jBound; omega
  have offVal : off.val = j.val := by
    change (UScalar.cast .U32 j).val = j.val
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change j.val < 4294967296; omega)
  obtain ⟨word, wordRun, wordEq⟩ := checked (Array.index_usize_spec row j jBound)
  obtain ⟨width, widthRun, widthVal⟩ := widthArith off word (offVal.symm ▸ jLe)
  have operandOrder : (64#u32 * off : Result U32) = off * 64#u32 := by
    obtain ⟨x, xRun, xVal⟩ := checked (U32.mul_spec (x := 64#u32) (y := off) (by scalar_tac))
    obtain ⟨y, yRun, yVal⟩ := checked (U32.mul_spec (x := off) (y := 64#u32) (by scalar_tac))
    rw [xRun, yRun]
    exact congrArg Result.ok (UScalar.eq_of_val_eq (xVal.trans ((Nat.mul_comm ..).trans yVal.symm)))
  have bounds := (topBounds row.val j.val jBound nz).2
  refine ⟨width, ?_, ?_, ?_⟩
  · simp only [jRun, Std.bind_tc_eq, Std.bind_ok, Std.lift, ← show off = UScalar.cast .U32 j from rfl,
      operandOrder, tableRun, rowRun, wordRun]
    simpa only [Std.bind_tc_eq] using widthRun
  · rw [widthVal, offVal, wordEq]
    rwa [trimmed, power] at bounds
  · rw [widthVal, offVal]
    have wordWidth := (wordBounds word).1
    omega

theorem powerBitTable :
    ∃ table : Array U32 78#usize, decimal_limb.POWER10_BITS = .ok table ∧
      ∀ i (hi : i < 78),
        10 ^ i < 2 ^ (table.val[i]'(by rwa [table.property])).val ∧
        (table.val[i]'(by rwa [table.property])).val ≤ 256 := by
  let Table := Array U32 78#usize
  let post (out : Table) := ∀ i (hi : i < 78),
    10 ^ i < 2 ^ (out.val[i]'(by rwa [out.property])).val ∧
      (out.val[i]'(by rwa [out.property])).val ≤ 256
  let inv (state : Table × Usize) := state.2.val ≤ 78 ∧
    ∀ i (hi : i < 78), i < state.2.val →
      10 ^ i < 2 ^ (state.1.val[i]'(by rwa [state.1.property])).val ∧
        (state.1.val[i]'(by rwa [state.1.property])).val ≤ 256
  apply checked (P := post)
  unfold decimal_limb.POWER10_BITS decimal_limb.power10_bits decimal_limb.power10_bits_loop0
  apply loop.spec_decr_nat (fun state : Table × Usize => 78 - state.2.val) inv post
  · rintro ⟨out, index⟩ ⟨indexBound, known⟩
    dsimp only [Prod.fst, Prod.snd] at *
    simp only [decimal_limb.power10_bits_loop0.body, Std.lift, Std.bind_ok]
    have len : (Slice.len out.to_slice).val = 78 := by rw [Slice.len_val]; simp [Array.to_slice]
    by_cases go : index.val < 78
    · rw [ite_eq_left (show index < Slice.len out.to_slice by change index.val < (Slice.len out.to_slice).val; rwa [len])]
      obtain ⟨width, widthRun, lower, upper⟩ := powerBitEntry index go
      obtain ⟨out', updateRun, updateVal⟩ := checked
        (Array.update_spec out index width (by change index.val < out.val.length; rwa [out.property]))
      obtain ⟨index', incRun, incVal⟩ := checked
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      change index'.val = index.val + 1 at incVal
      let extractWidth : Result U32 := do
        let wordIndex ← decimal_limb.power10_bits_loop0_loop0 index 3#usize
        let off ← lift (UScalar.cast .U32 wordIndex)
        let prefixBits ← 64#u32 * off
        let upperBits ← prefixBits + 64#u32
        let table ← decimal_limb.POWERS10
        let row ← table.index_usize index
        let word ← row.index_usize wordIndex
        upperBits - core.num.U64.leading_zeros word
      have factored : Std.bind extractWidth (fun width => do
          let out' ← out.update index width
          let index' ← index + 1#usize
          ok (.cont (out', index') : ControlFlow (Table × Usize) Table)) ⦃
            cf => match cf with
            | .cont state => inv state ∧ 78 - state.2.val < 78 - index.val
            | .done out => post out ⦄ := by
        rw [show extractWidth = .ok width from widthRun, Std.bind_ok]
        simp only [updateRun, incRun, Std.bind_ok, WP.spec_ok]
        change (index'.val ≤ 78 ∧ ∀ i (hi : i < 78), i < index'.val →
          10 ^ i < 2 ^ (out'.val[i]'(by rwa [out'.property])).val ∧
            (out'.val[i]'(by rwa [out'.property])).val ≤ 256) ∧
              78 - index'.val < 78 - index.val
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi seen
        by_cases equal : i = index.val
        · subst i
          have read : out'.val[index.val]? = some width := by
            rw [updateVal, Array.set_val_eq]
            exact List.getElem?_set_self (by rwa [out.property])
          rw [List.getElem?_eq_getElem (by rwa [out'.property])] at read
          rw [Option.some.inj read]
          exact ⟨lower, upper⟩
        · have read : out'.val[i]? = out.val[i]? := by
            rw [updateVal, Array.set_val_eq, List.getElem?_set_ne (Ne.symm equal)]
          rw [List.getElem?_eq_getElem (by rwa [out'.property]),
            List.getElem?_eq_getElem (by rwa [out.property])] at read
          rw [Option.some.inj read]
          exact known i hi (by omega)
      simp only [extractWidth, Std.bind_assoc, Std.lift, Std.bind_ok] at factored ⊢
      apply WP.spec_mono factored
      intro result
      cases result <;> exact id
    · rw [ite_eq_right (show ¬ index < Slice.len out.to_slice by change ¬ index.val < (Slice.len out.to_slice).val; rwa [len]), WP.spec_ok]
      exact fun i hi => known i hi (by omega)
  · exact ⟨by decide, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem coefficient_u128_correct (low high : U64) :
    ∃ out, decimal_limb.coefficient_u128 low high = .ok out ∧
      out.val = low.val + radix * high.val := by
  let hi := core.convert.num.FromU128U64.from high
  let lo := core.convert.num.FromU128U64.from low
  obtain ⟨shifted, run, value, _⟩ := checked
    (U128.ShiftLeft_IScalar_spec hi 64#i32 (by decide) (by decide))
  have hv : hi.val = high.val := U64.cast_U128_val_eq high
  have lv : lo.val = low.val := U64.cast_U128_val_eq low
  have hbound : high.val < radix := U64.lt_succ_max high
  have lbound : low.val < radix := U64.lt_succ_max low
  change shifted.val = (hi.val <<< 64) % U128.size at value
  have fits : high.val <<< 64 < U128.size := by
    rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
    change high.val * 18446744073709551616 < 340282366920938463463374607431768211456
    change high.val < 18446744073709551616 at hbound
    omega
  rw [hv, Nat.mod_eq_of_lt fits] at value
  refine ⟨shifted ||| lo, ?_, ?_⟩
  · unfold decimal_limb.coefficient_u128
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (hi <<< 64#i32) _ = _
    rw [run, Std.bind_ok]
  · rw [UScalar.val_or, value, lv, ← Nat.shiftLeft_add_eq_or_of_lt lbound, Nat.shiftLeft_eq]
    change high.val * radix + low.val = low.val + radix * high.val
    ring

theorem read_uint256_correct (s : Slice U64) (bound : s.val.length ≤ 4) :
    ∃ words, payload.read_uint256 s = .ok words ∧ coefficientValue words = wordsValue s.val := by
  let zero := Array.repeat 4#usize 0#u64
  let src := zero.to_slice
  have len : (Slice.len s).val ≤ src.length := by
    change s.length ≤ src.length
    simpa [src, zero, Slice.length, Array.val_to_slice, Array.repeat_val] using bound
  obtain ⟨⟨pre, back⟩, run, _, preLen, backVal⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨Slice.len s⟩ src len)
  obtain ⟨copied, copy, same⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 pre s preLen)
  subst copied
  let words := zero.from_slice (back s)
  refine ⟨words, ?_, ?_⟩
  · have index : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨Slice.len s⟩ =
        .ok (pre, zero.from_slice ∘ back) := by
      unfold core.array.Array.index_mut
      change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
        ⟨Slice.len s⟩ src) _ = _
      rw [run, Std.bind_ok]
      rfl
    unfold payload.read_uint256
    change Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨Slice.len s⟩) _ = _
    rw [index, Std.bind_ok]
    change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64 pre s) _ = _
    rw [copy, Std.bind_ok]
    rfl
  · have content := backVal s
    rw [show src.val = zero.val from Array.val_to_slice _, Array.repeat_val] at content
    have full : (back s).val.length = (4#usize).val := by
      rw [content, List.length_setSlice!]
      rfl
    have shape : words.val = s.val ++ List.replicate (4 - s.val.length) 0#u64 := by
      rw [Array.from_slice_val _ _ full, content, List.setSlice!]
      simp only [Nat.sub_zero, Nat.zero_add, List.take_zero, List.nil_append, List.length_replicate,
        show (4#usize).val = 4 from rfl, Nat.min_eq_left bound, List.take_length, List.drop_replicate]
    rw [coefficient_words, shape, words_append]
    have zeros : wordsValue (List.replicate (4 - s.val.length) 0#u64) = 0 :=
      words_zero _ |>.mpr fun w mem => (List.eq_of_mem_replicate mem)
    rw [zeros, Nat.mul_zero, Nat.add_zero]

theorem read_u64_correct (s : Slice U64) (positive : 0 < s.val.length) (bound : s.val.length ≤ 1) :
    ∃ word, payload.read_u64 s = .ok word ∧ word.val = wordsValue s.val := by
  have length : s.val.length = 1 := by omega
  obtain ⟨word, shape⟩ := List.length_eq_one_iff.mp length
  refine ⟨word, ?_, by simp [shape]⟩
  simp only [payload.read_u64, Slice.index_usize, Slice.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]

theorem read_u128_correct (s : Slice U64) (positive : 0 < s.val.length) (bound : s.val.length ≤ 2) :
    ∃ word, payload.read_u128 s = .ok word ∧ word.val = wordsValue s.val := by
  by_cases lone : s.val.length = 1
  · obtain ⟨word, run, val⟩ := read_u64_correct s positive lone.le
    exact ⟨core.convert.num.FromU128U64.from word,
      by
        unfold payload.read_u128
        have lengthEq : Slice.len s = 1#usize := UScalar.eq_of_val_eq
          (show (Slice.len s).val = 1 from (Slice.len_val s).trans lone)
        rw [ite_eq_left lengthEq]
        unfold payload.read_u64 at run
        rw [run, Std.bind_ok],
      (U64.cast_U128_val_eq _).trans val⟩
  · obtain ⟨a, b, shape⟩ : ∃ a b, s.val = [a,b] := by
      have len : s.val.length = 2 := by omega
      cases h : s.val with
      | nil => simp [h] at len
      | cons a tail =>
        have tailLen : tail.length = 1 := by simp [h] at len; omega
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp tailLen
        exact ⟨a, b, rfl⟩
    obtain ⟨word, run, val⟩ := coefficient_u128_correct a b
    refine ⟨word, ?_, by simp [shape, val]⟩
    have hLen : Slice.len s ≠ 1#usize := fun same => lone ((Slice.len_val s).symm.trans
      (congrArg (fun n : Usize => n.val) same))
    simp only [payload.read_u128, hLen, ite_false, Slice.index_usize, Slice.getElem?_Usize_eq, shape,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, run]

theorem scaled_width (n : Nat) (bits : U32) (places : Usize)
    (width : n < 2 ^ bits.val) (bounded : bits.val ≤ 256) (index : places.val < 78) :
    ∃ out, decimal_limb.scaled_bit_bound bits places = .ok out ∧
      n * 10 ^ places.val < 2 ^ out.val := by
  unfold decimal_limb.scaled_bit_bound
  by_cases zero : places = 0#usize
  · subst places
    exact ⟨bits, rfl, by simpa using width⟩
  · rw [ite_eq_right zero]
    obtain ⟨table, tableRun, bounds⟩ := powerBitTable
    obtain ⟨extra, read, extraVal⟩ := checked (Array.index_usize_spec table places
      (by change places.val < table.val.length; rwa [table.property]))
    have ⟨fit, bitBound⟩ := bounds places.val index
    rw [← extraVal] at fit bitBound
    obtain ⟨out, totalRun, totalVal⟩ := checked
      (U32.add_spec (x := bits) (y := extra) (by scalar_tac))
    refine ⟨out, by simp only [tableRun, read, totalRun, Std.bind_ok], ?_⟩
    rw [totalVal, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le width fit.le (Nat.pow_pos (by decide))

def WidthAdmits (width : Width) (n d : Nat) (shift : Int) : Prop :=
  match width with
  | .Word => shift ≤ 77 ∧ n * 10 ^ shift.toNat < 2 ^ 64 ∧ d < 2 ^ 64
  | .DoubleWord => shift ≤ 77 ∧ n * 10 ^ shift.toNat < 2 ^ 128 ∧ d < 2 ^ 128
  | .EightWords => True

noncomputable def selectWidth (a b : ExactDecimalRef) (delta quantum : I128) : Result Width := do
  let shift ← delta - quantum
  let threshold ← I128.Insts.CoreConvertFromU64.from decimal_limb.MAX_POWER10_SHIFT
  if shift ≤ threshold then
    let aBits ← a.bit_len
    let places := IScalar.hcast .Usize (core.cmp.impls.OrdI128.max shift 0#i128)
    let scaled ← decimal_limb.scaled_bit_bound aBits places
    let bBits ← b.bit_len
    Width.for_bits (core.cmp.impls.OrdU32.max scaled bBits)
  else .ok .EightWords

theorem select_width (a b : ExactDecimalRef) (delta quantum : I128) (aBits bBits : U32)
    (aRun : a.bit_len = .ok aBits) (bRun : b.bit_len = .ok bBits)
    (aBound : wordsValue a.coefficient.val < 2 ^ aBits.val)
    (bBound : wordsValue b.coefficient.val < 2 ^ bBits.val) (size : aBits.val ≤ 256)
    (shiftRange : I128.min ≤ delta.val - quantum.val ∧ delta.val - quantum.val ≤ I128.max) :
    ∃ width, selectWidth a b delta quantum = .ok width ∧
      WidthAdmits width (wordsValue a.coefficient.val) (wordsValue b.coefficient.val)
        (delta.val - quantum.val) := by
  obtain ⟨shift, shiftRun, shiftVal⟩ := checked
    (I128.sub_spec (x := delta) (y := quantum) shiftRange.1 shiftRange.2)
  let threshold := UScalar.hcast .I128 decimal_limb.MAX_POWER10_SHIFT
  have thresholdVal : threshold.val = 77 := by
    unfold threshold decimal_limb.MAX_POWER10_SHIFT
    decide +kernel
  unfold selectWidth
  simp only [shiftRun, Std.bind_ok]
  simp only [I128.Insts.CoreConvertFromU64.from, Std.bind_ok,
    ← show threshold = UScalar.hcast .I128 decimal_limb.MAX_POWER10_SHIFT from rfl]
  by_cases active : shift ≤ threshold
  · rw [ite_eq_left active]
    have shiftLe : shift.val ≤ 77 := by
      change shift.val ≤ threshold.val at active
      rwa [thresholdVal] at active
    let positiveShift := core.cmp.impls.OrdI128.max shift 0#i128
    let places := IScalar.hcast .Usize positiveShift
    have positiveVal : positiveShift.val = max shift.val 0 :=
      core.cmp.impls.OrdI128.max_val _ _
    have placesVal : places.val = shift.val.toNat := by
      have out := (WP.spec_ok places).mp
        (IScalar.hcast_inBounds_spec .Usize positiveShift (by
          rw [positiveVal]
          have fits := (77#usize).hBounds
          change 77 < 2 ^ UScalarTy.Usize.numBits at fits
          rw [UScalar.max_def]

          omega))
      rw [positiveVal] at out
      omega
    obtain ⟨scaled, scaledRun, scaledBound⟩ := scaled_width (wordsValue a.coefficient.val) aBits places
      aBound size (by omega)
    simp only [aRun, ← show places = IScalar.hcast .Usize
      (core.cmp.impls.OrdI128.max shift 0#i128) from rfl, Std.bind_ok, scaledRun, bRun]
    let bound := core.cmp.impls.OrdU32.max scaled bBits
    have boundVal : bound.val = max scaled.val bBits.val := core.cmp.impls.OrdU32.max_val _ _
    have admits (w : Nat) (fits : bound.val ≤ w) :
        wordsValue a.coefficient.val * 10 ^ (delta.val - quantum.val).toNat < 2 ^ w ∧
        wordsValue b.coefficient.val < 2 ^ w := by
      rw [boundVal] at fits
      rw [placesVal, shiftVal] at scaledBound
      exact ⟨scaledBound.trans_le (Nat.pow_le_pow_right (by decide)
        ((le_max_left _ _).trans fits)), bBound.trans_le (Nat.pow_le_pow_right (by decide)
          ((le_max_right _ _).trans fits))⟩
    have low : (0#u32 : U32) ≤ bound := by change 0 ≤ bound.val; omega
    by_cases word : bound ≤ 64#u32
    · refine ⟨.Word, ?_, ⟨shiftVal ▸ shiftLe, admits 64 word⟩⟩
      simp only [Width.for_bits, low, word, ite_true, bound]
    · have wordLow : (65#u32 : U32) ≤ bound := by
        change ¬ bound.val ≤ 64 at word
        change 65 ≤ bound.val
        omega
      by_cases double : bound ≤ 128#u32
      · refine ⟨.DoubleWord, ?_, ⟨shiftVal ▸ shiftLe, admits 128 double⟩⟩
        simp only [Width.for_bits, low, word, wordLow, double, ite_true, ite_false, bound]
      · refine ⟨.EightWords, ?_, trivial⟩
        simp only [Width.for_bits, low, word, wordLow, double, ite_true, ite_false, bound]
  · rw [ite_eq_right active]
    exact ⟨.EightWords, rfl, trivial⟩

theorem words_length_le {words : List U64} {width : Nat}
    (lower : 2 ^ (64 * (words.length - 1)) ≤ wordsValue words)
    (upper : wordsValue words < 2 ^ (64 * width)) :
    words.length ≤ width := by
  by_contra! large
  have loose : 64 * width ≤ 64 * (words.length - 1) := by omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide) loose).trans lower)) upper

end Feelite.DivisionQuantumScalarWidth
