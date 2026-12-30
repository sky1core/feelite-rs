import MedianSelection
import IntegerProjectionDecimalPowerTable
import DivisionQuantumScalarWidth
import Batteries.Tactic.OpenPrivate

namespace Feelite.MedianPair

open Aeneas Aeneas.Std Result
open RootCall.feelite_decnum.fixed_exact.sum
open Feelite.IteratorOrder (Exhausts wordsValue)
open _root_.feelite_decnum.fixed_exact.normalized

private def AlignmentBounds (refs : List ExactRef) (minimum maximum : I64)
    (bits : U32) (count : Usize) : Prop :=
  bits.val ≤ 256 ∧
    (0 < count.val ↔ ∃ x ∈ refs, x.coefficient.val ≠ []) ∧
    ∀ x ∈ refs, x.coefficient.val ≠ [] →
      0 < count.val ∧ minimum.val ≤ x.exponent.val ∧ x.exponent.val ≤ maximum.val ∧
      wordsValue x.coefficient.val < 2 ^ bits.val

private theorem inspect_loop {I : Type} (inst : core.iter.traits.iterator.Iterator I ExactRef)
    (it : I) (refs done : List ExactRef)
    (minimum maximum : I64) (bits : U32) (count : Usize)
    (current : AlignmentBounds done minimum maximum bits count)
    (next : Exhausts inst it refs)
    (width : ∀ x ∈ refs, x.coefficient.val ≠ [] →
      ∃ n, _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.bit_len x = .ok n ∧ n.val ≤ 256 ∧ wordsValue x.coefficient.val < 2 ^ n.val) :
    ∃ a b k c, Alignment.inspect_loop inst it minimum maximum bits count = .ok (a,b,k,c) ∧
      AlignmentBounds (refs ++ done) a b k c := by
  induction refs generalizing it done minimum maximum bits count with
  | nil =>
    obtain ⟨_, finished⟩ := next
    refine ⟨minimum, maximum, bits, count, ?_, current⟩
    rw [Alignment.inspect_loop, loop.eq_1]
    simp only [Alignment.inspect_loop.body, finished, Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    obtain ⟨tail, step, rest⟩ := next
    have tailWidth := fun y hy => width y (List.mem_cons_of_mem x hy)
    by_cases empty : x.coefficient.val = []
    · have zero : _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.is_zero x = .ok true := by
        simp [ExactDecimalRef.is_zero, core.slice.Slice.is_empty, empty]
      obtain ⟨a,b,k,c,run,h⟩ := ih tail done minimum maximum bits count current rest tailWidth
      refine ⟨a,b,k,c,?_,h.1,?_,?_⟩
      · rw [Alignment.inspect_loop, loop.eq_1]
        simp only [Alignment.inspect_loop.body, step, zero, Std.bind_ok, Std.uncurry_apply_pair, ite_true]
        exact run
      · rw [h.2.1]
        simp only [List.cons_append, List.mem_cons]
        constructor
        · rintro ⟨y, mem, nz⟩
          exact ⟨y, Or.inr mem, nz⟩
        · rintro ⟨y, rfl | mem, nz⟩
          · exact (nz empty).elim
          · exact ⟨y,mem,nz⟩
      · intro y mem nonempty
        rcases List.mem_cons.mp mem with rfl | mem
        · exact False.elim (nonempty empty)
        · exact h.2.2 y mem nonempty
    · obtain ⟨n, lenRun, limit, magnitude⟩ := width x List.mem_cons_self empty
      have zero : _root_.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.is_zero x = .ok false := by
        simp [ExactDecimalRef.is_zero, core.slice.Slice.is_empty, empty]
      let lo := core.cmp.impls.OrdI64.min minimum x.exponent
      let hi := core.cmp.impls.OrdI64.max maximum x.exponent
      let k := core.cmp.impls.OrdU32.max bits n
      let c := core.num.Usize.saturating_add count 1#usize
      have loVal : lo.val = min minimum.val x.exponent.val := core.cmp.impls.OrdI64.min_val _ _
      have hiVal : hi.val = max maximum.val x.exponent.val := core.cmp.impls.OrdI64.max_val _ _
      have kVal : k.val = max bits.val n.val := core.cmp.impls.OrdU32.max_val _ _
      have cPos : 0 < c.val := by
        change min (UScalar.max .Usize) (count.val + (1#usize).val) % 2 ^ UScalarTy.Usize.numBits > 0
        have below : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalar.max_def]
          exact Nat.sub_lt (by positivity) (by decide)
        rw [Nat.mod_eq_of_lt ((min_le_left ..).trans_lt below)]
        exact lt_min (by scalar_tac) (by scalar_tac)
      have changed : AlignmentBounds (x :: done) lo hi k c := by
        refine ⟨by rw [kVal]; exact max_le current.1 limit,
          ⟨fun _ => ⟨x, List.mem_cons_self, empty⟩, fun _ => cPos⟩, ?_⟩
        intro y mem nonempty
        rcases List.mem_cons.mp mem with rfl | mem
        · refine ⟨cPos, by rw [loVal]; exact min_le_right ..,
            by rw [hiVal]; exact le_max_right .., magnitude.trans_le ?_⟩
          rw [kVal]
          exact Nat.pow_le_pow_right (by decide) (le_max_right ..)
        · obtain ⟨_, low, high, fits⟩ := current.2.2 y mem nonempty
          refine ⟨cPos, by rw [loVal]; exact (min_le_left ..).trans low,
            by rw [hiVal]; exact high.trans (le_max_left ..), fits.trans_le ?_⟩
          rw [kVal]
          exact Nat.pow_le_pow_right (by decide) (le_max_left ..)
      obtain ⟨a,b,k',c',run,h⟩ := ih tail (x :: done) lo hi k c changed rest tailWidth
      refine ⟨a,b,k',c',?_,h.1,?_,?_⟩
      · rw [Alignment.inspect_loop, loop.eq_1]
        simp only [Alignment.inspect_loop.body, step, zero, Std.bind_ok, Std.uncurry_apply_pair,
          ExactDecimalRef.parts, Bool.false_eq_true, ite_false, Std.lift, lenRun]
        simpa only [Alignment.inspect_loop, Alignment.inspect_loop.body, ExactDecimalRef.parts,
          Std.bind_ok, Std.uncurry_apply_pair, Std.lift] using run
      · rw [h.2.1]
        simp only [List.cons_append, List.mem_append, List.mem_cons]
        constructor <;> rintro ⟨y, mem, nz⟩ <;> exact ⟨y, by tauto, nz⟩
      · intro y mem nonempty
        apply h.2.2 y _ nonempty
        simp only [List.cons_append, List.mem_append, List.mem_cons] at mem ⊢
        tauto

open DivisionProof (checked)
open IteratorOrder (words_snoc wordsValue_lt radix)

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
    ∃ bits, d.bit_len = .ok bits ∧ bits.val ≤ 256 ∧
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

theorem inspect_alignment {I : Type} (inst : core.iter.traits.iterator.Iterator I ExactRef)
    (it : I) (refs : List ExactRef) (next : Exhausts inst it refs)
    (valid : ∀ x ∈ refs, x.coefficient.val.length ≤ 4 ∧
      ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) :
    ∃ alignment, Alignment.inspect inst it = .ok alignment ∧
      AlignmentBounds refs alignment.minimum alignment.maximum alignment.bits alignment.nonzero := by
  obtain ⟨a,b,k,c,run,bounds⟩ := inspect_loop inst it refs []
    core.num.I64.MAX core.num.I64.MIN 0#u32 0#usize (by simp [AlignmentBounds]) next (by
    intro x mem ne
    let last := x.coefficient.val.getLast ne
    have found : x.coefficient.val.getLast? = some last := List.getLast?_eq_some_getLast ne
    obtain ⟨n,call,cap,upper,_⟩ := words_bit_len x (valid x mem).1 last found
      (Nat.pos_of_ne_zero ((valid x mem).2 last found))
    exact ⟨n,call,cap,upper⟩)
  exact ⟨⟨a,b,k,c⟩, by simp [Alignment.inspect, run, Std.bind_ok], by simpa using bounds⟩

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std Result
open RootCall.feelite_decnum.fixed_exact.sum
open _root_.feelite_decnum.fixed_exact.normalized
open DivisionProof (checked)
open IteratorOrder (wordsValue)

private theorem width_for_bits (bits : U32) :
    ∃ width, Width.for_bits bits = .ok width ∧
      match width with
      | .Word => bits.val ≤ 64
      | .DoubleWord => bits.val ≤ 128
      | .EightWords => True := by
  unfold Width.for_bits
  simp only [UScalar.le_equiv, show (0#u32).val = 0 from rfl, Nat.zero_le, ite_true,
    show (64#u32).val = 64 from rfl, show (65#u32).val = 65 from rfl,
    show (128#u32).val = 128 from rfl]
  by_cases word : bits.val ≤ 64
  · exact ⟨.Word, by rw [ite_eq_left word], word⟩
  · rw [ite_eq_right word, ite_eq_left (show 65 ≤ bits.val by omega)]
    by_cases two : bits.val ≤ 128
    · exact ⟨.DoubleWord, by rw [ite_eq_left two], two⟩
    · exact ⟨.EightWords, by rw [ite_eq_right two], trivial⟩

private theorem scaled_bit_bound
    (table : ∃ rows : Array U32 78#usize,
      _root_.feelite_decnum.decimal_limb.POWER10_BITS = .ok rows ∧
      ∀ i (hi : i < 78),
        10 ^ i < 2 ^ (rows.val[i]'(by rwa [rows.property])).val ∧
        (rows.val[i]'(by rwa [rows.property])).val ≤ 256)
    (bits : U32) (bound : bits.val ≤ 256) (places : Usize) (small : places.val < 78) :
    ∃ out, _root_.feelite_decnum.decimal_limb.scaled_bit_bound bits places = .ok out ∧
      out.val ≤ 512 ∧ ∀ n : Nat, n < 2 ^ bits.val → n * 10 ^ places.val < 2 ^ out.val := by
  unfold _root_.feelite_decnum.decimal_limb.scaled_bit_bound
  by_cases zero : places = 0#usize
  · subst places
    exact ⟨bits, by simp, by omega, by simp⟩
  · rw [ite_eq_right zero]
    obtain ⟨rows, run, powers⟩ := table
    obtain ⟨shift, read, shiftVal⟩ := checked (Array.index_usize_spec rows places
      (by change places.val < rows.val.length; rw [rows.property]; exact small))
    obtain ⟨power, shiftSize⟩ := powers places.val small
    rw [← shiftVal] at power shiftSize
    obtain ⟨out, add, outVal⟩ := checked (U32.add_spec (x := bits) (y := shift) (by scalar_tac))
    refine ⟨out, by simp only [run, Std.bind_ok, read, add], by omega, fun n nFits => ?_⟩
    rw [outVal, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt nFits power

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std

theorem powers10_eq :
    feelite.feelite_decnum.decimal_limb.POWERS10 = feelite_decnum.decimal_limb.POWERS10 := by
  unfold feelite.feelite_decnum.decimal_limb.POWERS10 feelite_decnum.decimal_limb.POWERS10
  rfl

theorem power10_bits_eq :
    feelite.feelite_decnum.decimal_limb.POWER10_BITS = feelite_decnum.decimal_limb.POWER10_BITS := by
  simp only [
    feelite.feelite_decnum.decimal_limb.POWER10_BITS, feelite_decnum.decimal_limb.POWER10_BITS,
    feelite.feelite_decnum.decimal_limb.power10_bits, feelite_decnum.decimal_limb.power10_bits,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0, feelite_decnum.decimal_limb.power10_bits_loop0,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0.body, feelite_decnum.decimal_limb.power10_bits_loop0.body,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0_loop0, feelite_decnum.decimal_limb.power10_bits_loop0_loop0,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0_loop0.body, feelite_decnum.decimal_limb.power10_bits_loop0_loop0.body,
    powers10_eq]

theorem power10_u128_eq :
    feelite.feelite_decnum.decimal_limb.power10_u128 = feelite_decnum.decimal_limb.power10_u128 := by
  funext places
  simp only [feelite.feelite_decnum.decimal_limb.power10_u128, feelite_decnum.decimal_limb.power10_u128, powers10_eq]
  rfl

theorem small_power10_eq :
    feelite.feelite_decnum.decimal_limb.small_power10 = feelite_decnum.decimal_limb.small_power10 := by
  funext places
  unfold feelite.feelite_decnum.decimal_limb.small_power10 feelite_decnum.decimal_limb.small_power10
    feelite.feelite_decnum.decimal_limb.WORD_POWERS10 feelite_decnum.decimal_limb.WORD_POWERS10
  rfl

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std Result
open feelite.feelite_decnum
open RootCall.feelite_decnum.fixed_exact.sum
open DivisionProof (checked)
open IteratorOrder (wordsValue)

private def WidthAdmits (width : _root_.feelite_decnum.fixed_exact.normalized.Width) (x : ExactRef) (q : I64) : Prop :=
  x.coefficient.val = [] ∨
    q.val ≤ x.exponent.val ∧
      match width with
      | .Word => wordsValue x.coefficient.val * 10 ^ (x.exponent.val - q.val).toNat < 2 ^ 63
      | .DoubleWord => wordsValue x.coefficient.val * 10 ^ (x.exponent.val - q.val).toNat < 2 ^ 127
      | .EightWords => True

theorem choose_width (alignment : Alignment) (refs : List ExactRef)
    (summary : AlignmentBounds refs alignment.minimum alignment.maximum alignment.bits alignment.nonzero) :
    ∃ width, alignment.width 0#u32 = .ok width ∧
      ∀ x ∈ refs, WidthAdmits width x alignment.minimum := by
  unfold Alignment.width
  by_cases empty : alignment.nonzero = 0#usize
  · rw [ite_eq_left empty]
    refine ⟨.Word,rfl,fun x mem => Or.inl ?_⟩
    by_contra ne
    have pos := (summary.2.2 x mem ne).1
    rw [empty] at pos
    exact (Nat.lt_irrefl 0) pos
  rw [ite_eq_right empty]
  let a := core.convert.num.FromI128I64.from alignment.maximum
  let b := core.convert.num.FromI128I64.from alignment.minimum
  have aVal : a.val = alignment.maximum.val := by
    simp only [a, core.convert.num.FromI128I64.from_val_eq]
  have bVal : b.val = alignment.minimum.val := by
    simp only [b, core.convert.num.FromI128I64.from_val_eq]
  obtain ⟨gap, sub, gapVal⟩ := checked (I128.sub_spec (x := a) (y := b)
    (by rw [aVal,bVal]; scalar_tac) (by rw [aVal,bVal]; scalar_tac))
  rw [aVal,bVal] at gapVal
  let cap := feelite.I128.Insts.CoreConvertFromU64.from _root_.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT
  have capRun : cap = .ok 77#i128 := by
    unfold cap feelite.I128.Insts.CoreConvertFromU64.from _root_.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT
    congr 1
  simp only [Std.lift, Std.bind_ok, show core.convert.num.FromI128I64.from alignment.maximum = a from rfl,
    show core.convert.num.FromI128I64.from alignment.minimum = b from rfl, sub,
    show feelite.I128.Insts.CoreConvertFromU64.from _root_.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT = cap from rfl, capRun]
  by_cases big : gap > 77#i128
  · rw [ite_eq_left big]
    refine ⟨.EightWords, rfl, fun x mem => ?_⟩
    by_cases h : x.coefficient.val = []
    · exact Or.inl h
    · exact Or.inr ⟨(summary.2.2 x mem h).2.1,trivial⟩
  rw [ite_eq_right big]
  by_cases h : ∃ x ∈ refs, x.coefficient.val ≠ []
  · obtain ⟨x, mem, nz⟩ := h
    obtain ⟨_, lower, upper, _⟩ := summary.2.2 x mem nz
    have range : 0 ≤ gap.val ∧ gap.val ≤ 77 := by
      change ¬ (77#i128).val < gap.val at big
      constructor <;> scalar_tac
    let places := IScalar.hcast .Usize gap
    have placesVal : places.val = gap.val.toNat := by
      rw [show places = IScalar.hcast .Usize gap from rfl, IScalar.hcast_val_eq,
        Int.emod_eq_of_lt range.1 (by scalar_tac)]
    have small : places.val < 78 := by rw [placesVal]; omega
    have table := Feelite.DivisionQuantumScalarWidth.powerBitTable
    obtain ⟨scaled, run, limit, bound⟩ :=
      scaled_bit_bound table alignment.bits summary.1 places small
    obtain ⟨withoutExtra, extraRun, extraVal⟩ := checked
      (U32.add_spec (x := scaled) (y := 0#u32) (by scalar_tac))
    obtain ⟨total, lastRun, totalVal⟩ := checked
      (U32.add_spec (x := withoutExtra) (y := 1#u32) (by scalar_tac))
    obtain ⟨width, kernel, fits⟩ := width_for_bits total
    refine ⟨width, ?_, fun y hy => ?_⟩
    · simp only [show IScalar.hcast .Usize gap = places from rfl, run, extraRun,
        lastRun, Std.bind_ok, kernel]
    by_cases empty : y.coefficient.val = []
    · exact Or.inl empty
    · obtain ⟨_, lo, hi, yBits⟩ := summary.2.2 y hy empty
      refine Or.inr ⟨lo,?_⟩
      have exponent : (y.exponent.val - alignment.minimum.val).toNat ≤ places.val := by
        rw [placesVal, gapVal]
        omega
      have yBound := (Nat.mul_le_mul_left (wordsValue y.coefficient.val)
        (Nat.pow_le_pow_right (by decide : 0 < 10) exponent)).trans_lt (bound _ yBits)
      cases width with
      | Word =>
        exact yBound.trans_le (Nat.pow_le_pow_right (by decide) (by scalar_tac))
      | DoubleWord =>
        exact yBound.trans_le (Nat.pow_le_pow_right (by decide) (by scalar_tac))
      | EightWords => trivial
  · have positive : 0 < alignment.nonzero.val :=
      Nat.pos_of_ne_zero (fun eq => empty ((UScalar.eq_equiv ..).mpr eq))
    exact False.elim (h (summary.2.1.mp positive))

end Feelite.MedianPair
