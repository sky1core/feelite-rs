import SumAlignment
import DivisionQuantumScalarWidth

namespace Feelite.SumWidth

open Aeneas Aeneas.Std
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef Width)
open StackExtract.feelite_decnum.fixed_exact.sum (Alignment)
open SumAlignment (nonzero)
open DivisionProof (checked)
open IteratorOrder (wordsValue)

def alignedMagnitude (minimum : I64) (x : ExactDecimalRef) : Nat :=
  wordsValue x.coefficient.val * 10 ^ (x.exponent.val - minimum.val).toNat

def FitsWidth (refs : List ExactDecimalRef) (minimum : I64) (extra signedBits : Nat) : Prop :=
  ∃ bits, bits + extra ≤ signedBits ∧
    ∀ x ∈ refs, minimum.val ≤ x.exponent.val ∧ alignedMagnitude minimum x < 2 ^ bits

def Admits (width : Width) (refs : List ExactDecimalRef) (min : I64) (extra : Nat) : Prop :=
  match width with
  | .Word => FitsWidth refs min extra 63
  | .DoubleWord => FitsWidth refs min extra 127
  | .EightWords => True

theorem count_bits (count : Usize) (pos : 0 < count.val) (cap : count.val ≤ 2 ^ 20) :
    ∃ (prior : Usize) (extra : U32), (count - 1#usize : Result Usize) = .ok prior ∧
      (core.num.Usize.BITS - core.num.Usize.leading_zeros prior : Result U32) = .ok extra ∧
      extra.val ≤ 20 ∧ count.val ≤ 2 ^ extra.val := by
  obtain ⟨prior, sub, value, _⟩ := checked (Usize.sub_spec (x := count) (y := 1#usize)
    (by change 1 ≤ count.val; omega))
  change prior.val = count.val - 1 at value
  let size := UScalarTy.Usize.numBits
  have platform : 32 ≤ size ∧ size ≤ 64 := by
    change 32 ≤ System.Platform.numBits ∧ System.Platform.numBits ≤ 64
    rcases System.Platform.numBits_eq with h | h <;> omega
  have sizeVal : core.num.Usize.BITS.val = size := by
    unfold core.num.Usize.BITS UScalar.ofNat
    apply UScalar.ofNatCore_val_eq
  have logBound : prior.val.log2 < 20 := by
    by_cases empty : prior.val = 0
    · simp [empty]
    · exact (Nat.log2_lt empty).mpr (by omega)
  let zeros := core.num.Usize.leading_zeros prior
  have zeroVal : zeros.val = if prior.val = 0 then size else size - prior.val.log2 - 1 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros prior.bv)).toNat = _
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    change (if prior.bv = 0 then size else size - Nat.log 2 prior.val - 1) % 2 ^ 32 = _
    have empty : prior.bv = 0 ↔ prior.val = 0 := ⟨fun h => by simp [UScalar.val, h],
      fun h => BitVec.toNat_inj.mp h⟩
    rw [← Nat.log2_eq_log_two]
    by_cases zero : prior.val = 0
    · rw [ite_eq_left (empty.mpr zero), ite_eq_left zero, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (fun h => zero (empty.mp h)), ite_eq_right zero, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨extra, run, extraVal, _⟩ := checked (U32.sub_spec
    (x := core.num.Usize.BITS) (y := zeros) (by rw [zeroVal, sizeVal]; split <;> omega))
  rw [zeroVal, sizeVal] at extraVal
  refine ⟨prior, extra, sub, run, ?_, ?_⟩
  · split at extraVal <;> omega
  · by_cases empty : prior.val = 0
    · rw [ite_eq_left empty] at extraVal
      have a : extra.val = 0 := by omega
      rw [a]
      omega
    · rw [ite_eq_right empty] at extraVal
      have a : extra.val = prior.val.log2 + 1 := by omega
      have lower := Nat.lt_log2_self (n := prior.val)
      rw [a]
      omega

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
      feelite.feelite_decnum.decimal_limb.POWER10_BITS = .ok rows ∧
      ∀ i (hi : i < 78),
        10 ^ i < 2 ^ (rows.val[i]'(by rwa [rows.property])).val ∧
        (rows.val[i]'(by rwa [rows.property])).val ≤ 256)
    (bits : U32) (bound : bits.val ≤ 256) (places : Usize) (small : places.val < 78) :
    ∃ out, feelite.feelite_decnum.decimal_limb.scaled_bit_bound bits places = .ok out ∧
      out.val ≤ 512 ∧ ∀ n : Nat, n < 2 ^ bits.val → n * 10 ^ places.val < 2 ^ out.val := by
  unfold feelite.feelite_decnum.decimal_limb.scaled_bit_bound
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

private theorem powerBitTables :
    feelite.feelite_decnum.decimal_limb.POWER10_BITS = feelite_decnum.decimal_limb.POWER10_BITS := by
  simp only [
    feelite.feelite_decnum.decimal_limb.POWER10_BITS, feelite_decnum.decimal_limb.POWER10_BITS,
    feelite.feelite_decnum.decimal_limb.power10_bits, feelite_decnum.decimal_limb.power10_bits,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0, feelite_decnum.decimal_limb.power10_bits_loop0,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0.body, feelite_decnum.decimal_limb.power10_bits_loop0.body,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0_loop0, feelite_decnum.decimal_limb.power10_bits_loop0_loop0,
    feelite.feelite_decnum.decimal_limb.power10_bits_loop0_loop0.body, feelite_decnum.decimal_limb.power10_bits_loop0_loop0.body,
    show feelite.feelite_decnum.decimal_limb.POWERS10 =
      feelite_decnum.decimal_limb.POWERS10 by
        unfold feelite.feelite_decnum.decimal_limb.POWERS10 feelite_decnum.decimal_limb.POWERS10
        rfl]

theorem choose (alignment : Alignment) (refs : List ExactDecimalRef)
    (summary : SumAlignment.Bounds refs alignment)
    (nonempty : alignment.nonzero ≠ 0#usize) (extra : U32) (smallExtra : extra.val ≤ 20) :
    ∃ width, alignment.width extra = .ok width ∧
      Admits width (nonzero refs) alignment.minimum extra.val := by
  unfold Alignment.width
  rw [ite_eq_right nonempty]
  let a := core.convert.num.FromI128I64.from alignment.maximum
  let b := core.convert.num.FromI128I64.from alignment.minimum
  have aVal : a.val = alignment.maximum.val := by
    simp only [a, core.convert.num.FromI128I64.from_val_eq]
  have bVal : b.val = alignment.minimum.val := by
    simp only [b, core.convert.num.FromI128I64.from_val_eq]
  obtain ⟨gap, sub, gapVal⟩ := checked (I128.sub_spec (x := a) (y := b)
    (by rw [aVal,bVal]; scalar_tac) (by rw [aVal,bVal]; scalar_tac))
  rw [aVal,bVal] at gapVal
  let cap := feelite.I128.Insts.CoreConvertFromU64.from feelite.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT
  have capRun : cap = .ok 77#i128 := by
    unfold cap feelite.I128.Insts.CoreConvertFromU64.from feelite.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT
    congr 1
  simp only [Std.lift, Std.bind_ok, show core.convert.num.FromI128I64.from alignment.maximum = a from rfl,
    show core.convert.num.FromI128I64.from alignment.minimum = b from rfl, sub,
    show feelite.I128.Insts.CoreConvertFromU64.from feelite.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT = cap from rfl, capRun]
  by_cases big : gap > 77#i128
  · exact ⟨.EightWords, by rw [ite_eq_left big], trivial⟩
  rw [ite_eq_right big]
  have nzCount : 0 < (nonzero refs).length := by
    rw [← summary.count]
    exact Nat.pos_of_ne_zero fun eq => nonempty ((UScalar.eq_equiv ..).mpr eq)
  obtain ⟨x, mem⟩ := List.length_pos_iff_exists_mem.mp nzCount
  obtain ⟨lower, upper, _⟩ := summary.terms x mem
  have range : 0 ≤ gap.val ∧ gap.val ≤ 77 := by
    change ¬ (77#i128).val < gap.val at big
    constructor <;> scalar_tac
  let places := IScalar.hcast .Usize gap
  have placesVal : places.val = gap.val.toNat := by
    rw [show places = IScalar.hcast .Usize gap from rfl, IScalar.hcast_val_eq,
      Int.emod_eq_of_lt range.1 (by scalar_tac)]
  have small : places.val < 78 := by rw [placesVal]; omega
  have table := Feelite.DivisionQuantumScalarWidth.powerBitTable
  rw [← powerBitTables] at table
  obtain ⟨scaled, run, limit, bound⟩ :=
    scaled_bit_bound table alignment.bits summary.bits places small
  obtain ⟨withExtra, extraRun, extraVal⟩ := checked
    (U32.add_spec (x := scaled) (y := extra) (by scalar_tac))
  obtain ⟨total, lastRun, totalVal⟩ := checked
    (U32.add_spec (x := withExtra) (y := 1#u32) (by scalar_tac))
  rw [show (1#u32).val = 1 from rfl] at totalVal
  obtain ⟨width, kernel, fits⟩ := width_for_bits total
  refine ⟨width, ?_, ?_⟩
  · simp only [show IScalar.hcast .Usize gap = places from rfl, run, extraRun,
      lastRun, Std.bind_ok, kernel]
  · have forTerm (y : ExactDecimalRef) (hy : y ∈ nonzero refs) :
        alignment.minimum.val ≤ y.exponent.val ∧ alignedMagnitude alignment.minimum y < 2 ^ scaled.val := by
      obtain ⟨lo, hi, yBits⟩ := summary.terms y hy
      have exponent : (y.exponent.val - alignment.minimum.val).toNat ≤ places.val := by
        rw [placesVal, gapVal]
        omega
      exact ⟨lo, (Nat.mul_le_mul_left (wordsValue y.coefficient.val)
        (Nat.pow_le_pow_right (by decide : 0 < 10) exponent)).trans_lt (bound _ yBits)⟩
    cases width with
    | Word => exact ⟨scaled.val, by omega, forTerm⟩
    | DoubleWord => exact ⟨scaled.val, by omega, forTerm⟩
    | EightWords => trivial

end Feelite.SumWidth
