import NormalizeDivisionReference.TrailingZeroPadding
import NormalizeDivisionReference.NormalizeWordDivision
import NormalizeDivisionReference.NormalizeWordSearch
import QuantizeWordSearch

namespace Feelite.TrailingZeroQuantize

open Aeneas Aeneas.Std
open feelite_decnum
open Feelite.DecimalNormalization
open Feelite.DecimalQuantizationPremises (StripPaddingPremise U64ToI128Contract wordsValue)

set_option linter.concreteInstances false

@[instance_reducible] private noncomputable def primitives : DecimalNormalizeExtract.ExternalFunctions where
  fromU32 := I128.Insts.CoreConvertFromU32.from
  toI64 := NormalizeDivisionReference.feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  toU64 := NormalizeDivisionReference.feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  iteratorRPosition := @feelite_decnum.core.iter.traits.iterator.Iterator.rposition.default
  carryingMulAdd := feelite_decnum.core.num.U64.carrying_mul_add
  trailingZeros := feelite_decnum.core.num.U64.trailing_zeros
  mapOr := @feelite_decnum.core.option.Option.map_or
  sliceRPosition := @feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
  firstMut := @feelite_decnum.core.slice.Slice.first_mut
  vecAsMutSlice := fun _ v => .ok (alloc.vec.Vec.deref_mut v)
  divideSeparate := div_word.div_word
  divideInPlace := div_word.div_word_in_place

attribute [local instance] primitives

private theorem chunk_eq :
    DecimalNormalizeExtract.decimal_factors.trailing_zero_chunk = decimal_factors.trailing_zero_chunk := by
  unfold DecimalNormalizeExtract.decimal_factors.trailing_zero_chunk decimal_factors.trailing_zero_chunk
    DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS decimal_limb.POWER10_CHUNK_DIGITS
  rfl

private theorem strip128_eq :
    DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros =
      decimal_factors.strip_u128_trailing_zeros := by
  unfold DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros decimal_factors.strip_u128_trailing_zeros
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks decimal_factors.strip_u128_chunks
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks_loop decimal_factors.strip_u128_chunks_loop
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks_loop.body decimal_factors.strip_u128_chunks_loop.body
    DecimalNormalizeExtract.decimal_limb.small_power10 decimal_limb.small_power10
    DecimalNormalizeExtract.decimal_limb.WORD_POWERS10 decimal_limb.WORD_POWERS10
  simp only [chunk_eq]
  with_unfolding_all rfl

theorem stripPadding128
    (zeros : DecimalQuantizationPremises.TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros) :
    StripPaddingPremise (fun c : U128 => c.val) 38
      decimal_factors.strip_u128_trailing_zeros := by
  intro c limit
  obtain ⟨out, removed, run, within, _, value, wasZero, stopped⟩ :=
    @TrailingZeros.strip_u128_correct primitives zeros c limit
  have bound : removed.val ≤ 38 := by
    by_cases h : c.val = 0
    · rw [wasZero h]
      decide
    · change c.val = out.val * 10 ^ removed.val at value
      have outPos : 0 < out.val := by
        by_contra! zero
        simp [Nat.eq_zero_of_le_zero zero] at value
        exact h value
      by_contra! large
      have low := Nat.pow_le_pow_right (by decide : 0 < 10) (show 39 ≤ removed.val by omega)
      have lower := Nat.le_mul_of_pos_left (10 ^ removed.val) outPos
      have fit : c.val < 2 ^ 128 := c.hBounds
      have tooLarge : (2 : Nat) ^ 128 ≤ 10 ^ 39 := by decide
      omega
  rw [strip128_eq] at run
  exact ⟨out, removed, run, within, bound, value, wasZero, stopped⟩

private theorem strip_wide_eq :
    DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros =
      decimal_factors.strip_decimal_trailing_zeros := by
  unfold DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros
    decimal_factors.strip_decimal_trailing_zeros
    DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros_loop
    decimal_factors.strip_decimal_trailing_zeros_loop
    DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros_loop.body
    decimal_factors.strip_decimal_trailing_zeros_loop.body
    DecimalNormalizeExtract.decimal_limb.small_power10 decimal_limb.small_power10
    DecimalNormalizeExtract.decimal_limb.WORD_POWERS10 decimal_limb.WORD_POWERS10
  simp only [chunk_eq]
  rfl

private theorem remove_eq
    (fromU64 : U64ToI128Contract I128.Insts.CoreConvertFromU64.from)
    (c : feelite_decnum.Uint256) (limit : U64) :
    DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding c limit =
      decimal_factors.Uint256.remove_decimal_padding c limit := by
  obtain ⟨i, run, val⟩ := fromU64 limit
  have castVal : (UScalar.hcast .I128 limit).val = (limit.val : Int) := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (limit.val : Int) (2 ^ 128) = _
    have h : limit.val < 2 ^ 64 := limit.hBounds
    apply Int.bmod_eq_of_le_mul_two <;> omega
  have eq : i = UScalar.hcast .I128 limit := (IScalar.eq_equiv _ _).2 (val.trans castVal.symm)
  unfold DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding
    decimal_factors.Uint256.remove_decimal_padding
  simp only [strip128_eq, strip_wide_eq, run, eq, DecimalNormalizeExtract.I128.Insts.CoreConvertFromU64.from]
  with_unfolding_all rfl

theorem stripPadding256
    (zeros : DecimalQuantizationPremises.TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros)
    (search : SliceSearch.LastIndex QuantizeWordSearch.find)
    (fromU32 : DecimalQuantizationPremises.U32ToI128Contract I128.Insts.CoreConvertFromU32.from)
    (fromU64 : U64ToI128Contract I128.Insts.CoreConvertFromU64.from) :
    StripPaddingPremise (fun c : feelite_decnum.Uint256 => wordsValue c.val) 77
      decimal_factors.Uint256.remove_decimal_padding := by
  have outer : @OuterContractsFor primitives 4 :=
    ⟨zeros, fromU32, WordDivisionModel.separate_of_traversal 4 rfl,
      WordDivisionModel.normalizationWidth_of_correspondence 4 WordDivisionTraversal.agrees,
      trim_contract_of_search (NormalizeWordSearch.premiseFor search 4)
        ⟨rfl, fun _ _ => rfl⟩⟩
  intro c limit
  rw [← remove_eq fromU64]
  exact @TrailingZeros.remove_decimal_padding_correct primitives 4 le_rfl outer c limit

end Feelite.TrailingZeroQuantize

#print axioms Feelite.TrailingZeroQuantize.stripPadding128
#print axioms Feelite.TrailingZeroQuantize.stripPadding256
