import DecimalNormalizeExtract
import ExactArithmeticProbe

namespace Feelite.NormalizeExtractedBridge
open Aeneas Aeneas.Std
set_option linter.concreteInstances false

@[instance_reducible] noncomputable def exactPrimitives : DecimalNormalizeExtract.ExternalFunctions where
  fromU32 := feelite_decnum.I128.Insts.CoreConvertFromU32.from
  toI64 := feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  toU64 := feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  iteratorRPosition := @feelite_decnum.core.iter.traits.iterator.Iterator.rposition.default
  carryingMulAdd := feelite_decnum.core.num.U64.carrying_mul_add
  trailingZeros := feelite_decnum.core.num.U64.trailing_zeros
  mapOr := @feelite_decnum.core.option.Option.map_or
  sliceRPosition := @feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
  firstMut := @feelite_decnum.core.slice.Slice.first_mut
  vecAsMutSlice := fun _ v => .ok (alloc.vec.Vec.deref_mut v)
  divideSeparate := feelite_decnum.div_word.div_word
  divideInPlace := feelite_decnum.div_word.div_word_in_place

theorem stripDecimalTrailingZerosSame (w s : Slice U64) (limit : I128) :
    @DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros exactPrimitives w s limit =
    feelite_decnum.decimal_factors.strip_decimal_trailing_zeros w s limit := by
  unfold DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros
    feelite_decnum.decimal_factors.strip_decimal_trailing_zeros
    DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros_loop
    feelite_decnum.decimal_factors.strip_decimal_trailing_zeros_loop
    DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros_loop.body
    feelite_decnum.decimal_factors.strip_decimal_trailing_zeros_loop.body
    DecimalNormalizeExtract.decimal_limb.small_power10 feelite_decnum.decimal_limb.small_power10
    DecimalNormalizeExtract.decimal_limb.WORD_POWERS10
    feelite_decnum.decimal_limb.WORD_POWERS10
  with_unfolding_all rfl

private theorem stripU128Same (c : U128) (limit : U64) :
    @DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros exactPrimitives c limit =
    feelite_decnum.decimal_factors.strip_u128_trailing_zeros c limit := by
  unfold DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros
    feelite_decnum.decimal_factors.strip_u128_trailing_zeros
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks
    feelite_decnum.decimal_factors.strip_u128_chunks
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks_loop
    feelite_decnum.decimal_factors.strip_u128_chunks_loop
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks_loop.body
    feelite_decnum.decimal_factors.strip_u128_chunks_loop.body
    DecimalNormalizeExtract.decimal_factors.trailing_zero_chunk
    feelite_decnum.decimal_factors.trailing_zero_chunk
    DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS
    feelite_decnum.decimal_limb.POWER10_CHUNK_DIGITS
    DecimalNormalizeExtract.decimal_limb.small_power10 feelite_decnum.decimal_limb.small_power10
    DecimalNormalizeExtract.decimal_limb.WORD_POWERS10 feelite_decnum.decimal_limb.WORD_POWERS10
  with_unfolding_all rfl

theorem removeDecimalPaddingSame (a : feelite_decnum.Uint256) (limit : U64) :
    @DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding exactPrimitives a limit =
    feelite_decnum.decimal_factors.Uint256.remove_decimal_padding a limit := by
  unfold DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding
    feelite_decnum.decimal_factors.Uint256.remove_decimal_padding
  simp only [stripDecimalTrailingZerosSame, stripU128Same]
  with_unfolding_all rfl

noncomputable section
local instance : DecimalNormalizeExtract.ExternalFunctions := exactPrimitives

theorem scaleSame (c : feelite_decnum.Uint256) (n : U64) :
    @DecimalNormalizeExtract.decimal_limb.Uint256.scale exactPrimitives c n =
    feelite_decnum.decimal_limb.Uint256.scale c n := by
  have mulBody : ∀ f it back carry,
      DecimalNormalizeExtract.radix_carry.multiply_add_loop.body f it back carry =
      feelite_decnum.radix_carry.multiply_add_loop.body f it back carry := by
    intro f it back carry
    unfold DecimalNormalizeExtract.radix_carry.multiply_add_loop.body
      feelite_decnum.radix_carry.multiply_add_loop.body
    rfl
  have mulLoop : ∀ i b f carry, DecimalNormalizeExtract.radix_carry.multiply_add_loop i b f carry =
      feelite_decnum.radix_carry.multiply_add_loop i b f carry := by
    intro i b f carry
    unfold DecimalNormalizeExtract.radix_carry.multiply_add_loop feelite_decnum.radix_carry.multiply_add_loop
    simp only [mulBody]
  have mul : ∀ w f i, DecimalNormalizeExtract.radix_carry.multiply_add w f i =
      feelite_decnum.radix_carry.multiply_add w f i := by
    intro w f i
    unfold DecimalNormalizeExtract.radix_carry.multiply_add feelite_decnum.radix_carry.multiply_add
    simp only [mulLoop]
  have digits : DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS =
      feelite_decnum.decimal_limb.POWER10_CHUNK_DIGITS := by
    unfold DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS
      feelite_decnum.decimal_limb.POWER10_CHUNK_DIGITS
    rfl
  have p10 : DecimalNormalizeExtract.decimal_limb.small_power10 = feelite_decnum.decimal_limb.small_power10 := by
    unfold DecimalNormalizeExtract.decimal_limb.small_power10 feelite_decnum.decimal_limb.small_power10
      DecimalNormalizeExtract.decimal_limb.WORD_POWERS10 feelite_decnum.decimal_limb.WORD_POWERS10
    rfl
  have first : ∀ w : Slice U64, DecimalNormalizeExtract.core.slice.Slice.first_mut w =
      feelite_decnum.core.slice.Slice.first_mut w := by intro w; rfl
  have scaleBody : ∀ w u p,
      DecimalNormalizeExtract.decimal_limb.scale_words_loop.body w u p =
      feelite_decnum.decimal_limb.scale_words_loop.body w u p := by
    intro w u p
    unfold DecimalNormalizeExtract.decimal_limb.scale_words_loop.body
      feelite_decnum.decimal_limb.scale_words_loop.body
    simp only [digits, p10, mul, first]
    rfl
  have scaleLoop : ∀ w u p, DecimalNormalizeExtract.decimal_limb.scale_words_loop w u p =
      feelite_decnum.decimal_limb.scale_words_loop w u p := by
    intro w u p
    unfold DecimalNormalizeExtract.decimal_limb.scale_words_loop feelite_decnum.decimal_limb.scale_words_loop
    simp only [scaleBody]
  have scale : ∀ w u p, DecimalNormalizeExtract.decimal_limb.scale_words w u p =
      feelite_decnum.decimal_limb.scale_words w u p := by
    intro w u p
    unfold DecimalNormalizeExtract.decimal_limb.scale_words feelite_decnum.decimal_limb.scale_words
    simp only [scaleLoop]
  have maxShift : DecimalNormalizeExtract.decimal_limb.MAX_POWER10_SHIFT =
      feelite_decnum.decimal_limb.MAX_POWER10_SHIFT := by
    unfold DecimalNormalizeExtract.decimal_limb.MAX_POWER10_SHIFT
      feelite_decnum.decimal_limb.MAX_POWER10_SHIFT
    rfl
  have empty : DecimalNormalizeExtract.Uint256.is_zero = feelite_decnum.Uint256.is_zero := rfl
  unfold DecimalNormalizeExtract.decimal_limb.Uint256.scale feelite_decnum.decimal_limb.Uint256.scale
  simp only [scale, maxShift, empty]
end

#print axioms stripDecimalTrailingZerosSame
#print axioms removeDecimalPaddingSame
#print axioms scaleSame
end Feelite.NormalizeExtractedBridge
