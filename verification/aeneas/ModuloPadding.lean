import NormalizeDivisionReference.TrailingZeroPadding
import NormalizeDivisionReference.NormalizeTrimLink
import DecimalModuloPremises
import NormalizeDivisionReference.NormalizeWordDivision
import WordDivisionTraversal

namespace Feelite.ModuloPadding

open Aeneas Aeneas.Std
open Feelite.DecimalNormalization

set_option linter.concreteInstances false

@[instance_reducible] noncomputable def primitives : DecimalNormalizeExtract.ExternalFunctions where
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

private theorem chunkSame :
    @DecimalNormalizeExtract.decimal_factors.trailing_zero_chunk primitives =
    feelite_decnum.decimal_factors.trailing_zero_chunk := by
  funext word
  unfold DecimalNormalizeExtract.decimal_factors.trailing_zero_chunk
    feelite_decnum.decimal_factors.trailing_zero_chunk
    DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS
    feelite_decnum.decimal_limb.POWER10_CHUNK_DIGITS
  rfl

theorem kernelSame (w s : Slice U64) (limit : I128) :
    @DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros primitives w s limit =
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
  rw [chunkSame]
  rfl

theorem stripSame :
    @DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros primitives =
  feelite_decnum.decimal_factors.strip_u128_trailing_zeros := by
  funext coefficient limit
  simp only [DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros,
    feelite_decnum.decimal_factors.strip_u128_trailing_zeros,
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks,
    feelite_decnum.decimal_factors.strip_u128_chunks,
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks_loop,
    feelite_decnum.decimal_factors.strip_u128_chunks_loop,
    DecimalNormalizeExtract.decimal_factors.strip_u128_chunks_loop.body,
    feelite_decnum.decimal_factors.strip_u128_chunks_loop.body,
    chunkSame, DecimalNormalizeExtract.decimal_limb.small_power10,
    feelite_decnum.decimal_limb.small_power10,
    DecimalNormalizeExtract.decimal_limb.WORD_POWERS10,
    feelite_decnum.decimal_limb.WORD_POWERS10]
  rfl

theorem same (a : feelite_decnum.Uint256) (limit : U64) :
    @DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding primitives a limit =
    feelite_decnum.decimal_factors.Uint256.remove_decimal_padding a limit := by
  unfold DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding
    feelite_decnum.decimal_factors.Uint256.remove_decimal_padding
  simp only [kernelSame, stripSame]
  rfl

theorem widen : @U32ToI128Contract primitives := by
  intro x
  refine ⟨UScalar.hcast .I128 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U32.lt_succ_max x
  change Int.bmod (x.val : Int) (2^128) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem padding_of_correct
    (correct : @OuterContractsFor primitives 4 →
      DecimalPadding.RemovesZeros DivisionSpec.coefficientValue
        (@DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding primitives))
    (zeros : @TrailingZerosContract primitives)
    (separate : @SeparateDivContractFor primitives 4)
    (inPlace : @InPlaceDivContractFor primitives 4)
    (search : DecimalModuloPremises.RPositionPremise DecimalModuloPremises.extractedRPosition) :
    DecimalPadding.RemovesZeros DecimalModuloSpec.coefficientValue
      feelite_decnum.decimal_factors.Uint256.remove_decimal_padding := by
  let : DecimalNormalizeExtract.ExternalFunctions := primitives
  have contracts : OuterContractsFor 4 :=
    ⟨zeros, widen, separate, inPlace, trim_contract_of_search
      (fun it fresh width => search it fresh (width.trans (by decide))) ⟨rfl, fun _ _ => rfl⟩⟩
  intro a limit
  rw [← same]
  exact correct contracts a limit

theorem padding (zeros : @TrailingZerosContract primitives)
    (separate : @SeparateDivContractFor primitives 4)
    (inPlace : @InPlaceDivContractFor primitives 4)
    (search : DecimalModuloPremises.RPositionPremise DecimalModuloPremises.extractedRPosition) :
    DecimalPadding.RemovesZeros DecimalModuloSpec.coefficientValue
      feelite_decnum.decimal_factors.Uint256.remove_decimal_padding :=
  padding_of_correct (@TrailingZeros.remove_decimal_padding_correct primitives 4 le_rfl)
    zeros separate inPlace search

#print axioms padding

end Feelite.ModuloPadding

namespace Feelite.ModuloWords

open DecimalNormalization (SeparateDivContractFor InPlaceDivContractFor)
open ModuloPadding (primitives)

theorem separate : @SeparateDivContractFor primitives 4 :=
  WordDivisionModel.separate_of_traversal (ext := primitives) 4 rfl

theorem inPlace : @InPlaceDivContractFor primitives 4 :=
  WordDivisionModel.normalizationWidth_of_correspondence (ext := primitives) 4 WordDivisionTraversal.agrees

end Feelite.ModuloWords
