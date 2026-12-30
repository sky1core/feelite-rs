import NormalizeTerminal
import NormalizeReference.CoreWorld.IntegerProjectionScale

namespace Feelite.DecimalNormalization
set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]
open Aeneas Aeneas.Std Result ControlFlow
open feelite.Feelite.ExactComparisonPremiseModels

private theorem same_limb (localPrim : IntrinsicPremise DecimalNormalizeExtract.core.num.U64.carrying_mul_add)
    (referencePrim : IntrinsicPremise feelite.core.num.U64.carrying_mul_add)
    (w d c : U64) :
    DecimalNormalizeExtract.core.num.U64.carrying_mul_add w d c 0#u64 =
      feelite.core.num.U64.carrying_mul_add w d c 0#u64 := by
  obtain ⟨lo1, hi1, h1, v1⟩ := localPrim w d c
  obtain ⟨lo2, hi2, h2, v2⟩ := referencePrim w d c
  have products := v1.trans v2.symm
  change lo1.val + hi1.val * 18446744073709551616 =
    lo2.val + hi2.val * 18446744073709551616 at products
  have ranges1 : lo1.val < 18446744073709551616 := U64.lt_succ_max _
  have ranges2 : lo2.val < 18446744073709551616 := U64.lt_succ_max _
  have lows : lo1.val = lo2.val := by
    have mods := congrArg (fun x => x % 18446744073709551616) products
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero,
      Nat.mod_eq_of_lt ranges1, Nat.mod_eq_of_lt ranges2, Nat.mod_mod] using mods
  have highs : hi1.val = hi2.val := by omega
  have lo := (UScalar.eq_equiv _ _).2 lows
  have hi := (UScalar.eq_equiv _ _).2 highs
  rw [h1,h2,lo,hi]

theorem model_scale_link
    (localMul : IntrinsicPremise DecimalNormalizeExtract.core.num.U64.carrying_mul_add)
    (referenceMul : IntrinsicPremise feelite.core.num.U64.carrying_mul_add)
    (localFirst : FirstMutPremise.{0} DecimalNormalizeExtract.core.slice.Slice.first_mut)
    (referenceFirst : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut)
    (a : feelite_decnum.Uint256) (n : U64) :
    DecimalNormalizeExtract.decimal_limb.Uint256.scale a n =
      feelite.feelite_decnum.decimal_limb.Uint256.scale a n := by
  have mulBody : ∀ f it back c,
      DecimalNormalizeExtract.radix_carry.multiply_add_loop.body f it back c =
        feelite.feelite_decnum.radix_carry.multiply_add_loop.body f it back c := by
    intro f it b c
    unfold DecimalNormalizeExtract.radix_carry.multiply_add_loop.body
      feelite.feelite_decnum.radix_carry.multiply_add_loop.body
    simp only [same_limb localMul referenceMul]
    rfl
  have mulLoop : ∀ i b f c, DecimalNormalizeExtract.radix_carry.multiply_add_loop i b f c =
      feelite.feelite_decnum.radix_carry.multiply_add_loop i b f c := by
    intro i b f c
    unfold DecimalNormalizeExtract.radix_carry.multiply_add_loop feelite.feelite_decnum.radix_carry.multiply_add_loop
    simp only [mulBody]
  have mul : ∀ w f i, DecimalNormalizeExtract.radix_carry.multiply_add w f i =
      feelite.feelite_decnum.radix_carry.multiply_add w f i := by
    intro w f i
    unfold DecimalNormalizeExtract.radix_carry.multiply_add feelite.feelite_decnum.radix_carry.multiply_add
    simp only [mulLoop]
  have digits : DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS =
      feelite.feelite_decnum.decimal_limb.POWER10_CHUNK_DIGITS := by
    unfold DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS
      feelite.feelite_decnum.decimal_limb.POWER10_CHUNK_DIGITS
    rfl
  have p10 : DecimalNormalizeExtract.decimal_limb.small_power10 = feelite.feelite_decnum.decimal_limb.small_power10 := by
    unfold DecimalNormalizeExtract.decimal_limb.small_power10
      feelite.feelite_decnum.decimal_limb.small_power10
      DecimalNormalizeExtract.decimal_limb.WORD_POWERS10
      feelite.feelite_decnum.decimal_limb.WORD_POWERS10
    rfl
  have scaleBody : ∀ w u p,
      DecimalNormalizeExtract.decimal_limb.scale_words_loop.body w u p =
        feelite.feelite_decnum.decimal_limb.scale_words_loop.body w u p := by
    intro w u p
    unfold DecimalNormalizeExtract.decimal_limb.scale_words_loop.body
      feelite.feelite_decnum.decimal_limb.scale_words_loop.body
    simp only [digits, p10, mul]
    split
    · iterate 3 (congr 1; funext x)
      congr 1
      funext ⟨⟨xs, tail⟩, back⟩
      simp only [Std.uncurry_apply_pair]
      congr 1
      funext factor
      congr 1
      funext ⟨carry, out⟩
      simp only [Std.uncurry_apply_pair]
      split
      · obtain ⟨localWrite, localRun, localWritten⟩ := localFirst tail
        obtain ⟨referenceWrite, referenceRun, referenceWritten⟩ := referenceFirst tail
        change DecimalNormalizeExtract.core.slice.Slice.first_mut tail = _ at localRun
        change feelite.core.slice.Slice.first_mut tail = _ at referenceRun
        rw [localRun, referenceRun, Std.bind_ok, Std.bind_ok]
        cases head : tail.val.head? <;> simp only [head] at localWritten referenceWritten <;>
          simp only [Std.uncurry_apply_pair, localWritten, referenceWritten]
      · rfl
    · rfl
  have scaleLoop : ∀ w u p,
      DecimalNormalizeExtract.decimal_limb.scale_words_loop w u p =
        feelite.feelite_decnum.decimal_limb.scale_words_loop w u p := by
    intro w u p
    unfold DecimalNormalizeExtract.decimal_limb.scale_words_loop feelite.feelite_decnum.decimal_limb.scale_words_loop
    simp only [scaleBody]
  have scale : ∀ w u p, DecimalNormalizeExtract.decimal_limb.scale_words w u p =
      feelite.feelite_decnum.decimal_limb.scale_words w u p := by
    intro w u p
    unfold DecimalNormalizeExtract.decimal_limb.scale_words feelite.feelite_decnum.decimal_limb.scale_words
    simp only [scaleLoop]
  have maxShift : DecimalNormalizeExtract.decimal_limb.MAX_POWER10_SHIFT =
      feelite.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT := by
    unfold DecimalNormalizeExtract.decimal_limb.MAX_POWER10_SHIFT feelite.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT
    rfl
  have empty : DecimalNormalizeExtract.Uint256.is_zero = feelite.feelite_decnum.Uint256.is_zero := rfl
  unfold DecimalNormalizeExtract.decimal_limb.Uint256.scale feelite.feelite_decnum.decimal_limb.Uint256.scale
  simp only [scale, maxShift, empty]

theorem model_scale_contract
    (localMul : IntrinsicPremise DecimalNormalizeExtract.core.num.U64.carrying_mul_add)
    (referenceMul : IntrinsicPremise feelite.core.num.U64.carrying_mul_add)
    (localFirst : FirstMutPremise.{0} DecimalNormalizeExtract.core.slice.Slice.first_mut)
    (referenceFirst : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut) :
    ScaleModelContract := by
  intro a n
  obtain ⟨b, f, run, fits, val, _⟩ :=
    feelite.Feelite.IntegerProjectionProofs.scale_correct referenceMul referenceFirst a n
  rw [model_scale_link localMul referenceMul localFirst referenceFirst]
  exact ⟨b, f, run, fits, val⟩

#print axioms model_scale_link
#print axioms model_scale_contract
end Feelite.DecimalNormalization
