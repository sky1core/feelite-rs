import DecimalQuantizationRounding
import DecimalQuantizationFinalStatementTypes

namespace Feelite.DecimalQuantizationProof

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Feelite.DecimalQuantizationPremises Feelite.DecimalQuantizationSpec feelite_decnum
open feelite_decnum.fixed_exact.normalized (ExactDecimalRef FixedExactDecimal)

private theorem operand_correct (contracts : Contracts) (input : FixedExactDecimal) :
    ∃ r, operand input = .ok r ∧
      r.coefficient.val.length ≤ 4 ∧
      (r.coefficient.val.length = 0 ↔ wordsValue r.coefficient.val = 0) ∧
      wordsValue r.coefficient.val = coefficientValue input.coefficient ∧
      r.exponent = input.exponent ∧ r.negative = input.negative := by
  let words := input.coefficient.to_slice
  have hWords : words.val = input.coefficient.val := by simp [words, Array.to_slice]
  obtain ⟨used, hUsed, hBound, hValue, hZero⟩ :=
    integer_words_correct contracts words
      (by rw [hWords, input.coefficient.property]; decide)
      (by rw [hWords, input.coefficient.property]; decide)
  obtain ⟨active, hIndex, hPrefix, _⟩ := result_witness
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨used⟩ words (by simpa only [Slice.length] using hBound))
  rw [List.slice_zero_j] at hPrefix
  have hWidth : active.val.length = used.val := by
    rw [hPrefix, List.length_take, Nat.min_eq_left hBound]
  have hValue' : wordsValue active.val = coefficientValue input.coefficient := by
    rw [hPrefix, hValue, hWords]
    rfl
  refine ⟨⟨active, input.exponent, input.negative⟩, ?_, ?_, ?_, hValue', rfl, rfl⟩
  · unfold operand ExactDecimalRef.from_wide ExactDecimalRef.from_words
    simp only [lift, Std.bind_ok, core.slice.index.Slice.index]
    rw [hUsed, Std.bind_ok, hIndex, Std.bind_ok]
  · rw [hWidth]
    rw [hWords, input.coefficient.property] at hBound
    exact hBound
  · rw [hWidth, hPrefix, hValue]
    exact hZero

end Feelite.DecimalQuantizationProof

open Aeneas Aeneas.Std
open Feelite.DecimalQuantizationProof Feelite.DecimalQuantizationSpec Feelite.DecimalQuantizationPremises

theorem quantizeFixed_holds : Feelite.DecimalQuantizationFinalStatementTypes.quantizeFixed := by
  intro contracts input target mode _
  obtain ⟨r, hOperand, hWidth, hZero, hValue, hExponent, hNegative⟩ :=
    operand_correct contracts input
  obtain ⟨stored, hRun, hResult⟩ := quantize_ref_correct contracts r target mode hWidth hZero
  exact ⟨stored, by simpa only [run, hOperand, Std.bind_ok] using hRun, by
    simpa only [OutputHasRequiredValue, hValue, hExponent, hNegative] using hResult⟩

#check quantizeFixed_holds
set_option pp.fullNames true in
#print axioms quantizeFixed_holds

namespace Feelite.DecimalQuantizationMapOrDischarged
open Aeneas Aeneas.Std

open Feelite.DecimalQuantizationPremises feelite_decnum

structure RemainingPremises : Prop where
  rPositionHolds : RPositionPremise extractedRPosition
  divWordHolds : DivWordPremise div_word.div_word_in_place
  fromU32Holds : FromU32Premise I64.Insts.CoreConvertFromU32.from
  discard64 : DiscardPremise (fun c : U64 => c.val)
    U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard
  discard128 : DiscardPremise (fun c : U128 => c.val)
    U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard
  addOne64 : AddOnePremise (fun c : U64 => c.val) radix
    U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
  addOne128 : AddOnePremise (fun c : U128 => c.val) (radix ^ 2)
    U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
  addOne256 : AddOnePremise (fun c : Uint256 => wordsValue c.val) (radix ^ 4)
    Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one
  stripPadding64 : StripPaddingPremise (fun c : U64 => c.val) 19
    U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  stripPadding128 : StripPaddingPremise (fun c : U128 => c.val) 38
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  stripPadding256 : StripPaddingPremise (fun c : Uint256 => wordsValue c.val) 77
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding

theorem mapOrHolds : MapOrPremise extractedMapOr :=
  ⟨rfl, fun _ _ => rfl⟩

theorem complete (p : RemainingPremises) : Contracts :=
  { mapOrHolds := mapOrHolds
    rPositionHolds := p.rPositionHolds
    divWordHolds := p.divWordHolds
    fromU32Holds := p.fromU32Holds
    discard64 := p.discard64
    discard128 := p.discard128
    addOne64 := p.addOne64
    addOne128 := p.addOne128
    addOne256 := p.addOne256
    stripPadding64 := p.stripPadding64
    stripPadding128 := p.stripPadding128
    stripPadding256 := p.stripPadding256
  }

theorem remaining_iff_contracts : RemainingPremises ↔ Contracts :=
  ⟨complete, fun c =>
    ⟨c.rPositionHolds,
      c.divWordHolds,
      c.fromU32Holds,
      c.discard64,
      c.discard128,
      c.addOne64,
      c.addOne128,
      c.addOne256,
      c.stripPadding64,
      c.stripPadding128,
      c.stripPadding256⟩⟩

theorem quantizeFixed (p : RemainingPremises) :
    Feelite.DecimalQuantizationSpec.Target Feelite.DecimalQuantizationSpec.run :=
  quantizeFixed_holds (complete p)

#print axioms quantizeFixed

#print axioms mapOrHolds

end Feelite.DecimalQuantizationMapOrDischarged
