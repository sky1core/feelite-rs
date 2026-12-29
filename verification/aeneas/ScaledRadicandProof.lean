import ScaledRadicandCut
import ScaledRadicandDivision
import ScaledRadicandDigits
import ScaledRadicandScale
import ScaledRadicandLayout
import ScaledRadicandDomain
import ScaledRadicandJoin

namespace Feelite.ScaledRadicand

open ScaledRadicandSpec

theorem preparation : PreparationStatement := prepare cut division digits scale

theorem preparation_with_division : PreparationWithDivisionStatement := by
  intro contracts s d i j k h positive down up space
  obtain ⟨input, t, b, a, sticky, result⟩ := preparation contracts s d i j k h positive down up space
  exact ⟨input, t, b, a, sticky, result, prepared_steps result⟩

theorem statement : Statement := composed preparation layout domain

#print axioms feelite_decnum.payload.integer_words
#print axioms feelite_decnum.decimal_discard.discard
#print axioms feelite_decnum.fixed_division.mean_quotient.decimal_digit_words
#print axioms feelite_decnum.fixed_division.mean_quotient.append_stream_digit
#print axioms satisfiable
#print axioms cut
#print axioms division
#print axioms division_positive
#print axioms prepared_steps
#print axioms digits
#print axioms scale
#print axioms layout
#print axioms domain
#print axioms preparation
#print axioms preparation_with_division
#print axioms statement

end Feelite.ScaledRadicand
