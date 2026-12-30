import PublicClassificationWriter
import RoundedPowerDigitWriter

namespace Feelite.CoefficientWriterAgreement

open PublicClassificationPremises PublicClassificationSpec

private theorem core_split {n top : Nat} {blocks : List Nat}
    (h : RoundedPowerDigitWriter.Split n blocks top) : PublicClassificationWriter.Split n blocks top := by
  induction h with
  | done top => exact .done top
  | step large division remainder _ ih => exact .step large division remainder ih

private theorem power_split {n top : Nat} {blocks : List Nat}
    (h : PublicClassificationWriter.Split n blocks top) : RoundedPowerDigitWriter.Split n blocks top := by
  induction h with
  | done top => exact .done top
  | step large division remainder _ ih => exact .step large division remainder ih

theorem writer_iff (f : CoefficientDigitsFn) :
    RoundedPowerDigitWriter.WriterResult f ↔ CoefficientDigitsPremise f := by
  constructor
  · intro h
    apply PublicClassificationWriter.writer_digits
    intro c b
    obtain ⟨i, u, blocks, top, run, s, hi, hp, hb⟩ := h c b
    change RoundedPowerDigitWriter.Split (coefficientValue c) blocks top at s
    have t := core_split s
    have digits := (RoundedPowerDigitWriter.split_digits s).trans (PublicClassificationWriter.split_digits t).symm
    rw [digits] at hi hb
    exact ⟨i, u, blocks, top, run, t, hi, hp, hb⟩
  · intro h c b
    obtain ⟨i, u, blocks, top, run, s, hi, hp, hb⟩ := (PublicClassificationWriter.writer_iff f).mpr h c b
    have t := power_split s
    have digits := (PublicClassificationWriter.split_digits s).trans (RoundedPowerDigitWriter.split_digits t).symm
    rw [digits] at hi hb
    exact ⟨i, u, blocks, top, run, t, hi, hp, hb⟩

theorem writer_eq {f g : CoefficientDigitsFn}
    (a : CoefficientDigitsPremise f) (b : RoundedPowerDigitWriter.WriterResult g) :
    f = g :=
  PublicClassificationWriter.unique a ((writer_iff g).mp b)

end Feelite.CoefficientWriterAgreement

#print axioms Feelite.PublicClassificationWriter.writer_iff
#print axioms Feelite.PublicClassificationWriter.unique
#print axioms Feelite.PublicClassificationWriter.contract_iff
#print axioms Feelite.CoefficientWriterAgreement.writer_iff
#print axioms Feelite.CoefficientWriterAgreement.writer_eq
