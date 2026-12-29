import RoundedPowerWriterCore
import RoundedPowerFromWordsProof

namespace Feelite.RoundedPowerWriterModel
open Aeneas.Std
open Feelite.RoundedPowerExtracted (Denotes limbs)

noncomputable section

theorem from_words_model_of_provider
    (std : Feelite.RoundedPowerFromWords.StdContracts)
    (trim : Feelite.RoundedPowerWriterTrim.StdContracts) (divide : DivisionPremise)
    (provider : ProviderCorrespondence) :
    ∀ (storage : Slice U8) (words : Array U64 4#usize) (exp : I64),
    0 < limbs words.val → 78 ≤ storage.val.length →
    ∃ out back e, Feelite.RoundedPowerFromWords.fromWordsModel storage words exp = .ok (out, back) ∧
      Denotes out e ∧ out.digits.val.length = storage.val.length ∧ out.len.val ≤ 78 ∧
      e.value = Feelite.RoundedPowerArithmetic.endpointValue (limbs words.val) exp.val ∧
      e.coefficient ≤ limbs words.val ∧
      exp.val ≤ e.exponent ∧ e.exponent ≤ exp.val + 78 ∧ ¬ 10 ∣ e.coefficient :=
  Feelite.RoundedPowerFromWords.from_words_model std
    (correspondence_writer_result trim divide provider)


#print axioms from_words_model_of_provider

end

end Feelite.RoundedPowerWriterModel
