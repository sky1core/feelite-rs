import WordDivisionModel
import RoundedPowerWriterModel

namespace Feelite.WordDivisionModel
open Aeneas Aeneas.Std

theorem powerWriter_of_correspondence {f : DivWordFn} (h : Corresponds f) :
    RoundedPowerWriterModel.BlockDivision f := by
  intro words _ _
  exact euclidean_of_correspondence h words
    PowerWriter.feelite_decnum.decimal_limb.Uint256.split_decimal_blocks.BASE (by decide +kernel)

open RoundedPowerExtracted (Denotes limbs)

theorem from_words_model_of_correspondences
    (std : RoundedPowerFromWords.StdContracts)
    (trim : RoundedPowerWriterTrim.StdContracts)
    (divide : Corresponds PowerWriter.feelite_decnum.div_word.div_word_in_place)
    (provider : RoundedPowerWriterModel.ProviderCorrespondence) :
    ∀ (storage : Slice U8) (words : Array U64 4#usize) (exp : I64),
    0 < limbs words.val → 78 ≤ storage.val.length →
    ∃ out back e, RoundedPowerFromWords.fromWordsModel storage words exp = .ok (out, back) ∧
      Denotes out e ∧ out.digits.val.length = storage.val.length ∧ out.len.val ≤ 78 ∧
      e.value = RoundedPowerArithmetic.endpointValue (limbs words.val) exp.val ∧
      e.coefficient ≤ limbs words.val ∧
      exp.val ≤ e.exponent ∧ e.exponent ≤ exp.val + 78 ∧ ¬ 10 ∣ e.coefficient :=
  RoundedPowerWriterModel.from_words_model_of_provider std trim
    (powerWriter_of_correspondence divide) provider

#print axioms from_words_model_of_correspondences

#print axioms powerWriter_of_correspondence

end Feelite.WordDivisionModel
