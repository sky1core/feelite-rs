import NumberStorageSpec
import PublicClassificationPremises

namespace Feelite.PublicClassificationFinalStatementTypes

open Aeneas.Std RestatementView
open PublicClassificationPremises (Contracts)
open PublicClassificationSpec (FixedExactDecimal ClassifyNumberTarget FromExactTarget coefficientValue valueOf allowedResult)
open feelite.number (Number)

def classifyNumber : Prop :=
  Contracts → ClassifyNumberTarget feelite.number.decimal_text.classify_number

def fromExact : Prop :=
  Contracts → PublicClassificationSpec.I64ToI32Contract →
  ∀ slots input, ValidSlots slots → (¬ SelectsNarrow input → StoreValue) →
    Run (NumberStorageSpec.ReturnsAt slots input) (Number.from_exact slots input)
      (fun (output, out) => ValidSlots out ∧
        ∃ classification, output = encode (input, classification) ∧
          valueOf (stored output).1 = valueOf input ∧
          allowedResult (coefficientValue input.coefficient) input.exponent.val classification)

end Feelite.PublicClassificationFinalStatementTypes
