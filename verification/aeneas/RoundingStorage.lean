import DecimalQuantize
import CoreQuantizeWords
import ExactCombineBody
import PowerDiagnostics

namespace Feelite.RoundingStorage

open Aeneas Aeneas.Std
open feelite.Feelite
open RadixCombineChecked (CarryWord BorrowWord)
open BoundarySpec (Holds Number RoundsTo Span)
open RestatementView (IsNarrow Run SelectsNarrow StoreValue ValidSlots WideReads stored toFixed)
open BoundaryCallerPremises (OkOrElsePremise)
open private required required_rounds kernel_rounds stored_round rejected_round from DecimalQuantize

theorem combine :
    DecimalQuantizationPremises.AddOnePremise (fun c : U64 => c.val) DecimalQuantizationPremises.radix
      feelite.U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one ∧
    DecimalQuantizationPremises.AddOnePremise (fun c : U128 => c.val) (DecimalQuantizationPremises.radix ^ 2)
      feelite.U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one ∧
    DecimalQuantizationPremises.AddOnePremise
      (fun c : feelite.feelite_decnum.Uint256 => DecimalQuantizationPremises.wordsValue c.val) (DecimalQuantizationPremises.radix ^ 4)
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one :=
  ⟨QuantizeExtractedWordProof.addOne64, QuantizeExtractedWordProof.addOne128,
    QuantizeExtractedWordProof.addOne256⟩

def Statement : Prop :=
  PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
  ∀ (slots : feelite.number.WideSlots) (span : Span) (operation : Str)
    (mode : BoundarySpec.RoundingMode) (input : Number) (target : I64),
    -6176 ≤ target.val → target.val ≤ 6111 → (IsNarrow input ∨ WideReads) →
    let run := feelite.eval.builtin_scalar.round slots span operation mode input target
    ∃ q, RoundsTo mode ((10 : ℚ) ^ target.val) (RestatementView.value (stored input).1) q ∧
      (OkOrElsePremise @feelite.core.option.Option.ok_or_else →
        (DecimalStorage.Fits 76 q →
          ∃ d, DecimalQuantize.roundKernel input target mode = .ok d ∧
            (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
              Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d) run
                (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok n ∧ Holds (stored n) q))) ∧
        (¬ DecimalStorage.Fits 76 q → PowerDiagnostics.Text →
          run = .ok (.Err (PowerDiagnostics.overflow span operation), slots)))

theorem round : Statement := by
  intro storage slots span operation mode input target _ _ reads
  have quantize := CoreQuantizeWords.contracts storage.classification.widen storage.classification
  obtain ⟨d, kernel, value, same⟩ := kernel_rounds quantize slots span operation mode input target reads
  refine ⟨required input target mode, ?_, fun option => ⟨?_, ?_⟩⟩
  · rw [BoundaryFinalStatementTypes.storage_value_eq]
    exact required_rounds input target mode
  · intro fit
    refine ⟨d, kernel, fun valid content => ?_⟩
    have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
      DecimalClassificationProved.storageContracts storage
    have checked := stored_round option contracts slots span operation mode input target d kernel same
      (value.symm ▸ fit) valid (fun other run => by
        have equal := Result.ok_injective (kernel.symm.trans run)
        subst other
        exact content)
    rw [value] at checked
    refine ⟨?_, ?_⟩
    · rintro ⟨out, next⟩ returned
      obtain ⟨n, eq, holds, validNext⟩ := checked.1 (out, next) returned
      exact ⟨validNext, n, eq, holds⟩
    · intro returns
      apply checked.2
      intro other run
      have equal := Result.ok_injective (kernel.symm.trans run)
      subst other
      exact returns.elim Or.inl id
  · intro outside text
    have reject : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False :=
      ⟨storage.classification.contracts, False.elim, storage.branch, storage.fromResidual⟩
    rw [rejected_round option reject slots span operation mode input target d same (value.symm ▸ outside)]
    simp only [PowerDiagnostics.range_error text, BoundarySpec.failed, Std.bind_ok, pure_tc_eq]

end Feelite.RoundingStorage

#print axioms Feelite.RoundingStorage.combine
#print axioms Feelite.RoundingStorage.round
