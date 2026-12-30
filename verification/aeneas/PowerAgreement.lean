import PowerReciprocal
import PowerDigitWrite
import PowerLoop
import PowerPreparation
import RoundedPowerCoreOrder
import CoreByteSearch
import CoreWriter
import PowerDigitsByteSearch
import RoundedPowerComposition

namespace Feelite.PowerAgreement

open Aeneas Aeneas.Std
open RoundedPowerExtracted (Widen StageTarget)

open feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (any)

variable (scan : PublicClassificationPremises.AnyPremise any)
    (stageStd : RoundedPowerStageBoundProof.CoreContracts)
    (digitsRPosition : SliceSearch.LastIndex PowerDigitsByteSearch.find)
    (digitsMapOr : PowerDigitsByteSearch.MapOr)
    (writerRPosition : CoreWriter.Search)
    (padding : (∀ count : U32, count.val ≤ 77 →
      ∃ increment, PowerStage.feelite_decnum.I64.Insts.CoreConvertFromU32.from count = .ok increment ∧
        increment.val = (count.val : Int)) ∧ RoundedPowerStagePadding.KernelContracts)
    (scale : RoundedPowerStageScale.ScaleContracts) (first : RoundedPowerStageOrder.FirstMutEmpty)
    (stageCmp : IteratorOrder.IteratorCmpPremise
      @PowerStage.feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (stageOrd : IteratorOrder.ReferenceOrdAt @PowerStage.feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp
      core.cmp.OrdU64)
    (divisionCmp : IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (mul : QuantumPrimitiveContracts.CarryMulAdd)
    (carry : RadixCombineChecked.CarryWord feelite_decnum.core.num.U64.carrying_add)
    (borrow : RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub)
    (orderingCopyWithin : RoundedPowerCoreOrder.Calls) (widen : Widen)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff)

include scan stageStd digitsRPosition digitsMapOr writerRPosition padding scale first stageCmp
  stageOrd divisionCmp mul carry borrow orderingCopyWithin widen gap

omit gap in
theorem premises :
    RoundedPowerComposition.Premises := by
  have std := PowerDigitsByteSearch.standard digitsRPosition digitsMapOr
  have divide := WordDivisionModel.powerWriter_of_correspondence WordDivisionTraversal.agrees
  have result := RoundedPowerWriterModel.correspondence_writer_result (CoreWriter.standard writerRPosition) divide
    BlockWriter.provider
  have paddingContracts : RoundedPowerComposition.PaddingContracts := ⟨padding.1, padding.2⟩
  exact ⟨PowerReciprocal.control scan, PowerDigitWrite.construct std stageStd.len result,
    BlockWriter.provider, WordDivisionTraversal.agrees, std,
    CoreWriter.standard writerRPosition, paddingContracts, scale,
    first, RoundedPowerStageOrder.iteratorLex stageCmp stageOrd, WordIterLex.premise divisionCmp, mul, carry,
    borrow, RoundedPowerCoreOrder.order orderingCopyWithin divisionCmp, widen⟩

theorem stage : StageTarget :=
  RoundedPowerComposition.stage
    (premises scan stageStd digitsRPosition digitsMapOr writerRPosition padding
      scale first stageCmp stageOrd divisionCmp mul carry borrow orderingCopyWithin widen) gap

open PowerDiagnostics (Text)
open PowerAccountSpend (OptionResult)

def Arm : Prop := PowerBinary.BinaryTarget

theorem binary (classification : DecimalClassificationProved.Calls ∧ PublicClassificationSpec.I64ToI32Contract)
    (text : Text) (opt : OptionResult)
    (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : BoundaryCallerPremises.ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (std : RoundedPowerDriver.CoreUnits)
    (coreRPosition : SliceSearch.LastIndex CoreByteSearch.find) : Arm := by
  exact PowerBinary.correct text opt integers exponents lib
    (premises scan stageStd digitsRPosition digitsMapOr writerRPosition padding scale first stageCmp
      stageOrd divisionCmp mul carry borrow orderingCopyWithin widen)
    gap std ⟨PowerPreparation.classification_contracts classification.1, classification.2⟩
    stageStd (CoreByteSearch.premise coreRPosition)

theorem binaryFromWords
    (classification : DecimalClassificationProved.Calls ∧ PublicClassificationSpec.I64ToI32Contract)
    (text : Text) (opt : OptionResult) (c : PowerPreparation.Calls)
    (std : RoundedPowerDriver.CoreUnits)
    (coreRPosition : SliceSearch.LastIndex CoreByteSearch.find) :
    Arm :=
  binary scan stageStd digitsRPosition digitsMapOr writerRPosition padding scale first stageCmp stageOrd divisionCmp
    mul carry borrow orderingCopyWithin widen gap
    classification text opt (PowerPreparation.integer c) c.exponents c.library std coreRPosition

end Feelite.PowerAgreement

#print axioms Feelite.PowerAgreement.premises
#print axioms Feelite.PowerAgreement.stage
#print axioms Feelite.PowerAgreement.binary
#print axioms Feelite.PowerAgreement.binaryFromWords
