import RoundedPowerExtractedProof
import RoundedPowerStageCallees
import WordDivisionPowerWriterContract
import WordIterLex
import EqualWidthFromWords

namespace Feelite.RoundedPowerComposition

open Aeneas Aeneas.Std
open DivisionCorePremises (capacity wordsValue radix)
open RoundedPowerExtracted

theorem addition (carry : RadixCombineChecked.CarryWord feelite_decnum.core.num.U64.carrying_add)
    (borrow : RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub) :
    QuantumPrimitiveContracts.CombineAddPremise feelite_decnum.radix_carry.combine_equal_width.byOp := by
  intro a b ha hb
  obtain ⟨flag, out, call, len, total⟩ :=
    (EqualWidthFromWords.combineFromWords carry borrow a b (ha.trans hb.symm)).1
  have width := len.trans ha
  have small := DivisionCorePremises.wordsValue_lt out.val
  rw [width, show radix ^ 4 = capacity by decide] at small
  rw [ha, show radix ^ 4 = capacity by decide] at total
  refine ⟨flag, out, call, width, ?_⟩
  rw [← total]
  cases flag
  · simp [Nat.mod_eq_of_lt small, not_le.mpr small]
  · simp [Nat.mod_eq_of_lt small]

structure PaddingContracts : Prop where
  fromU32Holds : ∀ count : U32, count.val ≤ 77 →
    ∃ increment, PowerStage.feelite_decnum.I64.Insts.CoreConvertFromU32.from count = .ok increment ∧
      increment.val = (count.val : Int)
  kernel : RoundedPowerStagePadding.KernelContracts

structure Premises : Prop where
  control : Control
  fromWords : ∀ (storage : Slice U8) (words : Array U64 4#usize) (exp : I64),
    0 < limbs words.val → 78 ≤ storage.val.length →
    PowerStage.feelite_decnum.rounded_power.Bound.from_nonzero_words storage words exp =
      RoundedPowerFromWords.fromWordsModel storage words exp
  writer : RoundedPowerWriterModel.ProviderCorrespondence
  divideWriter : WordDivisionModel.Corresponds PowerWriter.feelite_decnum.div_word.div_word_in_place
  digits : RoundedPowerFromWords.StdContracts
  trim : RoundedPowerWriterTrim.StdContracts
  padding : PaddingContracts
  scale : RoundedPowerStageScale.ScaleContracts
  first : RoundedPowerStageOrder.FirstMutEmpty
  lex : RoundedPowerStageOrder.IteratorLex
  compare : WordIterLex.IterLexPremise
  multiply : QuantumPrimitiveContracts.CarryMulAdd
  carry : RadixCombineChecked.CarryWord feelite_decnum.core.num.U64.carrying_add
  borrow : RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub
  order : CoreOrder
  widen : Widen

theorem contracts (p : Premises)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) :
    Contracts := by
  have padding : RoundedPowerStagePadding.StdContracts :=
    ⟨gap Aeneas.Std.core.num.I64.MAX, p.padding.fromU32Holds, p.padding.kernel⟩
  refine ⟨?_, p.control.multiply, p.control.quantize, p.control.reciprocal, p.control.convert,
    RoundedPowerStageCallees.scale_contract p.scale,
    RoundedPowerStageCallees.order_contract p.lex p.scale.mul p.first p.padding.kernel gap,
    RoundedPowerStageCallees.padding_contract padding⟩
  intro storage words exp pos len
  rw [p.fromWords storage words exp pos len]
  exact WordDivisionModel.from_words_model_of_correspondences p.digits p.trim
    p.divideWriter p.writer storage words exp pos len

theorem stage (p : Premises)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) : StageTarget :=
  stage_target (contracts p gap) p.order
    ⟨p.multiply, addition p.carry p.borrow, WordIterLex.iter_cmp_of_lex p.compare⟩ p.widen

#print axioms stage

end Feelite.RoundedPowerComposition
