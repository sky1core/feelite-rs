import RoundedPowerStageScale
import RoundedPowerStageOrder
import RoundedPowerStagePadding

namespace Feelite.RoundedPowerStageCallees

open Aeneas Aeneas.Std Result
open PowerStage.feelite_decnum
open Feelite.RoundedPowerExtracted (fixedValue limbs)

theorem scale_contract (h : RoundedPowerStageScale.ScaleContracts) : ∀ (words : Slice U64) (k : U64),
    words.val = [1#u64, 0#u64, 0#u64, 0#u64] → k.val ≤ 76 →
    ∃ r out, decimal_limb.scale_words words 1#usize k = .ok (r, out) ∧
      out.val.length = 4 ∧ limbs out.val = 10 ^ k.val :=
  RoundedPowerStageScale.scale_contract h

open private primitives from RoundedPowerStagePadding

theorem order_contract (cmp : RoundedPowerStageOrder.IteratorLex)
    (mul : RoundedPowerStageOrder.ScaleMul) (first : RoundedPowerStageOrder.FirstMutEmpty)
    (padding : RoundedPowerStagePadding.KernelContracts)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) :
    ∀ (a : Uint256) (ea : I64) (b : Uint256) (eb : I64),
    ∃ i, fixed_compare.fixed_parts_order (a, ea, false) (b, eb, false) = .ok i ∧
      (i = 0#i8 ↔ fixedValue a ea = fixedValue b eb) := by
  apply RoundedPowerStageOrder.order_contract_from_sign
  intro a ea b eb
  have trim : RoundedPowerStageOrder.OperandTrim := by
    intro words width
    have actual := @DecimalNormalization.trim_contract_of_search primitives 4
      padding.search padding.mapOr words (le_of_eq width)
    with_unfolding_all exact actual
  simpa [RoundedPowerStageOrder.signedAt] using
    RoundedPowerStageOrder.fixed_parts_order_with_trim ⟨mul, first, cmp, gap⟩
      trim a ea false b eb false

theorem padding_contract
    (std : RoundedPowerStagePadding.StdContracts) : ∀ (c : Uint256) (x : I64),
    ∃ n, fixed_exact.normalized.FixedExactDecimal.without_padding
        { coefficient := c, exponent := x, negative := false } = .ok n ∧
      fixedValue n.coefficient n.exponent = fixedValue c x :=
  RoundedPowerStagePadding.padding_contract std

set_option pp.fullNames true
#print axioms scale_contract
#print axioms order_contract
#print axioms padding_contract

end Feelite.RoundedPowerStageCallees
