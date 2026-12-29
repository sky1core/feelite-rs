import RoundedPowerExtractedSpec
import TrailingZeroPadding
import NormalizeTrimLink
import WordOperationModels
import NormalizeWordDivision
import WordDivisionTraversal

namespace Feelite.RoundedPowerStagePadding

open Aeneas Aeneas.Std Result
open Feelite.DecimalNormalization
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

abbrev Decimal := FixedExactDecimal

open Feelite.RoundedPowerExtracted (fixedValue)

set_option linter.concreteInstances false

private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

abbrev AbsDiffFn := I64 → I64 → Result U64
abbrev FromU32Fn := U32 → Result I64

structure KernelContractsFor (ext : DecimalNormalizeExtract.ExternalFunctions) : Prop where
  zeros : @TrailingZerosContract ext
  widen : @U32ToI128Contract ext
  search : @RPositionContractFor ext 4
  mapOr : @LocalMapOrContractFor ext 4

structure StdContractsFor (absDiff : AbsDiffFn) (fromU32 : FromU32Fn)
    (ext : DecimalNormalizeExtract.ExternalFunctions) : Prop where
  absDiffHolds : ∀ e,
    ∃ gap, absDiff core.num.I64.MAX e = .ok gap ∧
      gap.val = (core.num.I64.MAX.val - e.val).natAbs
  fromU32Holds : ∀ count, count.val ≤ 77 →
    ∃ increment, fromU32 count = .ok increment ∧ increment.val = (count.val : Int)
  kernel : KernelContractsFor ext

private def absDiffModel : AbsDiffFn := fun a b =>
  .ok (U64.ofNatCore (a.val - b.val).natAbs (by
    have ha := a.hBounds
    have hb := b.hBounds
    change -9223372036854775808 ≤ a.val ∧ a.val < 9223372036854775808 at ha
    change -9223372036854775808 ≤ b.val ∧ b.val < 9223372036854775808 at hb
    change (a.val - b.val).natAbs < 18446744073709551616
    omega))

private def fromU32Model : FromU32Fn := fun count =>
  .ok (I64.ofIntCore count.val (by
    have hc := U32.lt_succ_max count
    change count.val < 4294967296 at hc
    change (-9223372036854775808 : Int) ≤ (count.val : Int) ∧
      (count.val : Int) < 9223372036854775808
    omega))

private noncomputable def sliceSearchModel {T P A B : Type}
    (cb : core.ops.function.FnMut P A Bool)
    (_ : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) A)
    (_ : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) B)
    (it : core.slice.iter.Iter T) (state : P) : Result (Option Usize × core.slice.iter.Iter T) := by
  classical
  exact if h : A = T then SliceSearch.model (h ▸ cb) it.slice.val.length it state
    else .fail .assertionFailure

@[instance_reducible] private noncomputable def standardModel : DecimalNormalizeExtract.ExternalFunctions where
  fromU32 := fun x => .ok (I128.ofIntCore x.val (by scalar_tac))
  toI64 := fun _ => .fail .panic
  toU64 := fun _ => .fail .panic
  iteratorRPosition := fun _ _ _ _ _ _ => .fail .panic
  carryingMulAdd := fun _ _ _ _ => .fail .panic
  trailingZeros := fun w => .ok (trailingModel w)
  mapOr := fun cb o defaultValue state =>
    match o with
    | none => .ok defaultValue
    | some x => cb.call_once state x
  sliceRPosition := @sliceSearchModel
  firstMut := fun _ => .fail .panic
  vecAsMutSlice := fun _ v => .ok (alloc.vec.Vec.deref_mut v)
  divideSeparate := PowerStage.feelite_decnum.div_word.div_word
  divideInPlace := PowerStage.feelite_decnum.div_word.div_word_in_place

@[instance_reducible] private noncomputable def primitives : DecimalNormalizeExtract.ExternalFunctions :=
  { standardModel with
    fromU32 := PowerStage.feelite_decnum.I128.Insts.CoreConvertFromU32.from
    trailingZeros := PowerStage.feelite_decnum.core.num.U64.trailing_zeros
    mapOr := @PowerStage.feelite_decnum.core.option.Option.map_or
    sliceRPosition :=
      @PowerStage.feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition }

abbrev KernelContracts := KernelContractsFor primitives

abbrev StdContracts := StdContractsFor PowerStage.feelite_decnum.core.num.I64.abs_diff
  PowerStage.feelite_decnum.I64.Insts.CoreConvertFromU32.from primitives

theorem standardPremisesSatisfiable : ∃ f g ext, StdContractsFor f g ext := by
  refine ⟨absDiffModel, fromU32Model, standardModel,
    ⟨fun _ => ⟨_, rfl, U64.ofNatCore_val_eq _⟩, fun _ _ => ⟨_, rfl, I64.ofInt_val_eq _⟩,
      ⟨fun w => ⟨_, rfl, trailing_correct w⟩,
        fun _ => ⟨_, rfl, I128.ofInt_val_eq _⟩, ?_, ⟨rfl, fun _ _ => rfl⟩⟩⟩⟩
  intro it _ _ index rest run
  refine ⟨rest, Eq.trans ?_ run⟩
  change sliceSearchModel _ _ _ it () = _
  unfold sliceSearchModel
  rw [dite_eq_left rfl]
  exact SliceSearch.model_nonzero _ (fun _ => rfl) _ _

private theorem kernelSame (w s : Slice U64) (limit : I128) :
    @DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros primitives w s limit =
    PowerStage.feelite_decnum.decimal_factors.strip_decimal_trailing_zeros w s limit := by
  unfold DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros
    PowerStage.feelite_decnum.decimal_factors.strip_decimal_trailing_zeros
    DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros_loop
    PowerStage.feelite_decnum.decimal_factors.strip_decimal_trailing_zeros_loop
    DecimalNormalizeExtract.decimal_factors.strip_decimal_trailing_zeros_loop.body
    PowerStage.feelite_decnum.decimal_factors.strip_decimal_trailing_zeros_loop.body
    DecimalNormalizeExtract.decimal_limb.small_power10 PowerStage.feelite_decnum.decimal_limb.small_power10
    DecimalNormalizeExtract.decimal_limb.WORD_POWERS10
    PowerStage.feelite_decnum.decimal_limb.WORD_POWERS10
  with_unfolding_all rfl

theorem padding (std : KernelContracts) :
    DecimalPadding.RemovesZeros DivisionSpec.coefficientValue
      PowerStage.feelite_decnum.decimal_factors.Uint256.remove_decimal_padding := by
  let : DecimalNormalizeExtract.ExternalFunctions := primitives
  have contracts : OuterContractsFor 4 :=
    ⟨std.zeros, std.widen, WordDivisionModel.separate_of_traversal 4 rfl,
      WordDivisionModel.normalizationWidth_of_correspondence 4 WordDivisionTraversal.agrees,
      trim_contract_of_search std.search std.mapOr⟩
  have same (a : Uint256) (limit : U64) :
      @DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding primitives a limit =
      PowerStage.feelite_decnum.decimal_factors.Uint256.remove_decimal_padding a limit := by
    unfold DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding
      PowerStage.feelite_decnum.decimal_factors.Uint256.remove_decimal_padding
    simp only [kernelSame]
    with_unfolding_all rfl
  intro a limit
  rw [← same]
  exact @TrailingZeros.remove_decimal_padding_correct primitives 4 le_rfl contracts a limit

private theorem withoutPadding
    (std : StdContracts) (d : Decimal) :
    ∃ n, FixedExactDecimal.without_padding d = .ok n ∧ fixedValue n.coefficient n.exponent = fixedValue d.coefficient d.exponent := by
  unfold FixedExactDecimal.without_padding
  obtain ⟨gap, hg, hgap⟩ := std.absDiffHolds d.exponent
  obtain ⟨q, count, hr, hcount_gap, hcount, hvalue, _, _⟩ := padding std.kernel d.coefficient gap
  obtain ⟨increment, hi, hiv⟩ := std.fromU32Holds count hcount
  have he := d.exponent.hBounds
  change -9223372036854775808 ≤ d.exponent.val ∧
    d.exponent.val < 9223372036854775808 at he
  have hm : core.num.I64.MAX.val = 9223372036854775807 := by decide
  have hupper : d.exponent.val + increment.val ≤ core.num.I64.MAX.val := by omega
  obtain ⟨exponent, hadd, hexp⟩ := checked
    (I64.add_spec (x := d.exponent) (y := increment) (by scalar_tac) (by scalar_tac))
  rw [hg, Std.bind_ok, hr, Std.bind_ok]
  change ∃ n, Std.bind (I64.Insts.CoreConvertFromU32.from count)
    (fun delta => Std.bind (d.exponent + delta)
      (fun next => .ok ({ d with coefficient := q, exponent := next } : Decimal))) = .ok n ∧ _
  rw [hi, Std.bind_ok, hadd, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hshift : exponent.val = d.exponent.val + (count.val : Int) := hexp.trans (by rw [hiv])
  change RoundedPowerArithmetic.endpointValue (DivisionSpec.coefficientValue q) exponent.val =
    RoundedPowerArithmetic.endpointValue (DivisionSpec.coefficientValue d.coefficient) d.exponent.val
  rw [hshift, RoundedPowerArithmetic.endpointValue_shift, ← hvalue]

theorem padding_contract
    (std : StdContracts) :
    ∀ (c : Uint256) (x : I64),
    ∃ n, fixed_exact.normalized.FixedExactDecimal.without_padding
        { coefficient := c, exponent := x, negative := false } = .ok n ∧
      fixedValue n.coefficient n.exponent = fixedValue c x := by
  intro c x
  exact withoutPadding std ⟨c, x, false⟩

#print axioms standardPremisesSatisfiable
#print axioms padding
#print axioms padding_contract

end Feelite.RoundedPowerStagePadding
