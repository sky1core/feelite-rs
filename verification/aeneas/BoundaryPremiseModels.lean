import CoreWorld.ExactDecimalArithmeticPremises
import CoreWorld.DivisionNormalize
import CoreWorld.DecimalQuantizationPremises
import CoreWorld.DecimalModuloPremises
import CoreWorld.IntegerProjectionPremises
import NumberPadding
import CoreWorld.LimbDigitCount
import Batteries.Tactic.OpenPrivate
import PublicClassificationPremises
import BoundaryCallerPremises
import BoundaryPowerPremises
import StoragePremiseWitness

/-!
Joint satisfiability of the premise sets that one boundary theorem assumes together.

The kernel proofs were stated against separate models, where each premise set constrains its
own body-less functions. In the Core model several sets constrain the same function. For each
combination a boundary theorem assumes, this file states the combined contracts over shared
function variables, shows that the assumed `Contracts` are an instance with the shared
variables at the functions of the Core model, and proves the combined contracts satisfiable.
-/

namespace Feelite.BoundaryPremiseModels

open Aeneas Aeneas.Std
open feelite.Feelite

/-! ## Exact arithmetic and division (`fixed_stored_operation`, `fixed_division`, `arithmetic`) -/

def OperatorContractsFor (d : feelite.Feelite.DivisionCorePremises.Dependencies) (unsignedAbs : ExactDecimalArithmeticPremises.UnsignedAbsFn)
    (firstMut : ExactDecimalArithmeticPremises.FirstMutFn) (mulActive : ExactDecimalArithmeticPremises.MulActiveFn)
    (normalizeWide : ExactDecimalArithmeticPremises.NormalizeFn ExactDecimalArithmeticPremises.WideNormalization)
    (digits : PublicClassificationPremises.DigitCountFn) (trailingZeros : PublicClassificationPremises.TrailingZerosFn)
    (widening : PublicClassificationPremises.WideningFn) : Prop :=
  ExactDecimalArithmeticPremises.ContractsFor d.fromU32 unsignedAbs d.carryingMulAdd firstMut d.iterCmp d.mapOr
      d.rPosition d.padding (fun a b sub => d.combine a b (feelite.feelite_decnum.radix_carry.LimbOp.ofSub sub))
      mulActive d.normalize64 d.normalize128 normalizeWide ∧
    feelite.Feelite.DivisionCorePremises.ContractsFor d ∧ PublicClassificationPremises.ContractsFor digits trailingZeros widening

theorem operatorContracts_instance (two : ExactDecimalArithmeticPremises.Contracts) (four : feelite.Feelite.DivisionCorePremises.Contracts)
    (domain : PublicClassificationPremises.Contracts) :
    ∃ unsignedAbs firstMut mulActive normalizeWide
      digits trailingZeros widening,
      OperatorContractsFor feelite.Feelite.DivisionCorePremises.extracted unsignedAbs firstMut mulActive normalizeWide
        digits trailingZeros widening :=
  ⟨_, _, _, _, _, _, _, two, four, domain⟩

set_option smartUnfolding false in
private theorem rPositionModel_eq (it : feelite.Feelite.DivisionCorePremises.WordIter) :
    feelite.Feelite.DivisionCorePremises.rPositionModel it = ExactDecimalArithmeticPremises.rPositionModel it :=
  rfl

private theorem scalar_normalization {C : Type} {magnitude : C → Nat} {normalize : feelite.Feelite.DivisionCorePremises.NormalizeFn C}
    (h : feelite.Feelite.DivisionCorePremises.NormalizePremise magnitude normalize) :
    ExactDecimalArithmeticPremises.NormalizePremise normalize magnitude (fun _ => True) := by
  have domain (e : I128) (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64) :
      feelite.Feelite.DivisionCorePremises.InNormalizeDomain e := by
    unfold feelite.Feelite.DivisionCorePremises.InNormalizeDomain
    omega
  constructor
  · intro c e negative _ lo hi
    obtain ⟨result, run, observation⟩ := h.valueOrUnrepresentable c e negative (domain e lo hi)
    have inputValue : feelite.Feelite.DivisionCorePremises.normalizeInputValue (magnitude c) e negative =
        ExactDecimalArithmeticPremises.normalizationValue magnitude c e negative := by
      unfold feelite.Feelite.DivisionCorePremises.normalizeInputValue ExactDecimalArithmeticPremises.normalizationValue ExactDecimalArithmeticPremises.signed
      rw [feelite.Feelite.DivisionProof.decimalValue_eq]
      rfl
    rw [inputValue] at observation
    refine ⟨result, run, ?_⟩
    cases result with
    | Ok output =>
      obtain ⟨value, canonical⟩ := observation
      have fixed : feelite.Feelite.DivisionSpec.toFixed output = ExactDecimalArithmeticSpec.toFixed output := by cases output <;> rfl
      rw [fixed, feelite.Feelite.DivisionSpec.exactValue, feelite.Feelite.DivisionProof.decimalValue_eq] at value
      exact ⟨value, ⟨canonical.zero, canonical.reduced⟩⟩
    | Err error =>
      cases error
      refine ⟨fun fits => observation ((feelite.Feelite.DivisionProof.stored_iff_fits _).2 ?_), trivial⟩
      obtain ⟨c, e, bound, lo, hi, value⟩ := fits
      exact ⟨c, e, bound, ⟨lo, hi⟩, by rwa [feelite.Feelite.DivisionProof.decimalValue_eq]⟩
  · intro c e negative result _ lo hi run
    cases result with
    | Ok output => cases output <;> exact h.widthCanonical c e negative _ (domain e lo hi) run
    | Err _ => trivial

theorem operatorPremisesJointlySatisfiable :
    ∃ d unsignedAbs firstMut mulActive normalizeWide
      digits trailingZeros widening,
      OperatorContractsFor d unsignedAbs firstMut mulActive normalizeWide
        digits trailingZeros widening := by
  obtain ⟨_, unsignedAbs, _, firstMut, compareWide, _, _, _, combineWide, mulActive,
    _, _, wide, two⟩ := ExactDecimalArithmeticPremises.premisesJointlySatisfiable
  obtain ⟨d, standard, product⟩ := feelite.Feelite.DivisionCorePremises.premisesJointlySatisfiable
  obtain ⟨digits, trailingZeros, widening, domain⟩ := PublicClassificationPremises.premisesJointlySatisfiable
  let joint : feelite.Feelite.DivisionCorePremises.Dependencies := { d with
    iterCmp := fun ⟨left⟩ ⟨right⟩ =>
      if left.slice.val.length = 8 then compareWide ⟨left⟩ ⟨right⟩ else d.iterCmp ⟨left⟩ ⟨right⟩
    combine := fun left right op =>
      if left.val.length = 8 then
        combineWide left right (match op with | .Add => false | .Subtract => true)
      else d.combine left right op }
  refine ⟨joint, unsignedAbs, firstMut, mulActive, wide,
    digits, trailingZeros, widening, ?_, ?_, domain⟩
  · refine ⟨standard.fromU32, two.unsignedAbsHolds, standard.carryingMulAdd, two.firstMutHolds, ?_,
      ⟨standard.mapOr.1, standard.mapOr.2⟩,
      fun it start width i rest model =>
        standard.rPosition it start width i rest ((rPositionModel_eq it).trans model),
      product.padding, ?_, two.mulActiveHolds, scalar_normalization product.normalize64,
      scalar_normalization product.normalize128, two.normalizeWideHolds⟩
    · intro left right startLeft startRight widthLeft widthRight
      show (if left.slice.val.length = 8 then _ else _) = _
      rw [ite_eq_left widthLeft]
      exact two.iterCmpHolds left right startLeft startRight widthLeft widthRight
    · intro left right subtract widthLeft widthRight
      cases subtract <;> simpa [joint, widthLeft, feelite.feelite_decnum.radix_carry.LimbOp.ofSub] using
        two.combineHolds left right _ widthLeft widthRight
  · refine ⟨{ standard with iterCmp := ?_ }, { product with combine := ?_ }⟩
    · intro a b startA startB widthA widthB
      show (if a.slice.val.length = 8 then _ else _) = _
      rw [ite_eq_right (by omega)]
      exact standard.iterCmp a b startA startB widthA widthB
    · intro left right widthLeft widthRight
      show ∃ borrow low, (if left.val.length = 8 then _ else _) = _ ∧ _
      rw [ite_eq_right (by omega)]
      exact product.combine left right widthLeft widthRight

/-! ## Quantization and trailing-zero removal (`round`) -/

open private mapOrModel divWordModel divWordModel_satisfies encodeWords encodeWords_length
  wordsValue_encode from CoreWorld.DecimalQuantizationPremises
open private trailingModel trailing_correct from CoreWorld.DecimalModuloPremises

private def discardModel {C : Type} (value : C → Nat) (encode : Nat → C) (c : C) (places : U128) :
    Result (C × feelite.feelite_decnum.decimal_discard.Discard) :=
  let place := 10 ^ (places.val - 1)
  let digits := value c / place
  .ok (encode (digits / 10),
    ⟨0#usize, U64.ofNatCore ((digits % 10) * 10) (by
      change digits % 10 * 10 < 2 ^ 64
      have := Nat.mod_lt digits (by decide : 0 < 10)
      omega), decide (value c % place ≠ 0)⟩)

private theorem discardModel_correct {C : Type} (value : C → Nat) (encode : Nat → C)
    {bound : Nat} (fits : ∀ c, value c < bound) (encoded : ∀ n < bound, value (encode n) = n) :
    DecimalQuantizationPremises.DiscardPremise value (discardModel value encode) := by
  intro c places _ _
  let place := 10 ^ (places.val - 1)
  let digits := value c / place
  let lead := U64.ofNatCore ((digits % 10) * 10) (by
    change digits % 10 * 10 < 2 ^ 64
    have := Nat.mod_lt digits (by decide : 0 < 10)
    omega)
  obtain ⟨top, computed, topVal⟩ := UScalar.div_spec lead (y := 10#u64) (by decide)
  have leadVal : lead.val = (digits % 10) * 10 := rfl
  have reduced := encoded (digits / 10)
    ((Nat.div_le_self ..).trans_lt ((Nat.div_le_self ..).trans_lt (fits c)))
  have topDigit : top.val = digits % 10 := by
    rw [topVal, leadVal]
    change digits % 10 * 10 / 10 = _
    omega
  refine ⟨_, _, top, decide (value c % place ≠ 0), rfl, computed, ?_, ?_⟩
  · change feelite.feelite_decnum.decimal_discard.Discard.below_top
      ⟨0#usize, lead, decide (value c % place ≠ 0)⟩ = _
    unfold feelite.feelite_decnum.decimal_discard.Discard.below_top
    by_cases sticky : value c % place ≠ 0
    · simp [sticky]
    · simp only [sticky, decide_false, Bool.false_eq_true, ite_false]
      unfold core.num.U64.is_multiple_of UScalar.is_multiple_of
      simp [leadVal]
  · refine ⟨value c % place, ?_, by rw [topDigit]; exact Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (Nat.pow_pos (by decide)), rfl⟩
    rw [reduced, topDigit]
    rw [Nat.div_add_mod']
    exact (Nat.div_add_mod' (value c) place).symm

private theorem addOneModel_correct {C : Type} (value : C → Nat) (encode : Nat → C) {modulus : Nat}
    (positive : 0 < modulus) (encoded : ∀ n < modulus, value (encode n) = n) :
    DecimalQuantizationPremises.AddOnePremise value modulus (fun c =>
      .ok (encode ((value c + 1) % modulus), decide (modulus ≤ value c + 1))) := by
  intro c _
  exact ⟨_, _, rfl, encoded _ (Nat.mod_lt _ positive), rfl⟩

private theorem strip_bound {C : Type} {value : C → Nat} {strip : DecimalQuantizationPremises.StripPaddingFn C}
    {digits capacity : Nat} (fits : ∀ c, value c < capacity) (size : capacity ≤ 10 ^ (digits + 1))
    (padding : feelite.Feelite.DivisionCorePremises.ScalarPaddingPremise value strip) :
    DecimalQuantizationPremises.StripPaddingPremise value digits strip := by
  intro c limit
  obtain ⟨reduced, count, run, within, _, same, zero, reducedNormal⟩ := padding c limit
  refine ⟨reduced, count, run, within, ?_, same, zero, reducedNormal⟩
  by_cases empty : value c = 0
  · rw [zero empty]
    exact Nat.zero_le _
  · by_contra! beyond
    have positive : 0 < value reduced := by
      by_contra! nonpositive
      have : value reduced = 0 := Nat.eq_zero_of_le_zero nonpositive
      simp [this, empty] at same
    apply (fits c).not_ge
    exact size.trans ((Nat.pow_le_pow_right (by decide : 0 < 10) beyond).trans
      (same ▸ Nat.le_mul_of_pos_left _ positive))

theorem roundPremisesJointlySatisfiable :
    ∃ (ops : DecimalQuantizationPremises.Operations) (digits : PublicClassificationPremises.DigitCountFn)
      (trailingZeros : PublicClassificationPremises.TrailingZerosFn) (widening : PublicClassificationPremises.WideningFn)
      (width trailing : U64 → Result U32),
      DecimalQuantizationPremises.ContractsFor ops ∧ PublicClassificationPremises.ContractsFor digits trailingZeros widening ∧
        LimbDigitCount.BitWidth width ∧ DecimalQuantizationPremises.TrailingZerosContract trailing := by
  obtain ⟨d, std, product⟩ := feelite.Feelite.DivisionCorePremises.premisesJointlySatisfiable
  obtain ⟨digits, trailingZeros, widening, classification⟩ := PublicClassificationPremises.premisesJointlySatisfiable
  let word (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩
  let double (n : Nat) : U128 := ⟨BitVec.ofNat 128 n⟩
  let wide (n : Nat) : feelite.feelite_decnum.Uint256 :=
    Array.make 4#usize (encodeWords 4 n) (encodeWords_length 4 n)
  have wordVal : ∀ n < 2 ^ 64, (word n).val = n := fun _ h => Nat.mod_eq_of_lt h
  have doubleVal : ∀ n < 2 ^ 128, (double n).val = n := fun _ h => Nat.mod_eq_of_lt h
  have wideVal : ∀ n < (2 ^ 64) ^ 4, DecimalQuantizationPremises.wordsValue (wide n).val = n :=
    fun n h => wordsValue_encode 4 n h
  refine ⟨{
    mapOr := mapOrModel
    rPosition := DecimalQuantizationPremises.rPositionModel
    divWord := divWordModel
    fromU32 := fun x => .ok (UScalar.hcast .I64 x)
    discard64 := discardModel (·.val) word
    discard128 := discardModel (·.val) double
    addOne64 := fun x => .ok (word ((x.val + 1) % (2 ^ 64)), decide (2 ^ 64 ≤ x.val + 1))
    addOne128 := fun x => .ok (double ((x.val + 1) % (2 ^ 128)), decide (2 ^ 128 ≤ x.val + 1))
    addOne256 := fun x =>
      let n := DecimalQuantizationPremises.wordsValue x.val + 1
      .ok (wide (n % (2 ^ 64) ^ 4), decide ((2 ^ 64) ^ 4 ≤ n))
    stripPadding64 := d.padding64
    stripPadding128 := d.padding128
    stripPadding256 := d.padding }, digits, trailingZeros, widening, d.bitWidth64,
    (fun w => .ok (trailingModel w)), ?_, classification, std.bitWidth64,
    fun w => ⟨_, rfl, trailing_correct w⟩⟩
  refine ⟨⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ rest h => ⟨rest, h⟩,
    divWordModel_satisfies, ?_, discardModel_correct _ _ U64.lt_succ_max wordVal,
    discardModel_correct _ _ U128.lt_succ_max doubleVal, addOneModel_correct _ _ (by decide) wordVal,
    addOneModel_correct _ _ (by decide) doubleVal, addOneModel_correct _ _ (by decide) wideVal,
    strip_bound U64.lt_succ_max (by decide) product.padding64,
    strip_bound U128.lt_succ_max (by decide) product.padding128, ?_⟩
  · intro x
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.hcast_val_eq]
    have bound := U32.lt_succ_max x
    change x.val < 2 ^ 32 at bound
    change Int.bmod (x.val : Int) (2 ^ 64) = _
    apply Int.bmod_eq_of_le_mul_two <;> omega
  · exact product.padding

/-! ## Integer projection and the exponent contracts (`integer_power_exponent`) -/

/-- The integer projection contracts and the exponent contracts. They share `thenSome`. -/
def ExponentJointFor (thenSome : feelite.Feelite.IntegerProjectionPremises.ThenSomeFn) (mapOr : feelite.Feelite.IntegerProjectionPremises.MapOrFn)
    (rPosition : feelite.Feelite.IntegerProjectionPremises.RPositionFn)
    (intrinsic : ExactComparisonPremiseModels.IntrinsicFn) (firstMut : ExactComparisonPremiseModels.FirstMutFn.{0})
    (divWord : feelite.Feelite.IntegerProjectionPremises.DivWordFn) (unsignedAbs : BoundaryCallerPremises.UnsignedAbsFn)
    (narrow : BoundaryCallerPremises.NarrowFn) (ok : BoundaryCallerPremises.OkFn)
    (andThen : BoundaryCallerPremises.AndThenFn)
    (contains : BoundaryCallerPremises.ContainsU32Fn) : Prop :=
  feelite.Feelite.IntegerProjectionPremises.ContractsFor thenSome mapOr rPosition intrinsic firstMut divWord ∧
    BoundaryCallerPremises.ExponentContractsFor unsignedAbs narrow ok andThen contains thenSome

theorem exponentContracts_instance (seven : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponent : BoundaryCallerPremises.ExponentContracts) :
    ∃ mapOr rPosition intrinsic firstMut divWord unsignedAbs narrow ok andThen contains,
      ExponentJointFor feelite.core.bool.Bool.then_some mapOr rPosition intrinsic
        firstMut divWord unsignedAbs narrow ok andThen contains :=
  ⟨_, _, _, _, _, _, _, _, _, _,
    ⟨exponent.thenSomeHolds, seven.mapOrHolds, seven.rPositionHolds, seven.intrinsicHolds,
      seven.firstMutHolds, seven.divWordHolds⟩, exponent⟩

theorem exponentJointlySatisfiable :
    ∃ thenSome mapOr rPosition intrinsic firstMut divWord unsignedAbs narrow ok andThen
      contains,
      ExponentJointFor thenSome mapOr rPosition intrinsic firstMut divWord unsignedAbs
        narrow ok andThen contains := by
  obtain ⟨thenSome, mapOr, rPosition, intrinsic, firstMut, divWord, _, seven, _⟩ :=
    feelite.Feelite.IntegerProjectionPremises.premisesJointlySatisfiable
  obtain ⟨unsignedAbs, narrow, ok, andThen, contains, _, exponent⟩ :=
    BoundaryCallerPremises.exponentPremisesJointlySatisfiable
  exact ⟨thenSome, mapOr, rPosition, intrinsic, firstMut, divWord, unsignedAbs,
    narrow, ok, andThen, contains, seven,
    ⟨exponent.unsignedAbsHolds, exponent.narrowHolds, exponent.okHolds, exponent.andThenHolds,
      exponent.containsHolds, fun flag value => seven.thenSomeHolds flag value⟩⟩

/-! ## Integer projection, the exponent contracts and `PositiveDecimal::new` (`prepare_power`) -/

open StoragePremiseWitness (Convert OptionBranch OptionResidual I64ToI32ContractFor
  StorageBranchFor StorageFromResidualFor)
open private convert_satisfies from StoragePremiseWitness

structure PowerLibraryFunctions where
  scale : U8 → Result I32
  trailing : U64 → Result U32
  digits : PublicClassificationPremises.DigitCountFn
  decimalZeros : PublicClassificationPremises.TrailingZerosFn
  widening : PublicClassificationPremises.WideningFn
  exponent : Convert
  branch : OptionBranch
  fromResidual : OptionResidual
  okOrElse : BoundaryCallerPremises.OkOrElseFn

noncomputable def extractedPowerLibrary : PowerLibraryFunctions where
  scale := feelite.I32.Insts.CoreConvertFromU8.from
  trailing := feelite.core.num.U64.trailing_zeros
  digits := feelite.feelite_decnum.decimal_limb.Uint256.digits
  decimalZeros := feelite.feelite_decnum.decimal_factors.Uint256.trailing_decimal_zeros
  widening := feelite.I128.Insts.CoreConvertFromU32.from
  exponent := feelite.I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from
  branch := @feelite.core.option.Option.Insts.CoreOpsTry_traitTry.branch
  fromResidual := feelite.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  okOrElse := BoundaryCallerPremises.extractedOkOrElse

def PowerLibraryContractsFor (f : PowerLibraryFunctions) : Prop :=
  RoundedPowerExtracted.WidenFor f.scale ∧ DecimalQuantizationPremises.TrailingZerosContract f.trailing ∧
    (∀ d : PublicClassificationSpec.FixedExactDecimal,
      PublicClassificationPremises.ContractsFor f.digits f.decimalZeros f.widening ∧
        (DecimalStorage.Fits 76 (RestatementView.value d) → I64ToI32ContractFor f.exponent) ∧
        StorageBranchFor f.branch ∧ StorageFromResidualFor f.fromResidual) ∧
    BoundaryCallerPremises.OkOrElsePremise f.okOrElse

theorem powerContracts_instance (seven : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponent : BoundaryCallerPremises.ExponentContracts)
    (new : BoundaryPowerPremises.PowerContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts) :
    ∃ mapOr rPosition intrinsic firstMut divWord unsignedAbs narrow ok andThen contains
      newFn,
      ExponentJointFor feelite.core.bool.Bool.then_some mapOr rPosition intrinsic
          firstMut divWord unsignedAbs narrow ok andThen contains ∧
        BoundaryPowerPremises.NewPremise newFn ∧ PowerLibraryContractsFor extractedPowerLibrary := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, joint⟩ := exponentContracts_instance seven exponent
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, joint, new, lib.scale, lib.trailingZeros, ?_, lib.storage.2⟩
  intro d
  have storage := lib.storage.1 d
  exact ⟨storage.classification, storage.exponent, storage.branch, storage.fromResidual⟩

theorem powerJointlySatisfiable :
    ∃ thenSome mapOr rPosition intrinsic firstMut divWord unsignedAbs narrow ok andThen
      contains newFn lib,
      ExponentJointFor thenSome mapOr rPosition intrinsic firstMut divWord unsignedAbs
          narrow ok andThen contains ∧
        BoundaryPowerPremises.NewPremise newFn ∧ PowerLibraryContractsFor lib := by
  obtain ⟨thenSome, mapOr, rPosition, intrinsic, firstMut, divWord, unsignedAbs,
    narrow, ok, andThen, contains, joint⟩ := exponentJointlySatisfiable
  obtain ⟨newFn, new⟩ := BoundaryPowerPremises.powerPremiseSatisfiable
  obtain ⟨digits, decimalZeros, widening, classification⟩ := PublicClassificationPremises.premisesJointlySatisfiable
  refine ⟨thenSome, mapOr, rPosition, intrinsic, firstMut, divWord, unsignedAbs,
    narrow, ok, andThen, contains, newFn,
    ⟨fun x => .ok (UScalar.hcast .I32 x), (fun w => .ok (trailingModel w)), digits, decimalZeros, widening,
      StoragePremiseWitness.convertModel, @StoragePremiseWitness.branchModel,
      StoragePremiseWitness.fromResidualModel, @BoundaryCallerPremises.okOrElseModel⟩,
    joint, new, RoundedPowerExtracted.widen_model, (fun w => ⟨_, rfl, trailing_correct w⟩),
    fun _ => ⟨classification, fun _ => convert_satisfies, ?_, rfl⟩, fun _ _ _ => rfl⟩
  intro value
  cases value <;> rfl

/-! ## Modulo (`modulo`) -/

theorem moduloPremisesJointlySatisfiable :
    ∃ (width : U64 → Result U32), ∃ fromU32 absDiff toI64 carryingMulAdd firstMut refCmp iterCmp mapOr rPosition remove combine
      mulActive normalize64 normalize128 trailing64 digits trailingZeros widening,
      DecimalModuloPremises.ContractsFor fromU32 widening absDiff toI64 carryingMulAdd firstMut refCmp iterCmp mapOr
          rPosition remove combine mulActive normalize64 normalize128 trailing64 ∧
        PublicClassificationPremises.ContractsFor digits trailingZeros widening ∧ LimbDigitCount.BitWidth width ∧
        ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise firstMut := by
  obtain ⟨fromU32, _, absDiff, toI64, carryingMulAdd, _, refCmp, iterCmp, mapOr, rPosition, remove,
    combine, mulActive, normalize64, normalize128, trailing64, six⟩ := DecimalModuloPremises.premisesJointlySatisfiable
  obtain ⟨_, _, _, firstMut, _, _, _, _, _, _, _, _, _, two⟩ := ExactDecimalArithmeticPremises.premisesJointlySatisfiable
  obtain ⟨digits, trailingZeros, widening, domain⟩ := PublicClassificationPremises.premisesJointlySatisfiable
  obtain ⟨division, library, _⟩ := feelite.Feelite.DivisionCorePremises.premisesJointlySatisfiable
  exact ⟨division.bitWidth64, fromU32, absDiff, toI64, carryingMulAdd, firstMut, refCmp, iterCmp, mapOr, rPosition, remove,
    combine, mulActive, normalize64, normalize128, trailing64, digits, trailingZeros, widening,
    { six with
      widenU32Holds := domain.wideningHolds
      firstMutHolds := fun s _ => two.firstMutHolds s },
    domain, library.bitWidth64, two.firstMutHolds⟩

#print axioms operatorContracts_instance
#print axioms operatorPremisesJointlySatisfiable
#print axioms roundPremisesJointlySatisfiable
#print axioms exponentContracts_instance
#print axioms exponentJointlySatisfiable
#print axioms moduloPremisesJointlySatisfiable
#print axioms powerContracts_instance
#print axioms powerJointlySatisfiable

end Feelite.BoundaryPremiseModels
