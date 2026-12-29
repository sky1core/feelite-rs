import SumByWidth
import SumFinish
import SumScalarExecution
import CoreWorld.ArithmeticNormalizePadding
import CoreWorld.DivisionProof
import ExactDecimalRefFinalStatementTypes
import TrailingZeroPadding

namespace Feelite.SumScalarFinish

open Aeneas Aeneas.Std
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized
open StackExtract.feelite_decnum.fixed_exact.sum (NarrowSum)
open feelite.Feelite.NormalizeExtractedBridge (exactPrimitives)

noncomputable section

structure ExactLibrary : Prop where
  widen : feelite.Feelite.ExactDecimalArithmeticPremises.FromU32Premise feelite.I128.Insts.CoreConvertFromU32.from
  signedCast : feelite.Feelite.DecimalNormalization.NormalizeSignedCast
  unsignedCast : feelite.Feelite.DecimalNormalization.NormalizeUnsignedCast
  trailing : @feelite.Feelite.DecimalNormalization.TrailingZerosContract exactPrimitives
  mul : feelite.Feelite.ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite.core.num.U64.carrying_mul_add
  first : feelite.Feelite.ExactDecimalArithmeticPremises.FirstMutPremise feelite.core.slice.Slice.first_mut

theorem exact_normalized (library : ExactLibrary)
    (t : NarrowSum) :
    ∃ r, NarrowSum.exact t = .ok r ∧
      feelite.Feelite.ExactDecimalArithmeticPremises.Correct (SumByWidth.value t) (feelite.Feelite.ExactDecimalArithmeticSpec.resultView r) ∧
      feelite.Feelite.ExactDecimalArithmeticPremises.WidthCanonical r := by
  have norm := feelite.Feelite.ArithmeticNormalizePadding.normalizeDoubleWordHoldsWithContracts
    library.widen library.signedCast library.unsignedCast library.trailing library.mul library.first
  let e := core.convert.num.FromI128I64.from t.exponent
  have val : e.val = t.exponent.val := core.convert.num.FromI128I64.from_val_eq _
  obtain ⟨r, run, observation⟩ := norm.1 t.coefficient e t.negative trivial
    (by rw [val]; scalar_tac) (by rw [val]; scalar_tac)
  refine ⟨r, ?_, ?_, norm.2 t.coefficient e t.negative r trivial
    (by rw [val]; scalar_tac) (by rw [val]; scalar_tac) run⟩
  · simp only [NarrowSum.exact, Std.lift, Std.bind_ok]
    exact run
  · have same : feelite.Feelite.ExactDecimalArithmeticPremises.normalizationValue (fun n : U128 => n.val)
        t.coefficient e t.negative = SumByWidth.value t := by
      unfold feelite.Feelite.ExactDecimalArithmeticPremises.normalizationValue feelite.Feelite.ExactDecimalArithmeticSpec.decimalValue
        SumByWidth.value SumScalarScale.signed feelite.Feelite.ExactDecimalArithmeticPremises.signed DivisionSpec.decimalValue
      rw [val]
      split <;> simp_all
    exact same ▸ observation

private theorem decimal_value_eq (m e : Int) :
    DivisionSpec.decimalValue m e = feelite.Feelite.ExactDecimalArithmeticSpec.decimalValue m e := by
  by_cases zero : m = 0 <;> simp [DivisionSpec.decimalValue, feelite.Feelite.ExactDecimalArithmeticSpec.decimalValue, zero]

theorem canonical_view (x : FixedExactDecimal)
    (zero : feelite.Feelite.DivisionSpec.coefficientValue x.coefficient = 0 →
      x.exponent.val = 0 ∧ x.negative = false)
    (reduced : feelite.Feelite.DivisionSpec.coefficientValue x.coefficient ≠ 0 →
      x.exponent.val ≠ 2 ^ 63 - 1 → ¬ (10 : Nat) ∣ feelite.Feelite.DivisionSpec.coefficientValue x.coefficient) :
    DivisionNormalizeCanonical.Canonical (SumLink.decimal x) := by
  refine ⟨zero, fun nonzero unsaturated => ?_⟩
  have notDivisible : ¬ (10 : Int) ∣ (feelite.Feelite.DivisionSpec.coefficientValue x.coefficient : Int) := by
    exact_mod_cast reduced nonzero unsaturated
  change ¬ (10 : Int) ∣ DivisionProof.signedCoefficient
    (feelite.Feelite.DivisionSpec.coefficientValue x.coefficient) x.negative
  cases sign : x.negative <;> simpa [DivisionProof.signedCoefficient, sign] using notDivisible

theorem exact_stored (library : SumScalarFinish.ExactLibrary) (total : NarrowSum) :
    ∃ r, NarrowSum.exact total = .ok r ∧ SumBoundary.StoredView (SumByWidth.value total) r := by
  obtain ⟨r, run, correct, _⟩ := SumScalarFinish.exact_normalized library total
  refine ⟨r, run, ?_⟩
  cases r with
  | Err e =>
    cases e
    intro ⟨m, e, magnitude, bounds, value⟩
    exact correct.1 ⟨m, e, magnitude, bounds.1, bounds.2, (decimal_value_eq m e).symm.trans value⟩
  | Ok d =>
    let x := RestatementView.toFixed d
    change DivisionSpec.exactValue (SumLink.decimal x) = SumByWidth.value total ∧
      DivisionNormalizeCanonical.Canonical (SumLink.decimal x)
    change feelite.Feelite.ExactDecimalArithmeticSpec.exactValue x = SumByWidth.value total ∧
      feelite.Feelite.ExactDecimalArithmeticCanonical.Canonical x at correct
    refine ⟨?_, canonical_view x correct.2.zero correct.2.reduced⟩
    unfold DivisionSpec.exactValue feelite.Feelite.ExactDecimalArithmeticSpec.exactValue at *
    rw [decimal_value_eq]
    exact correct.1

theorem aggregate_exact_stored {I : Type}
    {reader : core.iter.traits.iterator.Iterator I feelite.number.Number}
    {copy : core.clone.Clone I} {numbers : I} {total : NarrowSum}
    (selected : SumScalarExecution.Selected reader copy numbers total) (count : Usize)
    (scale : DecimalScale) (library : ExactLibrary) :
    ∃ r, StackExtract.eval.builtin_aggregate.aggregate_sum reader copy count numbers .Exact scale = .ok r ∧
      SumBoundary.StoredView (SumByWidth.value total) r := by
  rw [SumScalarExecution.aggregate_selected selected count .Exact scale]
  exact exact_stored library total

theorem aggregate_exact {I : Type}
    {reader : core.iter.traits.iterator.Iterator I feelite.number.Number}
    {copy : core.clone.Clone I} {numbers : I} {total : NarrowSum}
    (selected : SumScalarExecution.Selected reader copy numbers total) (count : Usize)
    (scale : DecimalScale) (library : ExactLibrary) :
    ∃ r, StackExtract.eval.builtin_aggregate.aggregate_sum reader copy count numbers .Exact scale = .ok r ∧
      feelite.Feelite.ExactDecimalArithmeticPremises.Correct (SumByWidth.value total) (feelite.Feelite.ExactDecimalArithmeticSpec.resultView r) ∧
      feelite.Feelite.ExactDecimalArithmeticPremises.WidthCanonical r := by
  rw [SumScalarExecution.aggregate_selected selected count .Exact scale]
  exact exact_normalized library total

abbrev Divisor :=
  feelite_decnum.core.num.nonzero.NonZero U64 feelite_decnum.core.num.niche_types.NonZeroU64Inner

def padded (words : Array U64 2#usize) (e : I64) (negative : Bool) : FixedExactDecimal :=
  ⟨Array.make 4#usize (words.val ++ [0#u64, 0#u64]), e, negative⟩

def mapError (r : feelite.Feelite.DivisionSpec.RawDivisionResult) :
    core.result.Result ExactDecimal FixedExactError :=
  match r with
  | .Ok d => .Ok d
  | .Err _ => .Err .Unrepresentable

theorem rounded_division
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (t : NarrowSum) (divisor : Divisor) (scale : DecimalScale) (high : U128) (word : U64)
    (shift : (t.coefficient >>> 64#i32 : Result U128) = .ok high)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word) :
    let numerator := Array.make 2#usize [UScalar.cast .U64 t.coefficient, UScalar.cast .U64 high]
    let denominator := Array.make 2#usize [word, 0#u64]
    NarrowSum.rounded t divisor scale =
      Std.bind (feelite.Feelite.DivisionSpec.run (padded numerator t.exponent t.negative)
        (padded denominator 0#i64 false) (.HalfEven scale)) (fun r => .ok (mapError r)) := by
  dsimp only
  unfold NarrowSum.rounded feelite.Feelite.DivisionSpec.run feelite.Feelite.DivisionSpec.withOperands
    feelite.Feelite.DivisionSpec.operand padded
  simp only [Std.lift, Std.bind_ok, shift, get,
    ExactDecimalRefFinalStatementTypes.narrowWide_holds search, Std.bind_assoc]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext r
  cases r with
  | Ok d => rfl
  | Err error =>
    simp only [mapError, core.result.Result.map_err,
      NarrowSum.rounded.closure.Insts.CoreOpsFunctionFnOnceTupleCompactDivisionErrorFixedExactError,
      NarrowSum.rounded.closure.Insts.CoreOpsFunctionFnOnceTupleCompactDivisionErrorFixedExactError.call_once,
      Std.bind_tc_eq, Std.bind_ok]

def RoundedResult (q : ℚ) (scale : DecimalScale)
    (r : core.result.Result ExactDecimal FixedExactError) : Prop :=
  let kind : feelite.feelite_decnum.fixed_division.CompactDivisionKind := .HalfEven scale
  let wanted := feelite.Feelite.DivisionSpec.requiredValue kind q
  let exceeded := feelite.Feelite.DivisionProof.outsideRoundingRange kind q
  (exceeded → r = .Err .Unrepresentable) ∧
    (¬ exceeded → match r with
      | .Ok d => feelite.Feelite.DivisionSpec.exactValue (feelite.Feelite.DivisionSpec.toFixed d) = wanted
      | .Err .Unrepresentable => ¬ feelite.Feelite.DivisionSpec.FitsStorage wanted)

private theorem normalization_canonical
    (contract : feelite.Feelite.DivisionCorePremises.Contracts)
    {q : ℚ} {d : ExactDecimal} (trace : feelite.Feelite.DivisionProof.NormalizationTrace q (.Ok d)) :
    feelite.Feelite.DivisionCorePremises.Canonical (RestatementView.toFixed d) := by
  obtain ⟨n, e, negative, bounds, _, finish⟩ := trace
  obtain ⟨r, norm, observed⟩ := contract.2.normalize.valueOrUnrepresentable n e negative bounds
  change feelite.feelite_decnum.fixed_exact.normalized.normalize
    feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative = .ok r at norm
  rw [feelite.feelite_decnum.fixed_division.wide.result, norm, Std.bind_ok] at finish
  cases r with
  | Ok stored =>
    have equal : stored = d := core.result.Result.Ok.inj (Result.ok_injective finish)
    subst stored
    exact observed.2
  | Err error =>
    cases error
    simp only [core.result.Result.map_err,
      feelite.feelite_decnum.fixed_division.wide.result.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorCompactDivisionError.call_once,
      Std.bind_tc_ok] at finish
    cases Result.ok_injective finish

def CheckedHalfEven (scale : DecimalScale) : Prop :=
  ∀ num den : FixedExactDecimal, feelite.Feelite.DivisionSpec.exactValue den ≠ 0 →
    ∃ out, feelite.Feelite.DivisionSpec.run num den (.HalfEven scale) = .ok out ∧
      feelite.Feelite.DivisionProof.checkedQuotient num den (.HalfEven scale) (feelite.Feelite.DivisionSpec.resultView out) ∧
      ∀ d, out = .Ok d → feelite.Feelite.DivisionCorePremises.Canonical (RestatementView.toFixed d)

theorem checked_half_even (contract : feelite.Feelite.DivisionCorePremises.Contracts)
    (scale : DecimalScale) (scaleBound : scale.val ≤ 38) : CheckedHalfEven scale := by
  intro num den nonzero
  by_cases zero : feelite.Feelite.DivisionSpec.exactValue num = 0
  · obtain ⟨x, hx, _, _, _, trimNum, contentsNum⟩ := feelite.Feelite.DivisionProof.operand_correct contract num
    obtain ⟨y, hy, _, _, _, trimDen, contentsDen⟩ := feelite.Feelite.DivisionProof.operand_correct contract den
    refine ⟨.Ok ExactDecimal.ZERO, ?_, ?_, ?_⟩
    · simp only [feelite.Feelite.DivisionSpec.run, feelite.Feelite.DivisionSpec.withOperands, hx, hy, Std.bind_ok,
        feelite.feelite_decnum.fixed_division.wide.divide_fixed,
        feelite.Feelite.DivisionProof.operand_is_zero trimNum contentsNum,
        feelite.Feelite.DivisionProof.operand_is_zero trimDen contentsDen, zero, nonzero,
        decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    · have inRange : ¬ feelite.Feelite.DivisionProof.outsideRoundingRange
          (.HalfEven scale) (feelite.Feelite.DivisionSpec.exactValue num / feelite.Feelite.DivisionSpec.exactValue den) := by
        rw [zero, zero_div]
        exact feelite.Feelite.DivisionProof.within_zero _
      refine ⟨fun large => (inRange large).elim, fun _ => ⟨nonzero, trivial, ?_⟩⟩
      rw [feelite.Feelite.DivisionSpec.HasRequiredValue, zero, zero_div, feelite.Feelite.DivisionProof.requiredValue_zero]
      with_unfolding_all rfl
    · intro d returned
      have same : ExactDecimal.ZERO = d := core.result.Result.Ok.inj returned
      subst d
      unfold ExactDecimal.ZERO
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun nonzero => (nonzero rfl).elim⟩
  · obtain ⟨out, run, post⟩ :=
      feelite.Feelite.DivisionProof.divide_fixed_half_even_nonzero contract num den scale scaleBound zero nonzero
    obtain ⟨checked, trace⟩ :=
      feelite.Feelite.DivisionProof.rounded_nonzero_allowed num den (.HalfEven scale)
        (Or.inr (Or.inr ⟨scale, rfl⟩)) nonzero out post
    refine ⟨out, run, checked, fun d returned => ?_⟩
    exact normalization_canonical contract (returned ▸ trace d returned)

theorem rounded_canonical_of
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (t : NarrowSum) (divisor : Divisor) (scale : DecimalScale) (word : U64)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word)
    (positive : 0 < word.val) (division : CheckedHalfEven scale) :
    ∃ r, NarrowSum.rounded t divisor scale = .ok r ∧
      RoundedResult (SumByWidth.value t / word.val) scale r ∧
      ∀ stored, r = .Ok stored → feelite.Feelite.DivisionCorePremises.Canonical (RestatementView.toFixed stored) := by
  obtain ⟨high, shift, scalarValue⟩ := TrailingZeros.scalar_words t.coefficient
  let num := padded (Array.make 2#usize [UScalar.cast .U64 t.coefficient, UScalar.cast .U64 high])
    t.exponent t.negative
  let den := padded (Array.make 2#usize [word, 0#u64]) 0#i64 false
  have numValue : feelite.Feelite.DivisionSpec.exactValue num = SumByWidth.value t := by
    have packed : feelite.Feelite.DivisionSpec.coefficientValue num.coefficient = t.coefficient.val := scalarValue
    unfold feelite.Feelite.DivisionSpec.exactValue SumByWidth.value SumScalarScale.signed
    rw [packed]
    rfl
  have denValue : feelite.Feelite.DivisionSpec.exactValue den = (word.val : ℚ) := by
    have packed : feelite.Feelite.DivisionSpec.coefficientValue den.coefficient = word.val := by
      change word.val + 2 ^ 64 * (0 + 2 ^ 64 * (0 + 2 ^ 64 * 0)) = word.val
      simp
    unfold feelite.Feelite.DivisionSpec.exactValue
    rw [packed]
    change feelite.Feelite.DivisionSpec.decimalValue (word.val : Int) 0 = (word.val : ℚ)
    simp [feelite.Feelite.DivisionSpec.decimalValue, positive.ne']
  obtain ⟨out, raw, checked, canonical⟩ := division num den (by rw [denValue]; exact_mod_cast positive.ne')
  refine ⟨mapError out, ?_, ?_, ?_⟩
  · rw [rounded_division search t divisor scale high word shift get]
    change Std.bind (feelite.Feelite.DivisionSpec.run num den (.HalfEven scale)) _ = _
    rw [raw, Std.bind_ok]
  · unfold feelite.Feelite.DivisionProof.checkedQuotient at checked
    dsimp only at checked
    unfold RoundedResult
    dsimp only
    rw [numValue, denValue] at checked
    refine ⟨?_, ?_⟩
    · intro outside
      have failure := checked.1 outside
      cases out with
      | Ok d => cases failure
      | Err e => rfl
    · intro within
      have result := checked.2 within
      cases out with
      | Ok d =>
        have value := result.2.2
        unfold feelite.Feelite.DivisionSpec.HasRequiredValue at value
        rw [numValue, denValue] at value
        exact value
      | Err error =>
        cases error with
        | ZeroDivisor =>
          change feelite.Feelite.DivisionSpec.exactValue den = 0 at result
          rw [denValue] at result
          exact (by exact_mod_cast positive.ne' : (word.val : ℚ) ≠ 0) result |>.elim
        | NonTerminating => exact result.2.elim
        | Unrepresentable =>
          have refuse := result.2.2
          change ¬ feelite.Feelite.DivisionSpec.FitsStorage
            (feelite.Feelite.DivisionSpec.requiredValue (.HalfEven scale)
              (feelite.Feelite.DivisionSpec.exactValue num / feelite.Feelite.DivisionSpec.exactValue den)) at refuse
          rw [numValue, denValue] at refuse
          exact refuse
  · intro d reply
    cases out with
    | Err e => cases reply
    | Ok stored =>
      exact canonical d (congrArg core.result.Result.Ok (core.result.Result.Ok.inj reply))

theorem rounded_canonical
    (contract : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (t : NarrowSum) (divisor : Divisor) (scale : DecimalScale) (word : U64)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word)
    (positive : 0 < word.val) (scaleBound : scale.val ≤ 38) :
    ∃ r, NarrowSum.rounded t divisor scale = .ok r ∧
      RoundedResult (SumByWidth.value t / word.val) scale r ∧
      ∀ stored, r = .Ok stored → feelite.Feelite.DivisionCorePremises.Canonical (RestatementView.toFixed stored) :=
  rounded_canonical_of search t divisor scale word get positive (checked_half_even contract scale scaleBound)

theorem rounded_checked
    (contract : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (t : NarrowSum) (divisor : Divisor) (scale : DecimalScale) (word : U64)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word)
    (positive : 0 < word.val) (scaleBound : scale.val ≤ 38) :
    ∃ r, NarrowSum.rounded t divisor scale = .ok r ∧
      RoundedResult (SumByWidth.value t / word.val) scale r := by
  obtain ⟨r, run, correct, _⟩ := rounded_canonical contract search t divisor scale word get positive scaleBound
  exact ⟨r, run, correct⟩

theorem aggregate_rounded {I : Type}
    {reader : core.iter.traits.iterator.Iterator I feelite.number.Number}
    {copy : core.clone.Clone I} {numbers : I} {total : NarrowSum}
    (selected : SumScalarExecution.Selected reader copy numbers total) (count : Usize)
    (contract : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (divisor : Divisor) (scale : DecimalScale) (word : U64)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word)
    (positive : 0 < word.val) (scaleBound : scale.val ≤ 38) :
    ∃ r, StackExtract.eval.builtin_aggregate.aggregate_sum reader copy count numbers (.Rounded divisor) scale =
      .ok r ∧ RoundedResult (SumByWidth.value total / word.val) scale r := by
  rw [SumScalarExecution.aggregate_selected selected count (.Rounded divisor) scale]
  exact rounded_checked contract search total divisor scale word get positive scaleBound

end
end Feelite.SumScalarFinish
