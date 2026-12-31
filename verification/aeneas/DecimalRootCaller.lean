import DecimalRoot
import DecimalVariance
import RootPublicationTarget
import BoundarySpec
import NumberStorageSpec
import BoundaryStore

namespace Feelite.DecimalRootCaller

open Aeneas Aeneas.Std BoundarySpec
open DecimalStorage (Fits)
open RestatementView (StoredValue stored WideReads ValidSlots SelectsNarrow
  StoreValue StoreReturnsFor withSlots storageFields Run)
open feelite.number (WideSlots NumberStorage)
open DivisionCorePremises (wordsValue)
open SampleRatioCompose (Divisor)
open RootCall.eval.builtin_aggregate (stddev)
open RootCall.eval.builtin_aggregate.variance (VarianceNumerator)
open RootCall.value (Value)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open SampleRatioScalingSpec (numerator denominator shift)
open SampleVarianceMomentSpec (variance)

def Mapped (span : Span) (op : Str) (slots : WideSlots) (run : Evaluation) :
    RootOutcome.Outcome → Prop
  | .Ok v => Checked v span op slots run
  | .Err .CoefficientOverflow => run = overflow slots span op ∧
      ∀ out, run = .ok out → ValidSlots out.2

open RootCall.eval.builtin_aggregate.variance.VarianceNumerator (coefficient_words impl.exponent)

private theorem words_view (v : VarianceNumerator) : alloc.vec.Vec.deref v.words = v.words.slice := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

private theorem stddev_success_eq (slots : WideSlots) (span : Span) (op : Str)
    (v : VarianceNumerator) (n : Divisor) (scale : DecimalScale) (y : FixedExactDecimal)
    (run : feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice n v.exponent scale = .ok (.Ok y)) :
    stddev slots v n scale op span = publish slots span op y := by
  simp only [stddev, coefficient_words, impl.exponent, words_view, run, Std.bind_ok,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, publish]
  apply congrArg (Std.bind (RootCall.eval.numeric.store slots span op y))
  funext pair
  obtain ⟨out, next⟩ := pair
  cases out <;> simp [core.result.Result.map,
    RootCall.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once, Value.Number.constructor]

private theorem stddev_error_eq (slots : WideSlots) (span : Span) (op : Str)
    (v : VarianceNumerator) (n : Divisor) (scale : DecimalScale)
    (run : feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice n v.exponent scale = .ok (.Err .CoefficientOverflow)) :
    stddev slots v n scale op span = overflow slots span op := by
  simp only [stddev, coefficient_words, impl.exponent, words_view, run, Std.bind_ok,
    core.result.Result.map_err, overflow, overflowAs,
    RootCall.eval.builtin_aggregate.stddev.closure.Insts.CoreOpsFunctionFnOnceTupleFixedSqrtErrorEvaluationFailure.call_once]
  change Std.bind (Std.bind (feelite.eval.numeric.range_overflow span op)
    (fun failure => .ok (.Err failure : core.result.Result FixedExactDecimal RootCall.eval.failure.EvaluationFailure))) _ = _
  rw [Std.bind_assoc]
  apply congrArg (Std.bind (feelite.eval.numeric.range_overflow span op))
  funext failure
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem stddev_publishes :
  ∀ slots span op (v : VarianceNumerator) (n : Divisor) (scale : DecimalScale) y,
    ValidSlots slots →
    feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice n v.exponent scale = .ok (.Ok y) →
    stddev slots v n scale op span = publish slots span op y ∧
    ∀ out, stddev slots v n scale op span = .ok out → ValidSlots out.2 := by
  intro slots span op v n scale y valid run
  rw [stddev_success_eq slots span op v n scale y run]
  exact ⟨rfl, fun out => publish_valid slots span op y valid out⟩


theorem stddev_of_sample :
  (PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) →
  ∀ slots span op (v : VarianceNumerator) (n : Divisor) (scale : DecimalScale) out,
    ValidSlots slots → feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice n v.exponent scale = .ok out →
    Mapped span op slots (stddev slots v n scale op span) out := by
  intro contracts slots span op v n scale out valid run
  cases out with
  | Ok y =>
    rw [stddev_success_eq slots span op v n scale y run]
    exact publish_result slots span op y valid
      ⟨contracts.classification, fun _ => contracts.exponent trivial, contracts.branch, contracts.fromResidual⟩
  | Err error =>
    cases error
    rw [stddev_error_eq slots span op v n scale run]
    refine ⟨rfl, fun out returned => ?_⟩
    unfold overflow overflowAs at returned
    obtain ⟨_, _, eq⟩ := NumberStorageProof.bind_returned returned
    have same : slots = out.2 := congrArg Prod.snd (Result.ok_injective eq)
    exact same ▸ valid

def StddevTarget (sample : WideSlots → Span → Str → Evaluation → RootOutcome.Outcome → Prop) : Prop :=
  ∀ slots span op (scale : DecimalScale), ValidSlots slots → scale.val ≤ 38 →
    ∀ {xs : List DivisionSpec.FixedExactDecimal} (v : VarianceNumerator) {n : Divisor} {d : U128},
    DecimalVariance.Encoded xs v.words.slice n d v.exponent →
    let x := numerator (wordsValue v.words.slice.val) (shift v.exponent scale)
    let y := denominator d.val (shift v.exponent scale)
    0 < y ∧ (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = variance xs ∧
      ∃ out, feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice n v.exponent scale = .ok out ∧
        SampleRatioCompose.rangeCorrect x y (-(scale.val : ℤ)) out ∧
        sample slots span op (stddev slots v n scale op span) out


theorem stddev_of_contracts :
  SampleRatioLeaves.Arithmetic → (PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) → StddevTarget (fun slots span op => Mapped span op slots) := by
  intro arithmetic contracts slots span op scale valid bound xs v n d encoded
  obtain ⟨pos, ratio, out, run, correct⟩ := DecimalVariance.sample arithmetic encoded scale bound
  exact ⟨pos, ratio, out, run, correct, stddev_of_sample contracts slots span op v n scale out valid run⟩

def SquareRoot (span : Span) (op : Str) (x : FixedExactDecimal)
    (scale : DecimalScale) (observes : FixedExactDecimal → Prop) : Prop :=
  ∃ input v, feelite_decnum.fixed_sqrt.NonnegativeRadicand.new x = .ok (some input) ∧
    RootCall.eval.builtin_transcendental.sqrt span op input scale = .ok (.Ok v) ∧
    Fits 76 (PublicClassificationSpec.valueOf v) ∧
    (∃ x' y : ℕ, 0 < y ∧
      (x' : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = PublicClassificationSpec.valueOf x ∧
      SampleRatioSpec.Correct x' y (-(scale.val : ℤ)) (.Ok ((⟨v.coefficient, v.exponent, v.negative⟩ : DivisionSpec.FixedExactDecimal)))) ∧ observes v

def SqrtTarget (observes : WideSlots → Span → Str → FixedExactDecimal → Prop) : Prop :=
  ∀ slots span op x scale, ValidSlots slots → scale.val ≤ 38 →
    Fits 76 (PublicClassificationSpec.valueOf x) → 0 ≤ PublicClassificationSpec.valueOf x →
    SquareRoot span op x scale (observes slots span op)


theorem sqrt_of_contracts :
  SampleRatioLeaves.Arithmetic →
  (∀ (b : Bool) (v : FixedExactDecimal),
    feelite_decnum.core.bool.Bool.then_some b v = .ok (if b then some v else none)) →
  (PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) → SqrtTarget RootStorageResult := by
  intro arithmetic someFn contracts slots span op x scale valid bound fit nonnegative
  have value_eq (d : FixedExactDecimal) : DivisionSpec.exactValue d = PublicClassificationSpec.valueOf d := by
    rw [BoundaryCommon.valueOf_eq, DivisionSpec.exactValue, DivisionProof.decimalValue_eq]
    rfl
  rw [← value_eq] at fit nonnegative
  obtain ⟨input, reduced, v, make, trim, run, fits, correct⟩ :=
    DecimalRoot.root arithmetic someFn x scale bound fit nonnegative
  rw [value_eq] at fits
  refine ⟨input, v, make, ?_, fits, ?_, storage_run slots span op v valid
    ⟨contracts.classification, fun _ => contracts.exponent trivial, contracts.branch, contracts.fromResidual⟩ fits⟩
  · simp only [RootCall.eval.builtin_transcendental.sqrt, trim, Std.bind_ok, run,
      core.result.Result.map_err]
  · rw [← value_eq]
    exact correct

def StddevOverflowTarget : Prop :=
  SampleRatioLeaves.Arithmetic → ∀ span,
  ∃ x y : DivisionSpec.FixedExactDecimal,
    DivisionSpec.exactValue x = 9 * 10 ^ 75 ∧ DivisionSpec.exactValue y = -(9 * 10 ^ 75) ∧
    (∀ z ∈ [x, y], Fits 76 (DivisionSpec.exactValue z)) ∧
    (∃ (v : VarianceNumerator) (n : Divisor) (d : U128),
      DecimalVariance.Encoded [x, y] v.words.slice n d v.exponent) ∧
    ∀ (v : VarianceNumerator) (n : Divisor) (d : U128),
      DecimalVariance.Encoded [x, y] v.words.slice n d v.exponent →
      ∀ slots, ValidSlots slots →
      let run := stddev slots v n 0#u8 (toStr "stddev") span
      run = overflow slots span (toStr "stddev") ∧ ∀ out, run = .ok out → ValidSlots out.2

theorem stddev_overflow : StddevOverflowTarget := by
  intro arithmetic span
  obtain ⟨x, y, hx, hy, valid, ⟨words, n, d, e, encoded⟩, fail⟩ :=
    DecimalVariance.overflow_pair arithmetic
  refine ⟨x, y, hx, hy, valid, ⟨⟨⟨words⟩, e⟩, n, d, encoded⟩, ?_⟩
  intro v n' d' good slots validSlots
  have run := stddev_error_eq slots span (toStr "stddev") v n' 0#u8
    (fail v.words.slice n' d' v.exponent good)
  refine ⟨run, fun out returned => ?_⟩
  rw [run] at returned
  unfold overflow overflowAs at returned
  obtain ⟨_, _, eq⟩ := NumberStorageProof.bind_returned returned
  have same : slots = out.2 := congrArg Prod.snd (Result.ok_injective eq)
  exact same ▸ validSlots

end Feelite.DecimalRootCaller

#print axioms Feelite.DecimalRootCaller.build
#print axioms Feelite.DecimalRootCaller.overflow_ne
#print axioms Feelite.DecimalRootCaller.publish_result
#print axioms Feelite.DecimalRootCaller.stddev_of_sample
#print axioms Feelite.DecimalRootCaller.stddev_of_contracts
#print axioms Feelite.DecimalRootCaller.sqrt_of_contracts
#print axioms Feelite.DecimalRootCaller.stddev_overflow
