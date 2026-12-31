import NumberDomainProbe
import VariancePrepareCalls
import AggregateTerms
import BandSplitProbe
import ExactProductCallees
import SampleRatioCompose

namespace Feelite.SumLink

open Aeneas Aeneas.Std
open SumGroupsSpec (Decimal)
open feelite.number (Number)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal FixedExactError)
open feelite_decnum.wide (Wide)
open BandSplitExtract.eval.builtin_aggregate (SumPurpose)

noncomputable section

def decimal (v : FixedExactDecimal) : Decimal := ⟨v.coefficient, v.exponent, v.negative⟩

theorem decimal_value (v : FixedExactDecimal) :
    DivisionSpec.exactValue (decimal v) = RestatementView.value v := by
  unfold DivisionSpec.exactValue
  rw [DivisionProof.decimalValue_eq]
  cases h : v.negative <;>
    simp [h, decimal, RestatementView.value, DivisionSpec.coefficientValue, RestatementView.coefficientValue]

def number (n : Number) : RootCall.number.Number := n

def source {V I : Type} (reader : core.iter.traits.collect.IntoIterator V Number I) :
    AggregateTerms.Input V I := reader

def prepare {V I : Type} (reader : core.iter.traits.collect.IntoIterator V Number I)
    (count : Usize) (values : V) : Result (alloc.vec.Vec Decimal) :=
  RootCall.eval.builtin_aggregate.prepare_terms (source reader) count values

def expand (terms : Slice Decimal) (purpose : SumPurpose) :
    Result (core.result.Result Wide FixedExactError) := do
  let result ← BandSplitExtract.eval.builtin_aggregate.expanded_sum terms purpose
  match result with
  | .Ok wide => .ok (.Ok wide)
  | .Err .Unrepresentable => .ok (.Err .Unrepresentable)

def fixed (x : Decimal) : FixedExactDecimal := ⟨x.coefficient, x.exponent, x.negative⟩

def convert :
    core.result.Result Decimal feelite_decnum.fixed_exact.normalized.FixedExactError →
      core.result.Result FixedExactDecimal FixedExactError
  | .Ok x => .Ok (fixed x)
  | .Err .Unrepresentable => .Err .Unrepresentable

def product {I : Type} (reader : core.iter.traits.iterator.Iterator I
      feelite_decnum.fixed_exact.normalized.ExactDecimalRef)
    (copy : core.clone.Clone I) (operands : I) :
    Result (core.result.Result feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite_decnum.fixed_exact.normalized.FixedExactError) :=
  feelite_decnum.fixed_exact.product.fixed_product reader copy operands

def store (wide : Wide) : Result (core.result.Result FixedExactDecimal FixedExactError) := do
  let result ← feelite_decnum.wide.mean.store_sum wide
  .ok (convert result)

def numbers (xs : Slice Number) : Slice RootCall.number.Number :=
  Slice.from (xs.val.map number) (by simpa only [List.length_map] using xs.property)

def plan {V I : Type} (reader : core.iter.traits.collect.IntoIterator V Number I)
    (count : Usize) (values : V) : Result RootCall.eval.builtin_aggregate.variance.Plan :=
  RootCall.eval.builtin_aggregate.variance.Plan.prepare (source reader) count values

def middle (xs : Slice RootCall.value.Value) : Result (Number × Option Number) :=
  RootCall.eval.builtin_aggregate.median_pair xs

def sample (words : Slice U64) (denominator : SampleRatioCompose.Divisor) (exponent : I128)
    (scale : feelite.feelite_decnum.DecimalScale) :
    Result (core.result.Result FixedExactDecimal feelite_decnum.fixed_sqrt.FixedSqrtError) := do
  let r ← feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio words denominator exponent scale
  match r with
  | .Ok v => .ok (.Ok (fixed v))
  | .Err e => .ok (.Err e)

def calculate (wide : Wide) (target : I32) (divisor : MeanQuotientRunSpec.Divisor) :
    Result (core.result.Result FixedExactDecimal FixedExactError) := do
  let result ← feelite_decnum.fixed_division.mean_quotient.calculate wide target divisor
  .ok (convert result)

end
end Feelite.SumLink
