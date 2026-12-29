import AggregateArithmetic
import RootCallerDigits
import DecimalClassificationProved

namespace Feelite.RootArithmetic

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal exactValue)
open DecimalStorage (Fits)
open RootCall.diagnostic (Span)
open feelite_decnum

def Kernel : Prop :=
  AggregateArithmetic.Calls →
    DecimalSqrt.targetAtScale fixed_sqrt.decimal_sqrt ∧
    SampleRatioCompose.targetAtScale fixed_sqrt.sample_ratio.sample_ratio

theorem roots : Kernel :=
  fun c =>
    ⟨SampleRatioLeaves.decimal_sqrt (AggregateArithmetic.arithmetic c),
      SampleRatioLeaves.sample_ratio (AggregateArithmetic.arithmetic c)⟩

def Statement : Prop :=
  AggregateArithmetic.Calls →
  (∀ (b : Bool) (v : feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal),
    feelite_decnum.core.bool.Bool.then_some b v = .ok (if b then some v else none)) →
  (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
  DecimalRootCaller.SqrtTarget DecimalRootCaller.RootStorageResult

theorem sqrt : Statement := by
  intro c someFn digits
  exact DecimalRootCaller.sqrt_call (AggregateArithmetic.arithmetic c)
    someFn digits

end Feelite.RootArithmetic

#print axioms Feelite.RootArithmetic.roots
#print axioms Feelite.RootArithmetic.sqrt
