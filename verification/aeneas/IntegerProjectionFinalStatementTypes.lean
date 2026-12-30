import IntegerProjectionSpec
import IntegerProjectionPremises

namespace Feelite.IntegerProjectionFinalStatementTypes

open Aeneas.Std (Result)
open Feelite.IntegerProjectionSpec
open Feelite.IntegerProjectionPremises (Contracts FirstPremise)
open feelite_decnum.fixed_index (FixedI64 IntegerParity)

def FixedI64Target (kernel : FixedExactDecimal → Result FixedI64) : Prop :=
  ∀ x, kernel x = .ok (requiredFixedI64 x)

def IntegerParityTarget (kernel : FixedExactDecimal → Result IntegerParity) : Prop :=
  ∀ x, kernel x = .ok (requiredIntegerParity x)

def fixedI64 : Prop :=
  Contracts → FixedI64Target (fun x => do
    let r ← operand x
    feelite_decnum.fixed_index.fixed_i64 r)

def integerParity : Prop :=
  Contracts → FirstPremise feelite_decnum.core.slice.Slice.first →
    IntegerParityTarget (fun x => do
      let r ← operand x
      feelite_decnum.fixed_index.integer_parity r)

abbrev IterationResult := Aeneas.Std.core.result.Result Aeneas.Std.I64
  feelite_decnum.fixed_index.IntegerEndpointError

def IterationAllowed (x : FixedExactDecimal) (result : IterationResult) : Prop :=
  match result with
  | .Ok n => (n.val : ℚ) = exactValue x ∧ -(10^18 : Int) < n.val ∧ n.val < (10^18 : Int)
  | .Err .Fractional => (exactValue x).den ≠ 1
  | .Err .Magnitude => (exactValue x).den = 1 ∧
    ((exactValue x).num ≤ -(10^18 : Int) ∨ (10^18 : Int) ≤ (exactValue x).num)

def IterationEndpointTarget (kernel : FixedExactDecimal → Result IterationResult) : Prop :=
  ∀ x, ∃ result, kernel x = .ok result ∧ IterationAllowed x result

def iterationEndpoint : Prop :=
  Contracts → IterationEndpointTarget (fun x => do
    let r ← operand x
    feelite_decnum.fixed_index.bounded_integer_endpoint r)

end Feelite.IntegerProjectionFinalStatementTypes
