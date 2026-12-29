import ModuloProbe
import Mathlib.Data.Rat.Floor

namespace Feelite.DecimalModuloSpec

open Aeneas Aeneas.Std feelite_decnum
open feelite_decnum.fixed_exact.normalized
open feelite_decnum.fixed_modulo (FixedModuloError)

abbrev FixedExactDecimal := feelite_decnum.fixed_exact.normalized.FixedExactDecimal

abbrev ModuloResult := core.result.Result FixedExactDecimal FixedModuloError
abbrev RawModuloResult := core.result.Result ExactDecimal FixedModuloError

abbrev Kernel := FixedExactDecimal → FixedExactDecimal → Result RawModuloResult

abbrev RefKernel := ExactDecimalRef → ExactDecimalRef → Result RawModuloResult

def toFixed : ExactDecimal → FixedExactDecimal
  | .Narrow n =>
    { coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 (n.coefficient.val % 2^64)⟩,
         ⟨BitVec.ofNat 64 (n.coefficient.val / 2^64)⟩, 0#u64, 0#u64]
      exponent := n.exponent
      negative := n.negative }
  | .Wide d => d

noncomputable def operand (d : FixedExactDecimal) : Result ExactDecimalRef :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative

def resultView {ε : Type} : core.result.Result ExactDecimal ε →
    core.result.Result FixedExactDecimal ε
  | .Ok d => .Ok (toFixed d)
  | .Err e => .Err e

noncomputable def withOperands (kernel : RefKernel) : Kernel := fun a b => do
  let x ← operand a
  let y ← operand b
  kernel x y

noncomputable def run : Kernel := withOperands fixed_modulo.decimal_modulo

def coefficientValue (coefficient : Uint256) : Nat :=
  coefficient.val.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

def decimalValue (coefficient exponent : Int) : ℚ :=
  (coefficient : ℚ) * (10 : ℚ) ^ exponent

def exactValue (x : FixedExactDecimal) : ℚ :=
  let c : Int := coefficientValue x.coefficient
  decimalValue (if x.negative then -c else c) x.exponent.val

def floorQuotient (dividend divisor : ℚ) : Int :=
  (dividend / divisor).floor

def quotientProduct (dividend divisor : ℚ) : ℚ :=
  divisor * (floorQuotient dividend divisor : ℚ)

def requiredRemainder (dividend divisor : ℚ) : ℚ :=
  dividend - quotientProduct dividend divisor

def FitsCoefficient (value : ℚ) : Prop :=
  ∃ coefficient exponent : Int,
    coefficient.natAbs < 2 ^ 256 ∧ decimalValue coefficient exponent = value

def AllowedResult (dividend divisor : FixedExactDecimal) (result : ModuloResult) : Prop :=
  let a := exactValue dividend
  let b := exactValue divisor
  match result with
  | .Err .DivisionByZero => b = 0
  | .Err .CoefficientOverflow =>
      b ≠ 0 ∧ ¬ FitsCoefficient (requiredRemainder a b)
  | .Ok stored => b ≠ 0 ∧ exactValue stored = requiredRemainder a b

def Target (kernel : Kernel) : Prop :=
  ∀ dividend divisor, ∃ result,
    kernel dividend divisor = .ok result ∧ AllowedResult dividend divisor (resultView result)

def DecimalModuloStatement (Contracts : Prop) : Prop :=
  Contracts → Target run

def isSuccess {α : Type} : core.result.Result α FixedModuloError → Bool
  | .Ok _ => true
  | .Err _ => false

def CohortTarget (kernel : Kernel) : Prop :=
  ∀ a a' b b', exactValue a = exactValue a' → exactValue b = exactValue b' →
    ∃ result result', kernel a b = .ok result ∧ kernel a' b' = .ok result' ∧
      isSuccess result = isSuccess result'

def DecimalModuloCohortStatement (Contracts : Prop) : Prop :=
  Contracts → CohortTarget run

end Feelite.DecimalModuloSpec
