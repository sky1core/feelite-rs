import ExactArithmeticProbe
import Mathlib.Algebra.Order.Field.Rat

namespace Feelite.ExactDecimalArithmeticSpec

open Aeneas.Std
open feelite_decnum (Uint256)
open feelite_decnum.fixed_exact.normalized
  (FixedExactOperation FixedExactDecimal FixedExactError ExactDecimal ExactDecimalRef exact_arithmetic)

abbrev ArithmeticResult := Aeneas.Std.core.result.Result FixedExactDecimal FixedExactError
abbrev Kernel := FixedExactOperation → FixedExactDecimal → FixedExactDecimal → Result ArithmeticResult

def coefficientValue (coefficient : Uint256) : Nat :=
  coefficient.val.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

def decimalValue (coefficient exponent : Int) : ℚ :=
  (coefficient : ℚ) * (10 : ℚ) ^ exponent

def exactValue (stored : FixedExactDecimal) : ℚ :=
  let magnitude : Int := coefficientValue stored.coefficient
  decimalValue (if stored.negative then -magnitude else magnitude) stored.exponent.val

def requiredValue (op : FixedExactOperation) (a b : FixedExactDecimal) : ℚ :=
  match op with
  | .Add => exactValue a + exactValue b
  | .Subtract => exactValue a - exactValue b
  | .Multiply => exactValue a * exactValue b

def FitsStorage (q : ℚ) : Prop :=
  ∃ c e : Int, c.natAbs < 2 ^ 256 ∧ -(2 ^ 63 : Int) ≤ e ∧ e < 2 ^ 63 ∧ decimalValue c e = q

def AllowedResult (q : ℚ) (result : ArithmeticResult) : Prop :=
  match result with
  | .Ok stored => exactValue stored = q
  | .Err .Unrepresentable => ¬ FitsStorage q

def Target (kernel : Kernel) : Prop :=
  ∀ op a b, ∃ result, kernel op a b = .ok result ∧ AllowedResult (requiredValue op a b) result

abbrev RawResult := core.result.Result ExactDecimal FixedExactError
abbrev RefKernel := FixedExactOperation → ExactDecimalRef → ExactDecimalRef → Result RawResult

noncomputable def operand (d : FixedExactDecimal) : Result ExactDecimalRef :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative

def toFixed : ExactDecimal → FixedExactDecimal
  | .Narrow n =>
    { coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 (n.coefficient.val % 2^64)⟩,
         ⟨BitVec.ofNat 64 (n.coefficient.val / 2^64)⟩, 0#u64, 0#u64] rfl
      exponent := n.exponent
      negative := n.negative }
  | .Wide d => d

def resultView : RawResult → ArithmeticResult
  | .Ok d => .Ok (toFixed d)
  | .Err e => .Err e

noncomputable def withOperands (kernel : RefKernel) (op : FixedExactOperation) (a b : FixedExactDecimal) :
    Result RawResult := do
  let x ← operand a
  let y ← operand b
  kernel op x y

noncomputable def run : FixedExactOperation → FixedExactDecimal → FixedExactDecimal → Result RawResult :=
  withOperands exact_arithmetic

def ArithmeticStatement (contracts : Prop) : Prop :=
  contracts → ∀ op a b, ∃ result, run op a b = .ok result ∧
    AllowedResult (requiredValue op a b) (resultView result)

end Feelite.ExactDecimalArithmeticSpec
