import ExactArithmeticProbe
import Mathlib.Algebra.Field.Rat

open Aeneas Aeneas.Std feelite_decnum

namespace Feelite.ExactDecimalArithmeticSpecIndependent

abbrev Decimal := fixed_exact.normalized.FixedExactDecimal
abbrev Operation := fixed_exact.normalized.FixedExactOperation
abbrev Error := fixed_exact.normalized.FixedExactError
abbrev Kernel := Operation → Decimal → Decimal → Result (core.result.Result Decimal Error)

def coefficientValue (d : Decimal) : ℕ :=
  let words : Aeneas.Std.Array Std.U64 4#usize := d.coefficient
  have length : words.val.length = 4 := words.property
  (words[0]'(by omega)).val + (words[1]'(by omega)).val * 2 ^ 64
    + (words[2]'(by omega)).val * 2 ^ 128 + (words[3]'(by omega)).val * 2 ^ 192

def value (d : Decimal) : ℚ :=
  (if d.negative then -1 else 1) * (coefficientValue d : ℚ) * (10 : ℚ) ^ d.exponent.val

def Storable (q : ℚ) : Prop := ∃ d : Decimal, value d = q

def exactValue (op : Operation) (a b : ℚ) : ℚ :=
  match op with
  | .Add => a + b
  | .Subtract => a - b
  | .Multiply => a * b

def target (kernel : Kernel) : Prop :=
  ∀ op a b,
    let q := exactValue op (value a) (value b)
    ∃ result, kernel op a b = .ok result ∧
      match result with
      | .Ok d => value d = q
      | .Err .Unrepresentable => ¬ Storable q

end Feelite.ExactDecimalArithmeticSpecIndependent
