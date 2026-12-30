import DivisionProbe
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Floor

namespace Feelite.DivisionSpec

open Aeneas.Std
open feelite_decnum
open feelite_decnum.fixed_exact.normalized
open feelite_decnum.fixed_division (CompactDivisionKind CompactDivisionError)

abbrev FixedExactDecimal := feelite_decnum.fixed_exact.normalized.FixedExactDecimal

abbrev DivisionResult := core.result.Result FixedExactDecimal CompactDivisionError
abbrev RawDivisionResult := core.result.Result ExactDecimal CompactDivisionError

abbrev Kernel := FixedExactDecimal → FixedExactDecimal → CompactDivisionKind → Result RawDivisionResult

abbrev RefKernel := ExactDecimalRef → ExactDecimalRef → CompactDivisionKind → Result RawDivisionResult

def toFixed : ExactDecimal → FixedExactDecimal
  | .Narrow n =>
    { coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 (n.coefficient.val % 2 ^ 64)⟩,
         ⟨BitVec.ofNat 64 (n.coefficient.val / 2 ^ 64)⟩, 0#u64, 0#u64]
      exponent := n.exponent
      negative := n.negative }
  | .Wide d => d

noncomputable def operand (d : FixedExactDecimal) : Result ExactDecimalRef :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative

def resultView {ε : Type} : core.result.Result ExactDecimal ε →
    core.result.Result FixedExactDecimal ε
  | .Ok d => .Ok (toFixed d)
  | .Err e => .Err e

noncomputable def withOperands (kernel : RefKernel) : Kernel := fun a b kind => do
  let x ← operand a
  let y ← operand b
  kernel x y kind

noncomputable def run : Kernel := withOperands fixed_division.wide.divide_fixed

def coefficientValue (coefficient : Uint256) : Nat :=
  coefficient.val.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

def decimalValue (coefficient exponent : Int) : ℚ :=
  if coefficient = 0 then 0 else (coefficient : ℚ) * (10 : ℚ) ^ exponent

def exactValue (stored : FixedExactDecimal) : ℚ :=
  let magnitude : Int := coefficientValue stored.coefficient
  decimalValue (if stored.negative then -magnitude else magnitude) stored.exponent.val

def roundHalfEven (q : ℚ) : Int :=
  let lower := q.floor
  let fraction := q - (lower : ℚ)
  if fraction < 1 / 2 ∨ (fraction = 1 / 2 ∧ lower % 2 = 0)
  then lower
  else lower + 1

def requiredValue (kind : CompactDivisionKind) (q : ℚ) : ℚ :=
  match kind with
  | .Exact => q
  | .Floor => q.floor
  | .Ceil => q.ceil
  | .HalfEven scale =>
    let quantum := (10 : ℚ) ^ (-(scale.val : Int))
    (roundHalfEven (q / quantum) : ℚ) * quantum

def FiniteDecimal (q : ℚ) : Prop :=
  q.den ∣ 10 ^ q.den.log2

def HasRequiredValue (a b : FixedExactDecimal) (kind : CompactDivisionKind)
    (stored : FixedExactDecimal) : Prop :=
  exactValue stored = requiredValue kind (exactValue a / exactValue b)

def FitsI64 (e : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ e ∧ e < (2 ^ 63 : Int)

def FitsStorage (q : ℚ) : Prop :=
  ∃ c e : Int, c.natAbs < 2 ^ 256 ∧ FitsI64 e ∧ decimalValue c e = q

def InDomain (kind : CompactDivisionKind) : Prop :=
  match kind with
  | .HalfEven scale => scale.val ≤ 38
  | _ => True

def HasRequiredFiniteQuotient (kind : CompactDivisionKind) (q : ℚ) : Prop :=
  match kind with
  | .Exact => FiniteDecimal q
  | _ => True

def AllowedError (a b : FixedExactDecimal) (kind : CompactDivisionKind)
    (error : CompactDivisionError) : Prop :=
  let divisor := exactValue b
  let q := exactValue a / divisor
  match error with
  | .ZeroDivisor => divisor = 0
  | .NonTerminating => divisor ≠ 0 ∧ (match kind with
    | .Exact => ¬ FiniteDecimal q
    | _ => False)
  | .Unrepresentable => divisor ≠ 0 ∧ HasRequiredFiniteQuotient kind q ∧
    ¬ FitsStorage (requiredValue kind q)

def AllowedResult (a b : FixedExactDecimal) (kind : CompactDivisionKind)
    (result : DivisionResult) : Prop :=
  match result with
  | .Ok stored => exactValue b ≠ 0 ∧
    HasRequiredFiniteQuotient kind (exactValue a / exactValue b) ∧
    HasRequiredValue a b kind stored
  | .Err error => AllowedError a b kind error

def CohortTarget (kernel : Kernel) : Prop :=
  ∀ a a' b b' kind, InDomain kind → exactValue a = exactValue a' →
    exactValue b = exactValue b' → ∃ result result',
      kernel a b kind = .ok result ∧ kernel a' b' kind = .ok result' ∧
      result = result'

def DecimalDivisionCohortStatement (contracts : Prop) : Prop :=
  contracts → CohortTarget run

end Feelite.DivisionSpec
