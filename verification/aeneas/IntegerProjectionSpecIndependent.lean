import IntegerProjectionSpec
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Independent specification of the required results of three kernels:
`fixed_index.fixed_i64`, `fixed_index.integer_parity`, `fixed_index.bounded_integer_endpoint`.

Integer conversion and parity are decided on the exact rational input value;
a fractional value is not rounded to an integer. Equal logical values have
equal outcomes independently of storage representation.
* DMN 1.6 "Type conversions" clause (from decimal to integer), Table 64 text (invocation), Table 77 `odd`/`even`.
The current iteration endpoint rule accepts integers with magnitude strictly below
10^18; fractional values take the fractional-error branch even if large.
-/

open Aeneas Aeneas.Std feelite_decnum

namespace Feelite.IntegerProjectionSpecIndependent

abbrev Decimal := feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal

/-! ## Value of a `FixedExactDecimal` -/

/-- Little-endian base-2^64 value of a word list. -/
def limbsValue : List Std.U64 → Nat
  | [] => 0
  | w :: ws => w.val + 2 ^ 64 * limbsValue ws

/-- The coefficient as a natural number. -/
def coefficientValue (d : Decimal) : Nat := limbsValue d.coefficient.val

/-- Agreement with the Verus `magnitude` (lib.rs: `a[0] + a[1]*weight(1) + a[2]*weight(2) + a[3]*weight(3)`). -/
theorem coefficientValue_eq_magnitude (d : Decimal) (w0 w1 w2 w3 : Std.U64)
    (h : d.coefficient.val = [w0, w1, w2, w3]) :
    coefficientValue d =
      w0.val + w1.val * 18446744073709551616 + w2.val * 340282366920938463463374607431768211456
        + w3.val * 6277101735386680763835789423207666416102355444464034512896 := by
  simp only [coefficientValue, limbsValue, h]
  ring

/-- value = (-1)^negative × coefficient × 10^exponent. -/
def value (d : Decimal) : ℚ :=
  (if d.negative then -1 else 1) * (coefficientValue d : ℚ) * (10 : ℚ) ^ d.exponent.val

/-! ## Integer-ness and parity of a rational -/

def IsInteger (q : ℚ) : Prop := ∃ n : ℤ, q = n

theorem exists_int_eq_and_iff (q : ℚ) (P : ℤ → Prop) :
    (∃ n : ℤ, q = n ∧ P n) ↔ (q.den = 1 ∧ P q.num) := by
  constructor
  · rintro ⟨n, rfl, hn⟩
    simpa using hn
  · rintro ⟨h, hp⟩
    exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h).symm, hp⟩

theorem isInteger_iff (q : ℚ) : IsInteger q ↔ q.den = 1 := by
  have := exists_int_eq_and_iff q (fun _ => True)
  simp only [and_true] at this
  exact this

instance : DecidablePred IsInteger := fun q => decidable_of_iff _ (isInteger_iff q).symm

def IsEvenInteger (q : ℚ) : Prop := ∃ n : ℤ, q = n ∧ Even n
def IsOddInteger (q : ℚ) : Prop := ∃ n : ℤ, q = n ∧ Odd n

instance : DecidablePred IsEvenInteger := fun q =>
  decidable_of_iff _ (exists_int_eq_and_iff q Even).symm
instance : DecidablePred IsOddInteger := fun q =>
  decidable_of_iff _ (exists_int_eq_and_iff q Odd).symm

/-! ## Kernel 1: `fixed_i64` (exact decimal-to-integer conversion)

* A value with a fractional part returns `Fractional`, regardless of its magnitude.
* Integer value → `Integer v`. Output-type boundary: `Integer` carries an `i64`, so it can only
  carry values in [-2^63, 2^63-1]; an integer value outside that interval → `Range`.
-/

def i64Min : ℤ := -2 ^ 63
def i64Max : ℤ := 2 ^ 63 - 1

def FixedI64Allowed (d : Decimal) : fixed_index.FixedI64 → Prop
  | .Integer x => value d = (x.val : ℚ)
  | .Fractional => ¬ IsInteger (value d)
  | .Range => IsInteger (value d) ∧ ¬ ((i64Min : ℚ) ≤ value d ∧ value d ≤ (i64Max : ℚ))

instance (d : Decimal) : DecidablePred (FixedI64Allowed d) := fun r => by
  cases r <;> unfold FixedI64Allowed <;> infer_instance

/-! ## Kernel 2: `integer_parity` (DMN Table 77 `odd`/`even`)

* Integer value n returns `Odd` iff n is odd, and `Even` iff n is even, with no magnitude limit.
* A fractional value returns `Fractional`; the builtin reports null and an error diagnostic.
-/

def IntegerParityAllowed (d : Decimal) : fixed_index.IntegerParity → Prop
  | .Even => IsEvenInteger (value d)
  | .Odd => IsOddInteger (value d)
  | .Fractional => ¬ IsInteger (value d)

instance (d : Decimal) : DecidablePred (IntegerParityAllowed d) := fun r => by
  cases r <;> unfold IntegerParityAllowed <;> infer_instance

def IterationAllowed (d : Decimal) :
    core.result.Result Std.I64 fixed_index.IntegerEndpointError → Prop
  | .Ok x => value d = (x.val : ℚ) ∧ |value d| < 10 ^ 18
  | .Err .Fractional => ¬ IsInteger (value d)
  | .Err .Magnitude => IsInteger (value d) ∧ 10 ^ 18 ≤ |value d|

instance (d : Decimal) : DecidablePred (IterationAllowed d) := fun r => by
  rcases r with x | e
  · unfold IterationAllowed; infer_instance
  · cases e <;> unfold IterationAllowed <;> infer_instance

/-! ## Targets: each kernel must return (no panic, overflow or divergence) an allowed result -/

def FixedI64Target (f : Decimal → Result fixed_index.FixedI64) : Prop :=
  ∀ d, ∃ r, f d = Result.ok r ∧ FixedI64Allowed d r

def IntegerParityTarget (f : Decimal → Result fixed_index.IntegerParity) : Prop :=
  ∀ d, ∃ r, f d = Result.ok r ∧ IntegerParityAllowed d r

def IterationEndpointTarget
    (f : Decimal → Result (core.result.Result Std.I64 fixed_index.IntegerEndpointError)) : Prop :=
  ∀ d, ∃ r, f d = Result.ok r ∧ IterationAllowed d r

/-- The statements to be proved (or refuted) about the generated model. Not proved here. -/
def FixedI64Statement : Prop := FixedI64Target (fun d => do
  let r ← IntegerProjectionSpec.operand d
  fixed_index.fixed_i64 r)
def IntegerParityStatement : Prop := IntegerParityTarget (fun d => do
  let r ← IntegerProjectionSpec.operand d
  fixed_index.integer_parity r)
def IterationEndpointStatement : Prop := IterationEndpointTarget (fun d => do
  let r ← IntegerProjectionSpec.operand d
  fixed_index.bounded_integer_endpoint r)

/-! ## Every input has exactly one allowed result -/

theorem i64_val_bounds (x : Std.I64) : i64Min ≤ x.val ∧ x.val ≤ i64Max := by
  have h := IScalar.hBounds x
  simp only [IScalarTy.numBits] at h
  unfold i64Min i64Max
  omega

theorem fixedI64_exists (d : Decimal) : ∃ r, FixedI64Allowed d r := by
  by_cases hi : IsInteger (value d)
  · obtain ⟨n, hn⟩ := hi
    by_cases hr : (i64Min : ℚ) ≤ value d ∧ value d ≤ (i64Max : ℚ)
    · rw [hn] at hr
      have h1 : i64Min ≤ n := by exact_mod_cast hr.1
      have h2 : n ≤ i64Max := by exact_mod_cast hr.2
      have hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1) := by
        simp only [IScalarTy.numBits]; unfold i64Min i64Max at *; omega
      refine ⟨.Integer (IScalar.ofIntCore n hb), ?_⟩
      show value d = ((IScalar.ofIntCore n hb).val : ℚ)
      rw [IScalar.ofInt_val_eq, hn]
    · exact ⟨.Range, ⟨n, hn⟩, hr⟩
  · exact ⟨.Fractional, hi⟩

theorem fixedI64_unique (d : Decimal) (r s : fixed_index.FixedI64)
    (hr : FixedI64Allowed d r) (hs : FixedI64Allowed d s) : r = s := by
  have intRange : ∀ x : Std.I64, value d = (x.val : ℚ) →
      IsInteger (value d) ∧ ((i64Min : ℚ) ≤ value d ∧ value d ≤ (i64Max : ℚ)) := by
    intro x hx
    have hb := i64_val_bounds x
    refine ⟨⟨x.val, hx⟩, ?_, ?_⟩ <;> rw [hx] <;> exact_mod_cast (by omega)
  cases r <;> cases s <;> simp only [FixedI64Allowed] at hr hs
  all_goals try first
    | rfl
    | (exfalso; have := intRange _ hr; tauto)
    | (exfalso; have := intRange _ hs; tauto)
    | (exfalso; tauto)
  rename_i x y
  congr 1
  apply IScalar.val_eq_imp
  exact_mod_cast hr.symm.trans hs

theorem integerParity_exists (d : Decimal) : ∃ r, IntegerParityAllowed d r := by
  by_cases hi : IsInteger (value d)
  · obtain ⟨n, hn⟩ := hi
    rcases Int.even_or_odd n with he | ho
    · exact ⟨.Even, n, hn, he⟩
    · exact ⟨.Odd, n, hn, ho⟩
  · exact ⟨.Fractional, hi⟩

theorem integerParity_unique (d : Decimal) (r s : fixed_index.IntegerParity)
    (hr : IntegerParityAllowed d r) (hs : IntegerParityAllowed d s) : r = s := by
  cases r <;> cases s <;> simp only [IntegerParityAllowed, IsEvenInteger, IsOddInteger] at hr hs
  all_goals try first
    | rfl
    | (exfalso; obtain ⟨n, hn, _⟩ := hr; exact hs ⟨n, hn⟩)
    | (exfalso; obtain ⟨n, hn, _⟩ := hs; exact hr ⟨n, hn⟩)
  all_goals exfalso
  all_goals
    obtain ⟨n, hn, hpn⟩ := hr
    obtain ⟨m, hm, hpm⟩ := hs
    have : n = m := by exact_mod_cast hn.symm.trans hm
    subst this
  · exact (Int.not_even_iff_odd.2 hpm) hpn
  · exact (Int.not_even_iff_odd.2 hpn) hpm

theorem iteration_exists (d : Decimal) : ∃ r, IterationAllowed d r := by
  by_cases hi : IsInteger (value d)
  · obtain ⟨n, hn⟩ := hi
    by_cases hm : |value d| < (10 : ℚ) ^ 18
    · have h' : |n| < (10 : ℤ) ^ 18 := by rw [hn] at hm; exact_mod_cast hm
      rw [abs_lt] at h'
      have hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧
          n < 2 ^ (IScalarTy.I64.numBits - 1) := by
        simp only [IScalarTy.numBits]
        omega
      refine ⟨.Ok (IScalar.ofIntCore n hb), ?_, hm⟩
      rw [IScalar.ofInt_val_eq, hn]
    · exact ⟨.Err .Magnitude, ⟨n, hn⟩, le_of_not_gt hm⟩
  · exact ⟨.Err .Fractional, hi⟩

theorem iteration_unique (d : Decimal)
    (r s : core.result.Result Std.I64 fixed_index.IntegerEndpointError)
    (hr : IterationAllowed d r) (hs : IterationAllowed d s) : r = s := by
  rcases r with x | ex <;> rcases s with y | ey
  · congr 1
    apply IScalar.val_eq_imp
    exact_mod_cast hr.1.symm.trans hs.1
  · exfalso
    have hint : IsInteger (value d) := ⟨x.val, hr.1⟩
    cases ey <;> simp only [IterationAllowed] at hs
    · exact hs hint
    · exact absurd hs.2 (not_le.2 hr.2)
  · exfalso
    have hint : IsInteger (value d) := ⟨y.val, hs.1⟩
    cases ex <;> simp only [IterationAllowed] at hr
    · exact hr hint
    · exact absurd hr.2 (not_le.2 hs.2)
  · cases ex <;> cases ey <;> simp only [IterationAllowed] at hr hs
    all_goals first | rfl | (exfalso; tauto)

theorem iteration_exists_unique (d : Decimal) : ∃! r, IterationAllowed d r := by
  obtain ⟨r, hr⟩ := iteration_exists d
  exact ⟨r, hr, fun s hs => iteration_unique d s r hs hr⟩

/-! ## Examples (`decide +kernel`) -/

/-- Test-input constructor: coefficient `c` split into four little-endian u64 words. -/
def mkDec (c : Nat) (e : Std.I64) (neg : Bool) : Decimal where
  coefficient :=
    Array.from
      [⟨BitVec.ofNat 64 c⟩, ⟨BitVec.ofNat 64 (c / 2 ^ 64)⟩,
       ⟨BitVec.ofNat 64 (c / 2 ^ 128)⟩, ⟨BitVec.ofNat 64 (c / 2 ^ 192)⟩]
      (by rfl)
  exponent := e
  negative := neg

def dZero := mkDec 0 0#i64 false
def dNegZero := mkDec 0 0#i64 true
def d1_5 := mkDec 15 (-1)#i64 false
def dNeg2_5 := mkDec 25 (-1)#i64 true
def d100e_2 := mkDec 100 (-2)#i64 false
def dI64Max := mkDec (2 ^ 63 - 1) 0#i64 false
def dI64Min := mkDec (2 ^ 63) 0#i64 true
def d2pow63 := mkDec (2 ^ 63) 0#i64 false
def d10pow38m1 := mkDec (10 ^ 38 - 1) 0#i64 false
def d10pow38 := mkDec (10 ^ 38) 0#i64 false
def d1e38 := mkDec 1 38#i64 false
def dNeg10pow38 := mkDec (10 ^ 38) 0#i64 true
def d1e_80 := mkDec 1 (-80)#i64 false
def d3 := mkDec 3 0#i64 false
def dNeg3 := mkDec 3 0#i64 true
def dNeg4 := mkDec 4 0#i64 true
def d2_5 := mkDec 25 (-1)#i64 false
def dOpen := mkDec (10 ^ 39 + 5) (-1)#i64 false  -- 10^38 + 0.5
def dMaxCoeff := mkDec (2 ^ 256 - 1) 0#i64 false

-- test-input encoding round-trips
example : coefficientValue d10pow38 = 10 ^ 38 := by decide +kernel
example : coefficientValue dMaxCoeff = 2 ^ 256 - 1 := by decide +kernel
example : value dI64Min = -(2 : ℚ) ^ 63 := by decide +kernel
example : value d1e_80 = 1 / (10 : ℚ) ^ 80 := by decide +kernel

-- fixed_i64
example : FixedI64Allowed dZero (.Integer 0#i64) := by decide +kernel
example : FixedI64Allowed dNegZero (.Integer 0#i64) := by decide +kernel
example : FixedI64Allowed d1_5 .Fractional := by decide +kernel
example : FixedI64Allowed dNeg2_5 .Fractional := by decide +kernel
example : FixedI64Allowed d100e_2 (.Integer 1#i64) := by decide +kernel
example : FixedI64Allowed dI64Max (.Integer 9223372036854775807#i64) := by decide +kernel
example : FixedI64Allowed dI64Min (.Integer (-9223372036854775808)#i64) := by decide +kernel
example : FixedI64Allowed d2pow63 .Range := by decide +kernel
example : FixedI64Allowed d10pow38m1 .Range := by decide +kernel
example : FixedI64Allowed d10pow38 .Range := by decide +kernel
example : FixedI64Allowed dNeg10pow38 .Range := by decide +kernel
example : FixedI64Allowed d1e_80 .Fractional := by decide +kernel
example : FixedI64Allowed dOpen .Fractional ∧ ¬ FixedI64Allowed dOpen .Range := by decide +kernel
example : ¬ FixedI64Allowed d1_5 .Range ∧ ¬ FixedI64Allowed d2pow63 .Fractional ∧
    ¬ FixedI64Allowed dI64Max .Range := by decide +kernel

-- integer_parity
example : IntegerParityAllowed dZero .Even := by decide +kernel
example : IntegerParityAllowed d1_5 .Fractional := by decide +kernel
example : IntegerParityAllowed dNeg2_5 .Fractional := by decide +kernel
example : IntegerParityAllowed d100e_2 .Odd := by decide +kernel
example : IntegerParityAllowed dI64Max .Odd := by decide +kernel
example : IntegerParityAllowed dI64Min .Even := by decide +kernel
example : IntegerParityAllowed d2pow63 .Even := by decide +kernel
example : IntegerParityAllowed d10pow38m1 .Odd := by decide +kernel
example : IntegerParityAllowed d10pow38 .Even := by decide +kernel
example : IntegerParityAllowed dNeg10pow38 .Even := by decide +kernel
example : IntegerParityAllowed d1e_80 .Fractional := by decide +kernel
example : IntegerParityAllowed d3 .Odd := by decide +kernel
example : IntegerParityAllowed dNeg3 .Odd := by decide +kernel
example : IntegerParityAllowed dNeg4 .Even := by decide +kernel
example : IntegerParityAllowed d2_5 .Fractional := by decide +kernel
example : ¬ IntegerParityAllowed d3 .Even ∧ ¬ IntegerParityAllowed dNeg4 .Odd ∧
    ¬ IntegerParityAllowed d2_5 .Even ∧ ¬ IntegerParityAllowed d2_5 .Odd := by decide +kernel

-- bounded_integer_endpoint
example : IterationAllowed (mkDec (10 ^ 18 - 1) 0#i64 false) (.Ok 999999999999999999#i64) :=
  by decide +kernel
example : IterationAllowed (mkDec (10 ^ 18 - 1) 0#i64 true) (.Ok (-999999999999999999)#i64) :=
  by decide +kernel
example : IterationAllowed (mkDec (10 ^ 18) 0#i64 false) (.Err .Magnitude) := by decide +kernel
example : IterationAllowed (mkDec (10 ^ 18) 0#i64 true) (.Err .Magnitude) := by decide +kernel
example : IterationAllowed (mkDec (10 ^ 19 + 5) (-1)#i64 false) (.Err .Fractional) ∧
    ¬ IterationAllowed (mkDec (10 ^ 19 + 5) (-1)#i64 false) (.Err .Magnitude) := by decide +kernel
example : IterationAllowed d1_5 (.Err .Fractional) := by decide +kernel
example : IterationAllowed d100e_2 (.Ok 1#i64) := by decide +kernel
example : IterationAllowed dZero (.Ok 0#i64) := by decide +kernel
example : IterationAllowed dNegZero (.Ok 0#i64) := by decide +kernel
example : IterationAllowed dOpen (.Err .Fractional) ∧
    ¬ IterationAllowed dOpen (.Err .Magnitude) := by decide +kernel

end Feelite.IntegerProjectionSpecIndependent
