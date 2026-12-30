import IntegerProjectionFinalStatementTypes

namespace Feelite.IntegerProjectionChecks

open Aeneas.Std
open Feelite.IntegerProjectionSpec
open Feelite.IntegerProjectionFinalStatementTypes
open feelite_decnum.fixed_index (FixedI64 IntegerParity IntegerEndpointError)

deriving instance DecidableEq for FixedI64, IntegerParity, IntegerEndpointError
deriving instance DecidableEq for core.result.Result

private def decimal (coefficient : Nat) (exponent : Int) (negative : Bool)
    (_coefficientFits : coefficient < 2 ^ 256 := by decide)
    (exponentFits : -(2 ^ 63 : Int) ≤ exponent ∧ exponent < (2 ^ 63 : Int) := by decide) :
    FixedExactDecimal :=
  let word (shift : Nat) :=
    U64.ofNatCore (coefficient / 2 ^ shift % 2 ^ 64) (Nat.mod_lt _ (by decide))
  ⟨Aeneas.Std.Array.from [word 0, word 64, word 128, word 192] rfl,
    I64.ofIntCore exponent exponentFits, negative⟩

private def integer (n : Int)
    (fits : -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) := by decide) : FixedI64 :=
  .Integer (I64.ofIntCore n fits)

private def zero := decimal 0 0 false
private def onePointFive := decimal 15 (-1) false
private def three := decimal 3 0 false
private def endpointLimit := decimal 1 38 false

private def resultsAre (x : FixedExactDecimal) (value : ℚ) (fixed : FixedI64)
    (parity : IntegerParity) (endpoint : IterationResult) : Prop :=
  exactValue x = value ∧ requiredFixedI64 x = fixed ∧ requiredIntegerParity x = parity ∧
    IterationAllowed x endpoint

theorem case_zero :
    resultsAre zero (0) (integer 0) .Even
      (.Ok (0#i64)) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_negative_zero :
    resultsAre (decimal 0 (-80) true) (0) (integer 0) .Even
      (.Ok (0#i64)) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_one_point_five :
    resultsAre onePointFive (3 / 2) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_minus_two_point_five :
    resultsAre (decimal 25 (-1) true) (-5 / 2) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_scaled_one :
    resultsAre (decimal 100 (-2) false) (1) (integer 1) .Odd
      (.Ok (1#i64)) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_i64_max :
    resultsAre (decimal (2 ^ 63 - 1) 0 false) (2 ^ 63 - 1) (integer (2 ^ 63 - 1)) .Odd
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_i64_min :
    resultsAre (decimal (2 ^ 63) 0 true) (-(2 ^ 63)) (integer (-(2 ^ 63))) .Even
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_past_i64_max :
    resultsAre (decimal (2 ^ 63) 0 false) (2 ^ 63) .Range .Even
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_past_i64_min :
    resultsAre (decimal (2 ^ 63 + 1) 0 true) (-(2 ^ 63 + 1)) .Range .Odd
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_fraction_past_i64_max :
    resultsAre (decimal (10 * 2 ^ 63 + 1) (-1) false) ((10 * 2 ^ 63 + 1) / 10) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_last_positive :
    resultsAre (decimal (10 ^ 18 - 1) 0 false) (10 ^ 18 - 1) (integer (10 ^ 18 - 1)) .Odd
      (.Ok 999999999999999999#i64) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_last_negative :
    resultsAre (decimal (10 ^ 18 - 1) 0 true) (-(10 ^ 18 - 1)) (integer (-(10 ^ 18 - 1))) .Odd
      (.Ok (-999999999999999999)#i64) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_negative_one_e18 :
    resultsAre (decimal 1 18 true) (-(10 ^ 18)) (integer (-(10 ^ 18))) .Even
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_one_e18 :
    resultsAre (decimal 1 18 false) (10 ^ 18) (integer (10 ^ 18)) .Even
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_one_e19 :
    resultsAre (decimal 1 19 false) (10 ^ 19) .Range .Even
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_endpoint_max :
    resultsAre (decimal (10 ^ 38 - 1) 0 false) (10 ^ 38 - 1) .Range .Odd
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_endpoint_min :
    resultsAre (decimal (10 ^ 38 - 1) 0 true) (-(10 ^ 38 - 1)) .Range .Odd
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_endpoint_limit :
    resultsAre endpointLimit (10 ^ 38) .Range .Even
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_negative_endpoint_limit :
    resultsAre (decimal 1 38 true) (-(10 ^ 38)) .Range .Even
      (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_fraction_past_endpoint_limit :
    resultsAre (decimal (10 ^ 39 + 1) (-1) false) ((10 ^ 39 + 1) / 10) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_one_e_minus80 :
    resultsAre (decimal 1 (-80) false) (1 / 10 ^ 80) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_max_coefficient_e_minus77 :
    resultsAre (decimal (2 ^ 256 - 1) (-77) false) ((2 ^ 256 - 1) / 10 ^ 77) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_max_coefficient_e_minus78 :
    resultsAre (decimal (2 ^ 256 - 1) (-78) false) ((2 ^ 256 - 1) / 10 ^ 78) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_exact_one_e_minus77 :
    resultsAre
      ⟨Aeneas.Std.Array.from
        [0#u64, 12292710897160462336#u64, 5327493063679123134#u64, 15930919111324522770#u64]
        rfl, (-77)#i64, false⟩
      1 (integer 1) .Odd (.Ok (1#i64)) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_word_index_one :
    resultsAre ⟨Aeneas.Std.Array.from [0#u64, 1#u64, 0#u64, 0#u64] rfl, 0#i64, false⟩
      18446744073709551616 .Range .Even (.Err .Magnitude) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_word_index_zero :
    resultsAre ⟨Aeneas.Std.Array.from [1#u64, 0#u64, 0#u64, 0#u64] rfl, 0#i64, false⟩
      1 (integer 1) .Odd (.Ok (1#i64)) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_odd_three :
    resultsAre three (3) (integer 3) .Odd
      (.Ok (3#i64)) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_even_minus_four :
    resultsAre (decimal 4 0 true) (-4) (integer (-4)) .Even
      (.Ok ((-4)#i64)) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem case_two_point_five :
    resultsAre (decimal 25 (-1) false) (5 / 2) .Fractional .Fractional
      (.Err .Fractional) := by
  unfold resultsAre IterationAllowed
  dsimp only
  decide +kernel

theorem fixedI64_rejects_constant (value : Result FixedI64) :
    ¬ FixedI64Target (fun _ => value) := by
  intro target
  have zeroResult := target zero
  have fractionalResult := target onePointFive
  rw [case_zero.2.1] at zeroResult
  rw [case_one_point_five.2.1] at fractionalResult
  rw [zeroResult] at fractionalResult
  cases Result.ok_injective fractionalResult

theorem parity_rejects_constant (value : Result IntegerParity) :
    ¬ IntegerParityTarget (fun _ => value) := by
  intro target
  have zeroResult := target zero
  have threeResult := target three
  rw [case_zero.2.2.1] at zeroResult
  rw [case_odd_three.2.2.1] at threeResult
  rw [zeroResult] at threeResult
  cases Result.ok_injective threeResult

private theorem accepts_zero {f : FixedExactDecimal → Result IterationResult}
    (target : IterationEndpointTarget f) : ∃ n, f zero = .ok (.Ok n) ∧ (n.val : ℚ) = 0 := by
  obtain ⟨r, run, allowed⟩ := target zero
  cases r with
  | Ok n => exact ⟨n, run, allowed.1.trans case_zero.1⟩
  | Err e => cases e <;> simp [IterationAllowed, case_zero.1] at allowed

theorem endpoint_rejects_constant (value : Result IterationResult) :
    ¬ IterationEndpointTarget (fun _ => value) := by
  intro target
  obtain ⟨n, run, zeroValue⟩ := accepts_zero target
  obtain ⟨other, atThree, allowed⟩ := target three
  rw [run] at atThree
  cases Result.ok_injective atThree
  have same := allowed.1.trans case_odd_three.1
  rw [zeroValue] at same
  norm_num at same

theorem fixedI64_rejects_always_fractional :
    ¬ FixedI64Target (fun _ => .ok .Fractional) :=
  fixedI64_rejects_constant _

theorem parity_rejects_always_fractional :
    ¬ IntegerParityTarget (fun _ => .ok .Fractional) :=
  parity_rejects_constant _

theorem endpoint_rejects_always_error (error : FixedExactDecimal → IntegerEndpointError) :
    ¬ IterationEndpointTarget (fun x => .ok (.Err (error x))) := by
  intro target
  obtain ⟨_, result, _⟩ := accepts_zero target
  cases Result.ok_injective result

#print axioms case_zero
#print axioms case_negative_zero
#print axioms case_one_point_five
#print axioms case_minus_two_point_five
#print axioms case_scaled_one
#print axioms case_i64_max
#print axioms case_i64_min
#print axioms case_past_i64_max
#print axioms case_past_i64_min
#print axioms case_fraction_past_i64_max
#print axioms case_last_positive
#print axioms case_last_negative
#print axioms case_negative_one_e18
#print axioms case_one_e18
#print axioms case_one_e19
#print axioms case_endpoint_max
#print axioms case_endpoint_min
#print axioms case_endpoint_limit
#print axioms case_negative_endpoint_limit
#print axioms case_fraction_past_endpoint_limit
#print axioms case_one_e_minus80
#print axioms case_max_coefficient_e_minus77
#print axioms case_max_coefficient_e_minus78
#print axioms case_exact_one_e_minus77
#print axioms case_word_index_one
#print axioms case_word_index_zero
#print axioms case_odd_three
#print axioms case_even_minus_four
#print axioms case_two_point_five
#print axioms fixedI64_rejects_constant
#print axioms parity_rejects_constant
#print axioms endpoint_rejects_constant
#print axioms fixedI64_rejects_always_fractional
#print axioms parity_rejects_always_fractional
#print axioms endpoint_rejects_always_error

end Feelite.IntegerProjectionChecks
