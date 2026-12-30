import PublicClassificationProof

namespace Feelite.PublicClassificationChecks

open Aeneas Aeneas.Std RestatementView
open Feelite.PublicClassificationSpec

private def decimal (coefficient : Nat) (exponent : Int) (negative : Bool)
    (exponentFits : -(2 ^ 63 : Int) ≤ exponent ∧ exponent < 2 ^ 63 := by decide) :
    FixedExactDecimal :=
  let word (shift : Nat) :=
    U64.ofNatCore (coefficient / 2 ^ shift % 2 ^ 64) (Nat.mod_lt _ (by decide))
  ⟨Aeneas.Std.Array.from [word 0, word 64, word 128, word 192] rfl,
    I64.ofIntCore exponent exponentFits, negative⟩

private def allowedFlags (input : FixedExactDecimal) : Bool × Bool × Bool × Bool :=
  let coefficient := coefficientValue input.coefficient
  let exponent := input.exponent.val
  (decide (allowedResult coefficient exponent (.Ok ())),
   decide (allowedResult coefficient exponent (.Err .Overflow)),
   decide (allowedResult coefficient exponent (.Err .FractionalPrecision)),
   decide (allowedResult coefficient exponent (.Err .Precision)))

private def accepted : Bool × Bool × Bool × Bool := (true, false, false, false)
private def overflowOnly : Bool × Bool × Bool × Bool := (false, true, false, false)
private def overflowOrFractional : Bool × Bool × Bool × Bool := (false, true, true, false)
private def overflowOrPrecision : Bool × Bool × Bool × Bool := (false, true, false, true)
private def anyError : Bool × Bool × Bool × Bool := (false, true, true, true)

private def digits38 : Nat := 12345678901234567890123456789012345678
private def digits39 : Nat := 123456789012345678901234567890123456789

theorem zero : allowedFlags (decimal 0 0 false) = accepted := by decide +kernel
theorem one : allowedFlags (decimal 1 0 false) = accepted := by decide +kernel
theorem tenPow37 : allowedFlags (decimal (10 ^ 37) 0 false) = accepted := by decide +kernel
theorem nines38 : allowedFlags (decimal (10 ^ 38 - 1) 0 false) = accepted := by decide +kernel
theorem tenPow38 : allowedFlags (decimal (10 ^ 38) 0 false) = overflowOnly := by decide +kernel
theorem tenPowNeg38 : allowedFlags (decimal 1 (-38) false) = accepted := by decide +kernel
theorem tenPowNeg39 : allowedFlags (decimal 1 (-39) false) = overflowOrFractional := by decide +kernel
theorem onePointOneTimesTenPowNeg38 :
    allowedFlags (decimal 11 (-39) false) = overflowOrFractional := by decide +kernel
theorem integer38 : allowedFlags (decimal digits38 0 false) = accepted := by decide +kernel
theorem integer39 :
    allowedFlags (decimal digits39 0 false) = overflowOrPrecision := by decide +kernel
theorem zeroPoint38 : allowedFlags (decimal digits38 (-38) false) = accepted := by decide +kernel
theorem onePoint38 :
    allowedFlags (decimal (10 ^ 38 + digits38) (-38) false) = overflowOrPrecision := by decide +kernel
theorem trailingZeros :
    valueOf (decimal 100 (-2) false) = 1 ∧
    allowedFlags (decimal 100 (-2) false) = accepted := by decide +kernel
theorem trailingZeroInFraction :
    allowedFlags (decimal 10 (-39) false) = accepted := by decide +kernel
theorem oneE38 : allowedFlags (decimal 1 38 false) = overflowOnly := by decide +kernel
theorem negativeOne :
    valueOf (decimal 1 0 true) = -1 ∧ allowedFlags (decimal 1 0 true) = accepted := by
  decide +kernel
theorem negativeLowerBound :
    valueOf (decimal 1 (-38) true) = -(1 / (10 : ℚ) ^ (38 : Nat)) ∧
    allowedFlags (decimal 1 (-38) true) = accepted := by decide +kernel
theorem negativeUnderflow :
    allowedFlags (decimal 1 (-39) true) = overflowOrFractional := by decide +kernel
theorem negativeUpperBound : allowedFlags (decimal 1 38 true) = overflowOnly := by decide +kernel
theorem negativeZero :
    valueOf (decimal 0 (-39) true) = 0 ∧
    allowedFlags (decimal 0 (-39) true) = accepted := by decide +kernel
theorem twoPrecisionViolations :
    allowedFlags (decimal digits39 (-39) false) = anyError := by decide +kernel
theorem threeViolations :
    allowedFlags (decimal (10 ^ 77 + 1) (-39) false) = anyError := by decide +kernel
theorem extremeExponents :
    allowedFlags (decimal 1 (-(2 ^ 63)) false) = overflowOrFractional ∧
    allowedFlags (decimal 1 (2 ^ 63 - 1) false) = overflowOnly := by decide +kernel

theorem storedCoefficientAbove38Digits :
    allowedFlags (decimal (10 ^ 77) (-77) false) = accepted := by decide +kernel
theorem maximumCoefficient :
    allowedFlags (decimal (2 ^ 256 - 1) (-39) false) = anyError := by decide +kernel
theorem integer38Fraction1 :
    allowedFlags (decimal (10 ^ 39 - 1) (-1) false) = overflowOrPrecision := by decide +kernel

theorem extractedZero (negative : Bool) :
    let input := decimal 0 0 negative
    feelite.number.decimal_text.classify_number input.coefficient input.exponent = .ok (.Ok ()) := by
  simp [feelite.number.decimal_text.classify_number, feelite.feelite_decnum.Uint256.is_zero,
    decimal, Aeneas.Std.Array.index_usize, lift]

theorem extractedFromExactZero (exponent : I64ToI32Contract) (slots : feelite.number.WideSlots) :
    let input := decimal 0 0 true
    ∃ n, feelite.number.Number.from_exact slots input = .ok (n, slots) ∧
      stored n = (input, .Ok ()) := by
  let input := decimal 0 0 true
  obtain ⟨selected, select, _, fields, narrow⟩ :=
    NumberStorageProof.selected exponent input (.Ok ())
  obtain ⟨n, rfl⟩ := narrow.mp (by unfold SelectsNarrow; decide +kernel : SelectsNarrow input)
  refine ⟨.Narrow n, ?_, fields⟩
  have classify := extractedZero true
  change feelite.number.decimal_text.classify_number input.coefficient input.exponent = .ok (.Ok ()) at classify
  rw [feelite.number.Number.from_exact, classify, Std.bind_ok, select, Std.bind_ok]
  exact NumberStorageProof.place.1 n slots

theorem extractedStoredNegativeZero (exponent : I64ToI32Contract)
    (branch : ∀ value : Option PublicClassificationSpec.Classification,
      feelite.core.option.Option.Insts.CoreOpsTry_traitTry.branch value =
        .ok (match value with | none => .Break none | some x => .Continue x)) :
    let input := decimal 0 (-(2 ^ 63)) true
    ∃ selected, feelite.number.decimal_text.stored_number input = .ok (some selected) ∧
      storageFields selected = (input, .Ok ()) := by
  let input := decimal 0 (-(2 ^ 63)) true
  obtain ⟨selected, select, _, fields, _⟩ :=
    NumberStorageProof.selected exponent input (.Ok ())
  refine ⟨selected, ?_, fields⟩
  have domain : feelite.number.decimal_text.stored_domain
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient
      input.coefficient input.exponent = .ok (some (.Ok ())) := by
    unfold feelite.number.decimal_text.stored_domain
    have zero : feelite.feelite_decnum.Uint256.is_zero input.coefficient = .ok true := by
      simp [input, feelite.feelite_decnum.Uint256.is_zero, decimal, Aeneas.Std.Array.index_usize, lift]
      rfl
    change Std.bind (feelite.feelite_decnum.Uint256.is_zero input.coefficient) _ = _
    rw [zero, Std.bind_ok]
    rfl
  rw [feelite.number.decimal_text.stored_number, domain, Std.bind_ok, branch, Std.bind_ok]
  change Std.bind (feelite.number.NumberStorage.select input (.Ok ())) _ = _
  rw [select, Std.bind_ok]

theorem extractedDiagnosticOrder (domain : PublicClassificationPremises.Contracts) :
    let magnitude := decimal (10 ^ 77 + 1) (-39) false
    let bothPrecisions := decimal digits39 (-39) false
    feelite.number.decimal_text.classify_number magnitude.coefficient magnitude.exponent =
        .ok (.Err .Overflow) ∧
    feelite.number.decimal_text.classify_number bothPrecisions.coefficient bothPrecisions.exponent =
        .ok (.Err .FractionalPrecision) := by
  simp only [PublicClassificationProof.classifyNumber_exact domain]
  constructor <;> rfl

private theorem okNotAllowed :
    let input := decimal 1 38 false
    ¬ allowedResult (coefficientValue input.coefficient) input.exponent.val (.Ok ()) := by
  decide +kernel

private theorem errorNotAllowed (error : DigitDomain) :
    let input := decimal 1 0 false
    ¬ allowedResult (coefficientValue input.coefficient) input.exponent.val (.Err error) := by
  cases error <;> decide +kernel

theorem classifyRejectsConstantOk :
    ¬ ClassifyNumberTarget (fun _ _ => .ok (.Ok ())) := by
  intro meets
  let input := decimal 1 38 false
  obtain ⟨classification, allowed, same⟩ := meets input.coefficient input.exponent
  have equal : classification = .Ok () := (Result.ok_injective same).symm
  subst classification
  exact okNotAllowed allowed

theorem classifyRejectsConstantError (error : DigitDomain) :
    ¬ ClassifyNumberTarget (fun _ _ => .ok (.Err error)) := by
  intro meets
  let input := decimal 1 0 false
  obtain ⟨classification, allowed, same⟩ := meets input.coefficient input.exponent
  have equal : classification = .Err error := (Result.ok_injective same).symm
  subst classification
  exact errorNotAllowed error allowed

private def emptySlots : feelite.number.WideSlots :=
  ⟨Array.repeat 8#usize none, 0#usize⟩

private theorem emptySlotsValid : ValidSlots emptySlots := by change 0 < 8; decide

private def observed (input : FixedExactDecimal) (classification : PublicClassificationSpec.Classification) : feelite.number.Number :=
  .Wide ⟨⟨input, classification⟩⟩

theorem fromExactRejectsConstantOk :
    ¬ FromExactTarget (fun slots input => .ok (observed input (.Ok ()), slots)) := by
  intro meets
  obtain ⟨output, out, same, _, _, allowed⟩ := meets emptySlots (decimal 1 38 false) emptySlotsValid
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
  exact okNotAllowed allowed

theorem fromExactRejectsConstantError (error : DigitDomain) :
    ¬ FromExactTarget (fun slots input => .ok (observed input (.Err error), slots)) := by
  intro meets
  obtain ⟨output, out, same, _, _, allowed⟩ := meets emptySlots (decimal 1 0 false) emptySlotsValid
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
  exact errorNotAllowed error allowed

theorem fromExactRejectsChangedValue :
    ¬ FromExactTarget (fun slots _ => .ok (observed (decimal 0 0 false) (.Ok ()), slots)) := by
  intro meets
  obtain ⟨output, out, same, _, sameValue, _⟩ := meets emptySlots (decimal 1 0 false) emptySlotsValid
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
  exact (by decide +kernel : valueOf (decimal 0 0 false) ≠ valueOf (decimal 1 0 false)) sameValue

example : allowedFlags (decimal 1 0 false) = accepted := one
example : ¬ ClassifyNumberTarget (fun _ _ => .ok (.Ok ())) := classifyRejectsConstantOk

#print axioms zero
#print axioms one
#print axioms tenPow37
#print axioms nines38
#print axioms tenPow38
#print axioms tenPowNeg38
#print axioms tenPowNeg39
#print axioms onePointOneTimesTenPowNeg38
#print axioms integer38
#print axioms integer39
#print axioms zeroPoint38
#print axioms onePoint38
#print axioms trailingZeros
#print axioms trailingZeroInFraction
#print axioms oneE38
#print axioms negativeOne
#print axioms negativeLowerBound
#print axioms negativeUnderflow
#print axioms negativeUpperBound
#print axioms negativeZero
#print axioms twoPrecisionViolations
#print axioms threeViolations
#print axioms extremeExponents
#print axioms storedCoefficientAbove38Digits
#print axioms maximumCoefficient
#print axioms integer38Fraction1
#print axioms extractedZero
#print axioms extractedFromExactZero
#print axioms extractedStoredNegativeZero
#print axioms extractedDiagnosticOrder
#print axioms okNotAllowed
#print axioms errorNotAllowed
#print axioms classifyRejectsConstantOk
#print axioms classifyRejectsConstantError
#print axioms fromExactRejectsConstantOk
#print axioms fromExactRejectsConstantError
#print axioms fromExactRejectsChangedValue

end Feelite.PublicClassificationChecks
