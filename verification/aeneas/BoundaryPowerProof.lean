import BoundaryPowerSpec
import BoundaryPowerPremises
import BoundaryExponentProof
import NumberConstructionProof
import PublicClassificationSpecEquivalence

namespace Feelite.BoundaryPowerProof

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec BoundaryCallerPremises
open BoundaryCommon (valueOf_eq)
open BoundaryPowerSpec (PowerTarget FinishTarget KindTarget holdsNumber numberValue requested Requests)
open BoundaryPowerPremises
open RestatementView (stored WideReads IsNarrow ValidSlots SelectsNarrow StoreValue Run)
open feelite.eval.numeric (PowerRequest PowerOperands)
open feelite.feelite_decnum (DecimalScale)
open PublicClassificationSpec (FixedExactDecimal coefficientValue valueOf)
open feelite.Feelite

private theorem signedValue_eq (d : FixedExactDecimal) :
    PublicClassificationSpecIndependent.signedValue d = valueOf d := by
  rw [valueOf_eq]
  unfold PublicClassificationSpecIndependent.signedValue PublicClassificationSpecIndependent.exactValue PublicClassificationSpecIndependent.valueOf
  rw [← PublicClassificationSpecIndependent.coefficientValue_eq]
  cases d.negative <;> simp

private theorem unsigned (x : U64) :
    ∃ n, feelite.number.Number.from_u64 x = .ok n ∧ holdsNumber n (x.val : ℚ) := by
  obtain ⟨n, run, stored, allowed⟩ := NumberConstructionProof.integers_holds.2 x
  refine ⟨n, run, (signedValue_eq _).symm.trans stored, ?_⟩
  exact (allowedResult_iff_signedValue (RestatementView.stored n).1
    (RestatementView.stored n).2).mpr (by rw [stored]; exact allowed)

private theorem value_zero_iff (v : FixedExactDecimal) :
    valueOf v = 0 ↔ coefficientValue v.coefficient = 0 := by
  rw [valueOf_eq]
  have ten : (10 : ℚ) ^ v.exponent.val ≠ 0 := zpow_ne_zero _ (by norm_num)
  cases v.negative <;> simp [ten]

private theorem magnitude_value (v : FixedExactDecimal) :
    valueOf { v with negative := false } = |valueOf v| := by
  rw [valueOf_eq, valueOf_eq]
  have ten : (0 : ℚ) < (10 : ℚ) ^ v.exponent.val := zpow_pos (by norm_num) _
  cases v.negative <;> simp [abs_mul, abs_of_pos ten]

private theorem negative_iff (v : FixedExactDecimal) (nonzero : valueOf v ≠ 0) :
    v.negative = true ↔ valueOf v < 0 := by
  have coefficient : coefficientValue v.coefficient ≠ 0 := fun h => nonzero ((value_zero_iff v).2 h)
  have positive : (0 : ℚ) < (coefficientValue v.coefficient : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero coefficient
  have ten : (0 : ℚ) < (10 : ℚ) ^ v.exponent.val := zpow_pos (by norm_num) _
  rw [valueOf_eq]
  cases v.negative
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, false_iff, not_lt]
    exact (mul_pos positive ten).le
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, true_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos positive) ten

private theorem magnitude_eq (power : PowerContracts) (v : FixedExactDecimal) :
    feelite.feelite_decnum.positive_decimal.PositiveDecimal.magnitude v =
      .ok (if coefficientValue v.coefficient ≠ 0 then some { v with negative := false }
        else none) := by
  unfold feelite.feelite_decnum.positive_decimal.PositiveDecimal.magnitude
  rw [power]
  simp

private theorem val_and_one (x : U32) : (x &&& 1#u32).val = x.val % 2 := by
  change (x.bv &&& (1 : BitVec 32)).toNat = x.bv.toNat % 2
  simp

private theorem odd_flag (m : U32) : ((m &&& 1#u32) != 0#u32) = decide (m.val % 2 = 1) := by
  have low := val_and_one m
  have small : m.val % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases odd : m.val % 2 = 1
  · rw [decide_eq_true odd, bne_iff_ne]
    intro same
    have zero : (m &&& 1#u32).val = 0 := by rw [same]; rfl
    omega
  · rw [decide_eq_false odd, bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (low.trans (show m.val % 2 = 0 by omega))

private theorem mapped {β : Type} (failure : Result Failure)
    (continuation : core.result.Result IntegerExponent Failure → Result β) :
    (do
      let mapped ← (do
        let built ← failure
        Result.ok (core.result.Result.Err built : core.result.Result IntegerExponent Failure))
      continuation mapped) = (do
      let built ← failure
      continuation (.Err built)) := by
  simp only [bind_assoc_eq, bind_tc_ok]
  rfl

/-- The value of `prepare_power` after the exponent was rejected. -/
private theorem rejected_eq (span : Span) (base : Option Number) (e : Number)
    (scale : DecimalScale) (error : PowerDomainError)
    (run : feelite.eval.numeric.integer_power_exponent e = .ok (.Err error)) :
    feelite.eval.numeric.prepare_power span base (some e) scale =
      failed (feelite.eval.numeric.PowerDomainError.failure error span) := by
  simp only [feelite.eval.numeric.prepare_power, run, bind_ok, core.result.Result.map_err,
    feelite.eval.numeric.prepare_power.closure.Insts.CoreOpsFunctionFnOnceTuplePowerDomainErrorEvaluationFailure.call_once]
  refine (mapped _ _).trans ?_
  unfold failed
  refine congrArg _ (funext fun built => ?_)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- What `prepare_power` returns for a number base and an accepted exponent. -/
private noncomputable def decided (span : Span) (b : FixedExactDecimal) (scale : DecimalScale)
    (val : IntegerExponent) : Result (Outcome PowerRequest) :=
  if coefficientValue b.coefficient ≠ 0 then
    match val with
    | .Zero => do
      let n ← feelite.number.Number.from_u64 1#u64
      .ok (.Ok (.Ready (some n)))
    | .Nonzero m inverse =>
      .ok (.Ok (.Certify {
        base := { b with negative := false }
        power := m
        scale
        inverse
        negative := b.negative && ((m &&& 1#u32) != 0#u32) }))
  else
    match val with
    | .Zero => failed (feelite.eval.numeric.PowerDomainError.failure .ZeroZero span)
    | .Nonzero _ inverse =>
      if inverse then
        failed (feelite.eval.numeric.PowerDomainError.failure .ZeroNegative span)
      else do
        let n ← feelite.number.Number.from_u64 0#u64
        .ok (.Ok (.Ready (some n)))

private theorem read_fields (n : Number) (h : ¬ IsNarrow n → WideReads) :
    feelite.number.Number.exact_operand n = .ok (stored n).1 := by
  cases n with
  | Narrow n =>
    obtain ⟨flags, e, coeff⟩ := n
    have words : ∃ lo hi, coeff.val = [lo, hi] := by
      have size : coeff.val.length = 2 := coeff.property
      match h : coeff.val with
      | lo :: hi :: tail =>
        have len := congrArg List.length h
        rw [size] at len
        simp only [List.length_cons] at len
        have empty : tail.length = 0 := by omega
        exact ⟨lo, hi, by rw [List.length_eq_zero_iff.mp empty]⟩
      | [] | [_] => simp [h] at size
    obtain ⟨lo, hi, hwords⟩ := words
    have index (i : Usize) (within : i.val < 2) :
        Array.index_usize coeff i = .ok ([lo, hi][i.val]'(by simpa using within)) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, hwords, List.getElem?_eq_getElem]
    cases flags <;>
      simp only [feelite.number.Number.exact_operand, feelite.number.NarrowNumber.exact_operand, feelite.number.NarrowFlags.negative,
        index 0#usize (by decide), index 1#usize (by decide), Std.lift, Std.bind_ok,
        stored, RestatementView.narrowFields, hwords, RestatementView.narrowNegative]
    all_goals rfl
  | Wide p =>
    unfold feelite.number.Number.exact_operand
    change Std.bind (RestatementView.deref p) _ = _
    rw [h (fun impossible => impossible) p, Std.bind_ok]
    rfl

private theorem accepted_eq (power : PowerContracts) (span : Span) (b e : Number)
    (scale : DecimalScale) (val : IntegerExponent)
    (run : feelite.eval.numeric.integer_power_exponent e = .ok (.Ok val))
    (read : feelite.number.Number.exact_operand b = .ok (stored b).1) :
    feelite.eval.numeric.prepare_power span (some b) (some e) scale = decided span (stored b).1 scale val := by
  unfold decided
  by_cases zero : coefficientValue (stored b).1.coefficient = 0
  · simp only [feelite.eval.numeric.prepare_power, run, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, read,
      magnitude_eq power, zero, ne_eq, not_true_eq_false, ↓reduceIte]
    cases val with
    | Zero => rfl
    | Nonzero m inverse => cases inverse <;> rfl
  · simp only [feelite.eval.numeric.prepare_power, run, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, read,
      magnitude_eq power, zero, ne_eq, not_false_eq_true, ↓reduceIte]
    cases val with
    | Zero => rfl
    | Nonzero m inverse =>
      cases negative : (stored b).1.negative <;>
        simp [feelite.feelite_decnum.rounded_power.PowerExponent.get, lift]

theorem holds : BoundaryFinalStatementTypes.power := by
  intro integers std span base exponent scale
  have power : PowerContracts := by
    intro v
    unfold feelite.feelite_decnum.positive_decimal.PositiveDecimal.new
    rw [NumberInputs.zero, ← PublicClassificationSpecIndependent.coefficientValue_eq]
    cases v.negative <;>
      simp [bind_ok, std.thenSomeHolds, BoundaryCallerPremises.thenSomeModel]
  dsimp only
  refine ⟨fun none => ?_, fun e some reads => ?_⟩
  · subst none
    rfl
  subst some
  have target := BoundaryExponentProof.holds integers std e reads
  obtain ⟨zero, nonzero, large, fractional⟩ := target
  refine ⟨fun none => rejected_eq span base e scale _ (fractional none),
    fun k found big => rejected_eq span base e scale _ (large k found big),
    fun k found bound => ?_⟩
  have accepted : ∃ val, feelite.eval.numeric.integer_power_exponent e = .ok (.Ok val) ∧
      ((k = 0 ∧ val = .Zero) ∨
        (k ≠ 0 ∧ ∃ m : U32, val = .Nonzero m (decide (k < 0)) ∧ (m.val : ℤ) = |k|)) := by
    by_cases hk : k = 0
    · subst hk
      exact ⟨_, zero (by simpa only [numberValue, BoundarySpec.value, Int.cast_zero] using found), Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨m, run, magnitude⟩ := nonzero k found hk bound
      exact ⟨_, run, Or.inr ⟨hk, m, rfl, magnitude⟩⟩
  obtain ⟨val, run, shape⟩ := accepted
  refine ⟨fun none => ?_, fun b some readsBase => ?_⟩
  · subst none
    simp only [feelite.eval.numeric.prepare_power, run, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch]
  subst some
  rw [accepted_eq power span b e scale val run (read_fields b (fun hn => readsBase.resolve_left hn))]
  unfold decided
  have zero_iff : value (stored b) = 0 ↔ coefficientValue (stored b).1.coefficient = 0 :=
    value_zero_iff (stored b).1
  refine ⟨fun x0 k0 => ?_, fun x0 negative => ?_, fun x0 positive => ?_, fun x1 k0 => ?_,
    fun x1 k1 => ?_⟩
  · rcases shape with ⟨_, rfl⟩ | ⟨k1, _⟩
    · rw [ite_eq_right (not_not.2 (zero_iff.1 x0))]
      rfl
    · exact absurd k0 k1
  · rcases shape with ⟨k0, _⟩ | ⟨_, m, rfl, _⟩
    · omega
    · rw [ite_eq_right (not_not.2 (zero_iff.1 x0))]
      simp [negative]
      rfl
  · rcases shape with ⟨k0, _⟩ | ⟨_, m, rfl, _⟩
    · omega
    · rw [ite_eq_right (not_not.2 (zero_iff.1 x0))]
      obtain ⟨n, built, stored⟩ := unsigned 0#u64
      refine ⟨n, by simp [not_lt.2 positive.le, built], ?_⟩
      simpa using stored
  · rcases shape with ⟨_, rfl⟩ | ⟨k1, _⟩
    · rw [ite_eq_left (fun h => x1 (zero_iff.2 h))]
      obtain ⟨n, built, stored⟩ := unsigned 1#u64
      refine ⟨n, by simp [built], ?_⟩
      simpa using stored
    · exact absurd k0 k1
  · rcases shape with ⟨k0, _⟩ | ⟨_, m, rfl, magnitude⟩
    · exact absurd k0 k1
    rw [ite_eq_left (fun h => x1 (zero_iff.2 h))]
    refine ⟨_, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · show 0 < valueOf { (stored b).1 with negative := false }
      rw [magnitude_value]
      exact abs_pos.2 x1
    · show 1 ≤ m.val
      have : (0 : ℤ) < |k| := abs_pos.2 k1
      omega
    · show m.val ≤ 999999999
      omega
    · show (if ((stored b).1.negative && ((m &&& 1#u32) != 0#u32)) = true then (-1 : ℚ) else 1) *
        valueOf { (stored b).1 with negative := false } ^
          (if decide (k < 0) = true then -(m.val : ℤ) else (m.val : ℤ)) = value (stored b) ^ k
      rw [magnitude_value, odd_flag]
      have exponent : (if decide (k < 0) = true then -(m.val : ℤ) else (m.val : ℤ)) = k := by
        rw [magnitude]
        by_cases sign : k < 0
        · rw [ite_eq_left (decide_eq_true sign), abs_of_neg sign, neg_neg]
        · rw [ite_eq_right (by simpa using sign), abs_of_nonneg (not_lt.1 sign)]
      rw [exponent]
      have parity : m.val % 2 = 1 ↔ Odd k := by
        rw [← Int.natAbs_odd, Nat.odd_iff]
        have : k.natAbs = m.val := by omega
        rw [this]
      change _ * |value (stored b)| ^ k = _
      by_cases below : value (stored b) < 0
      · have flag : (stored b).1.negative = true := (negative_iff (stored b).1 x1).2 below
        rw [flag, Bool.true_and, abs_of_neg below]
        by_cases odd : Odd k
        · rw [ite_eq_left (decide_eq_true (parity.2 odd)), Odd.neg_zpow odd]
          ring
        · rw [ite_eq_right (by simpa using fun h => odd (parity.1 h)),
            Even.neg_zpow (Int.not_odd_iff_even.1 odd), one_mul]
      · have flag : (stored b).1.negative = false := by
          cases h : (stored b).1.negative
          · rfl
          · exact absurd ((negative_iff (stored b).1 x1).1 h) below
        rw [flag, Bool.false_and, ite_eq_right (by decide), one_mul, abs_of_nonneg (not_lt.1 below)]

theorem finish_holds :
    PublicClassificationPremises.Contracts → FinishTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage := by
  intro domain slots span request precision report workspace rest made computed
  dsimp only
  simp only [feelite.eval.numeric.finish_integer_power, made, computed, bind_ok, Std.uncurry_apply_pair]
  cases report with
  | Overflow => rfl
  | NeedsMorePrecision => rfl
  | Value c e =>
    intro exponent valid v classification parts classified content
    simp only [feelite.number.Number.from_fixed, parts, bind_ok]
    obtain ⟨storage, select, encoded, fields, narrow⟩ :=
      NumberStorageProof.selected exponent v classification
    have classifiedSpec := classifyNumber_holds domain v.coefficient v.exponent
    obtain ⟨actual, allowed, result⟩ := classifiedSpec
    have sameClassification := Result.ok_injective (result.symm.trans classified)
    subst actual
    obtain ⟨d, madeParts, sameValue⟩ := NumberInputs.parts ⟨c, e, request.negative⟩
    have partsEq := Result.ok_injective (parts.symm.trans madeParts)
    subst d
    have numberHolds : holdsNumber (RestatementView.encode (v, classification))
        ((if request.negative then -1 else 1) * (coefficientValue c : ℚ) * (10 : ℚ) ^ e.val) := by
      unfold holdsNumber numberValue
      rw [NumberStorageProof.encoded_fields exponent]
      refine ⟨?_, allowed⟩
      rw [← signedValue_eq, sameValue, signedValue_eq, BoundaryCommon.valueOf_eq]
      cases request.negative <;> simp
    unfold feelite.number.Number.from_exact
    rw [classified, bind_ok, select, bind_ok]
    cases storage with
    | Narrow n =>
      rw [NumberStorageProof.place.1, bind_ok, Std.uncurry_apply_pair]
      exact ⟨fun r h => by
        cases Result.ok_injective h
        have encoded' : feelite.number.Repr.Narrow n = RestatementView.encode (v, classification) := encoded
        exact ⟨valid, fun _ => rfl, fun _ => ⟨_, rfl, encoded', by rwa [encoded']⟩⟩,
        fun _ => ⟨_, rfl⟩⟩
    | Wide w =>
      have wide : ¬ SelectsNarrow v := fun h => by
        obtain ⟨n, eq⟩ := narrow.mp h
        cases eq
      have wideFields : w = ⟨v, classification⟩ := by
        cases w
        cases fields
        rfl
      subst w
      obtain ⟨observes, returns⟩ := NumberStorageProof.place.2 (content wide) _ slots valid
      refine NumberStorageProof.run_map ⟨observes, fun h => returns (h.resolve_left wide)⟩ ?_
      rintro ⟨n, out⟩ ⟨rfl, outValid⟩
      have encoded' : feelite.number.Repr.Wide ⟨⟨v, classification⟩⟩ =
          RestatementView.encode (v, classification) := encoded
      exact ⟨outValid, fun h => (wide h).elim,
        fun _ => ⟨_, rfl, encoded', by rwa [encoded']⟩⟩

theorem kind_holds : KindTarget feelite.eval.numeric.division_kind :=
  fun _ => ⟨rfl, rfl, rfl, rfl⟩

end Feelite.BoundaryPowerProof
