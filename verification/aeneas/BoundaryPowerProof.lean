import BoundaryPowerSpec
import BoundaryPowerPremises
import BoundaryExponentProof
import NumberConstructionProof
import PublicClassificationSpecEquivalence
import NarrowPower

namespace Feelite.BoundaryPowerProof

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec BoundaryCallerPremises
open BoundaryCommon (valueOf_eq)
open BoundaryPowerSpec (PowerTarget FinishTarget KindTarget holdsNumber numberValue requested Requests
  DirectValue DirectCompletion)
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

open feelite.number (WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef NarrowDecimal ExactDecimal FixedExactError)
open feelite.feelite_decnum.rounded_power (narrow_positive_integer_power)
open BoundaryFinalStatementTypes (PowerLibraryContracts)
open private narrow_value from DecimalStoredNumber

private theorem rounded_on_grid (s : ℕ) {m e : ℤ} (grid : -(s : ℤ) ≤ e) :
    let q := (m : ℚ) * (10 : ℚ) ^ e
    RoundedPowerDriver.Rounded s q q ∧
      (RoundedPowerDriver.Overflows s q ↔ (10 : ℚ) ^ 38 ≤ |q|) := by
  dsimp only
  let k : ℤ := m * 10 ^ (e + s).toNat
  have units : (m : ℚ) * 10 ^ e * 10 ^ s = (k : ℚ) := by
    dsimp [k]
    push_cast
    rw [mul_assoc, ← zpow_natCast (10 : ℚ) s, ← zpow_add₀ (by norm_num),
      ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  let q := (m : ℚ) * (10 : ℚ) ^ e
  have quantum : (k : ℚ) / 10 ^ s = q := by
    rw [← units, mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨⟨k, Or.inl ?_, quantum.symm⟩, ?_⟩
  · change |q * 10 ^ s - k| < 1 / 2
    rw [units, sub_self, abs_zero]
    norm_num
  · constructor
    · rintro (large | ⟨r, ⟨n, close, rfl⟩, large⟩)
      · exact large
      change |q * 10 ^ s - n| < 1 / 2 ∨
        (|q * 10 ^ s - n| = 1 / 2 ∧ Even n) at close
      rw [units, ← Int.cast_sub, ← Int.cast_abs] at close
      have bounded : ((|(k - n)| : ℤ) : ℚ) ≤ 1 / 2 :=
        close.elim (fun h => h.le) (fun h => h.1.le)
      have same : n = k := by
        by_contra different
        have minimum : 1 ≤ |k - n| := Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr (fun eq => different eq.symm)))
        have minimumRat : (1 : ℚ) ≤ (|(k - n)| : ℤ) := by exact_mod_cast minimum
        linarith
      simpa only [same, quantum] using large
    · exact Or.inl

private theorem fits_narrow (v : NarrowDecimal) (low : -38 ≤ v.exponent.val)
    (bound : |valueOf (RestatementView.toFixed (.Narrow v))| < (10 : ℚ) ^ 38) :
    DecimalStorage.Fits 76 (RestatementView.value (RestatementView.toFixed (.Narrow v))) := by
  let d := RestatementView.toFixed (.Narrow v)
  let m : ℤ := if v.negative then -(v.coefficient.val : ℤ) else v.coefficient.val
  have mantissa : m.natAbs = v.coefficient.val := by
    dsimp [m]
    split <;> simp
  have represent : valueOf d = (m : ℚ) * 10 ^ v.exponent.val := by
    rw [valueOf_eq, narrow_value]
    rfl
  rw [BoundaryFinalStatementTypes.storage_value_eq, represent]
  by_cases negative : v.exponent.val < 0
  · refine ⟨m, (-v.exponent.val).toNat, ?_, by omega, ?_⟩
    · rw [mantissa]
      exact v.coefficient.hBounds.trans (by decide)
    · rw [Int.toNat_of_nonneg (by omega), neg_neg]
  · let c : ℤ := m * 10 ^ v.exponent.val.toNat
    have exactValue : (c : ℚ) = valueOf d := by
      rw [represent]
      dsimp [c]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    refine ⟨c, 0, ?_, by decide, by rw [exactValue, represent]; simp⟩
    have mag : |(c : ℚ)| < (10 : ℚ) ^ 38 := by rwa [exactValue]
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at mag
    exact (show c.natAbs < 10 ^ 38 by exact_mod_cast mag).trans (by decide)

theorem direct_store (library : PowerLibraryContracts) (slots : WideSlots) (span : Span)
    (v : NarrowDecimal) (low : -38 ≤ v.exponent.val) (positive : 0 < v.coefficient.val)
    (normalized : v.coefficient.val % 10 ≠ 0) (within : |valueOf (RestatementView.toFixed (.Narrow v))| < (10 : ℚ) ^ 38) :
    ∃ n, feelite.eval.numeric.store_exact slots span (toStr "**") (.Narrow v) = .ok (.Ok n, slots) ∧
      DirectValue n (valueOf (RestatementView.toFixed (.Narrow v))) := by
  let d := RestatementView.toFixed (.Narrow v)
  have fit := fits_narrow v low within
  have contracts := library.storage.1 d
  have fitsI32 : -(2 ^ 31 : ℤ) ≤ d.exponent.val ∧ d.exponent.val < 2 ^ 31 := by
    change -(2 ^ 31 : ℤ) ≤ v.exponent.val ∧ v.exponent.val < 2 ^ 31
    refine ⟨by omega, ?_⟩
    have fit' : DecimalStorage.Fits 76 (valueOf d) := by
      rw [← BoundaryFinalStatementTypes.storage_value_eq]
      exact fit
    rw [valueOf_eq, narrow_value] at fit'
    have nonzero : (if d.negative then -(v.coefficient.val : ℤ) else (v.coefficient.val : ℤ)) ≠ 0 := by
      split <;> omega
    exact (DecimalStorage.exponent_lt nonzero fit').trans (by decide : (76 : ℤ) < 2 ^ 31)
  have narrow : SelectsNarrow d := ⟨rfl, rfl, fitsI32⟩
  have rational : DecimalStoredNumber.rational d = RestatementView.value d :=
    (valueOf_eq d).symm.trans (BoundaryFinalStatementTypes.storage_value_eq d).symm
  have library' : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (DecimalStorage.Fits 76 (DecimalStoredNumber.rational d)) := by
    rw [rational]
    exact contracts
  obtain ⟨classification, allowed, classified, someCase, _⟩ := DecimalStoredNumber.storage_selected d library'
  obtain ⟨selected, storedRun, _, select⟩ := someCase (rational.symm ▸ fit)
  obtain ⟨picked, eq, encoded, _, narrowIff⟩ :=
    NumberStorageProof.selected (contracts.exponent fit) d classification
  have eqPick := Result.ok_injective (eq.symm.trans select)
  subst picked
  obtain ⟨repr, rfl⟩ := narrowIff.mp narrow
  refine ⟨.Narrow repr, ?_, d, classification, narrow, trivial, classified, encoded, ?_, ?_⟩
  · unfold feelite.eval.numeric.store_exact
    change Std.bind (feelite.number.decimal_text.stored_narrow_number v) _ = _
    rw [DecimalStoredNumber.stored_narrow_eq v contracts.classification, storedRun, bind_ok]
    let callback := feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure
    let args : feelite.eval.numeric.store_exact.closure := (span, toStr "**")
    let selected : feelite.number.NumberStorage := .Narrow repr
    have choose : feelite.core.option.Option.ok_or_else callback (some selected) args =
        .ok (.Ok selected) := library.storage.2 callback (some selected) args
    change Std.bind (feelite.core.option.Option.ok_or_else callback (some selected) args) _ = _
    rw [choose]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, selected, NumberStorageProof.place.1,
      Std.uncurry_apply_pair]
  · change coefficientValue (stored (NumberStorageSpec.placeResult (.Narrow repr))).1.coefficient % 10 ≠ 0
    rw [encoded, NumberStorageProof.encoded_fields (contracts.exponent fit), narrow_value]
    exact normalized
  · change holdsNumber (NumberStorageSpec.placeResult (.Narrow repr)) (valueOf d)
    rw [encoded]
    unfold holdsNumber numberValue
    rw [NumberStorageProof.encoded_fields (contracts.exponent fit)]
    exact ⟨rfl, allowed⟩

private noncomputable def directResult (slots : WideSlots) (span : Span)
    (result : core.result.Result NarrowDecimal FixedExactError) : BoundaryPowerSpec.SlotOutcome PowerRequest :=
  match result with
  | .Err _ => do
    let err ← feelite.eval.numeric.range_overflow span (toStr "**")
    .ok (.Err err, slots)
  | .Ok v => do
    let (storedResult, out) ← feelite.eval.numeric.store_exact slots span (toStr "**") (.Narrow v)
    match storedResult with
    | .Ok n => .ok (.Ok (.Ready (some n)), out)
    | .Err failure => .ok (.Err failure, out)

private theorem signed_one_pow (negative : Bool) (n : ℕ) :
    (if negative then (-1 : ℚ) else 1) ^ n =
      (if negative && decide (n % 2 = 1) then (-1 : ℚ) else 1) := by
  cases negative
  · simp
  · rcases Nat.even_or_odd n with h | h
    · have even : n % 2 ≠ 1 := by rw [Nat.even_iff.mp h]; decide
      simp [even, h.neg_pow]
    · have odd : n % 2 = 1 := Nat.odd_iff.mp h
      simp [odd, h.neg_pow]

private theorem evaluated_direct (library : PowerLibraryContracts) (slots : WideSlots) (span : Span)
    (v : FixedExactDecimal) (n : U32) (scale : DecimalScale) (result : core.result.Result NarrowDecimal FixedExactError)
    (scaleBound : scale.val ≤ 38) (nonzero : coefficientValue v.coefficient ≠ 0)
    (reported : NarrowPower.Reports (coefficientValue v.coefficient) v.exponent.val v.negative n.val scale.val (some result)) :
    DirectCompletion (directResult slots span result) slots span scale.val (valueOf v ^ (n.val : ℤ)) := by
  obtain ⟨d, t, reduction, grid, resultAt⟩ := reported
  let e : ℤ := (v.exponent.val + (t : ℤ)) * (n.val : ℤ)
  let coeff := d ^ n.val
  let negative := v.negative && decide (n.val % 2 = 1)
  let m : ℤ := if negative then -(coeff : ℤ) else coeff
  have value : valueOf v ^ (n.val : ℤ) = (m : ℚ) * 10 ^ e := by
    have shift : (10 : ℚ) ^ t * 10 ^ v.exponent.val = (10 : ℚ) ^ (v.exponent.val + (t : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_comm]
    have base : valueOf v = (if v.negative then -1 else 1) *
        (d : ℚ) * (10 : ℚ) ^ (v.exponent.val + (t : ℤ)) := by
      rw [valueOf_eq, reduction, ← shift]
      cases v.negative <;> simp <;> ring
    have sign := signed_one_pow v.negative n.val
    change (if v.negative then (-1 : ℚ) else 1) ^ n.val =
      (if negative then (-1 : ℚ) else 1) at sign
    rw [zpow_natCast, base, mul_pow, mul_pow, ← zpow_natCast ((10 : ℚ) ^ _), ← zpow_mul, sign]
    cases h : negative <;> simp [m, h, coeff, e]
  have mag : |(m : ℚ) * 10 ^ e| = (d : ℚ) ^ n.val * 10 ^ e := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ e)]
    dsimp [m, coeff]
    split <;> push_cast <;> simp [abs_of_nonneg (by positivity : 0 ≤ (d : ℚ) ^ n.val)]
  rw [value]
  obtain ⟨exactRound, cutoff⟩ := rounded_on_grid scale.val (m := m) (e := e) grid
  rw [mag] at cutoff
  refine ⟨exactRound, ?_⟩
  cases result with
  | Err err => exact Or.inl ⟨cutoff.mpr resultAt, rfl⟩
  | Ok out =>
    obtain ⟨c, ex, neg, normalized, inRange⟩ := resultAt
    have outValue : valueOf (RestatementView.toFixed (.Narrow out)) = (m : ℚ) * 10 ^ e := by
      rw [valueOf_eq, narrow_value]
      change ((if out.negative then -(out.coefficient.val : ℤ) else (out.coefficient.val : ℤ) : ℤ) : ℚ) *
        10 ^ out.exponent.val = _
      rw [c, ex, neg]
    have absolute : |valueOf (RestatementView.toFixed (.Narrow out))| < (10 : ℚ) ^ 38 := by
      rwa [outValue, mag]
    have dpos : 0 < d := Nat.pos_of_ne_zero (fun zero => nonzero (by simp [reduction, zero]))
    have exponentLower : -38 ≤ out.exponent.val := by
      change -(scale.val : ℤ) ≤ e at grid
      change out.exponent.val = e at ex
      omega
    obtain ⟨number, run, fields⟩ := direct_store library slots span out exponentLower
      (by rw [c]; exact pow_pos dpos _) normalized absolute
    exact Or.inr ⟨fun h => inRange.not_ge (cutoff.mp h), number,
      by simp only [directResult, run, Std.uncurry_apply_pair, Std.bind_ok], outValue ▸ fields⟩

private theorem rejected_eq (slots : WideSlots) (span : Span) (base : Option Number) (e : Number)
    (scale : DecimalScale) (error : PowerDomainError)
    (run : feelite.eval.numeric.integer_power_exponent e = .ok (.Err error)) :
    feelite.eval.numeric.prepare_power slots span base (some e) scale =
      BoundaryPowerSpec.failedAt slots (feelite.eval.numeric.PowerDomainError.failure error span) := by
  simp only [feelite.eval.numeric.prepare_power, run, bind_ok, core.result.Result.map_err,
    feelite.eval.numeric.prepare_power.closure.Insts.CoreOpsFunctionFnOnceTuplePowerDomainErrorEvaluationFailure.call_once]
  refine (mapped _ _).trans ?_
  unfold BoundaryPowerSpec.failedAt
  refine congrArg _ (funext fun built => ?_)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private noncomputable def decided (slots : WideSlots) (span : Span) (b : FixedExactDecimal)
    (scale : DecimalScale) (val : IntegerExponent)
    (direct : Option (core.result.Result NarrowDecimal FixedExactError)) : BoundaryPowerSpec.SlotOutcome PowerRequest :=
  match val with
  | .Zero =>
    if coefficientValue b.coefficient = 0 then
      BoundaryPowerSpec.failedAt slots (feelite.eval.numeric.PowerDomainError.failure .ZeroZero span)
    else do
      let n ← feelite.number.Number.from_u64 1#u64
      .ok (.Ok (.Ready (some n)), slots)
  | .Nonzero m inverse =>
    match if inverse then none else direct with
    | some result => directResult slots span result
    | none =>
      if coefficientValue b.coefficient ≠ 0 then
        .ok (.Ok (.Certify {
          base := { b with negative := false }
          power := m
          scale
          inverse
          negative := b.negative && ((m &&& 1#u32) != 0#u32) }), slots)
      else if inverse then
        BoundaryPowerSpec.failedAt slots (feelite.eval.numeric.PowerDomainError.failure .ZeroNegative span)
      else do
        let n ← feelite.number.Number.from_u64 0#u64
        .ok (.Ok (.Ready (some n)), slots)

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

private theorem accepted_eq (power : PowerContracts) (slots : WideSlots) (span : Span) (b e : Number)
    (scale : DecimalScale) (val : IntegerExponent) (operand : ExactDecimalRef)
    (direct : Option (core.result.Result NarrowDecimal FixedExactError))
    (run : feelite.eval.numeric.integer_power_exponent e = .ok (.Ok val))
    (read : feelite.number.Number.exact_operand b = .ok (stored b).1)
    (refer : feelite.number.Number.exact_operand_ref b = .ok operand)
    (empty : operand.coefficient.val = [] ↔ coefficientValue (stored b).1.coefficient = 0)
    (trial : ∀ m, val = .Nonzero m false → narrow_positive_integer_power operand m scale = .ok direct) :
    feelite.eval.numeric.prepare_power slots span (some b) (some e) scale =
      decided slots span (stored b).1 scale val direct := by
  simp only [decided, feelite.eval.numeric.prepare_power, run, bind_ok, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases val with
  | Zero =>
    have isZero : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.is_zero operand =
        .ok (decide (coefficientValue (stored b).1.coefficient = 0)) := by
      simp [feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.is_zero, core.slice.Slice.is_empty, empty]
    simp only [refer, isZero, bind_ok, decide_eq_true_eq]
    split <;> rfl
  | Nonzero m inverse =>
    cases inverse
    · simp only [Bool.false_eq_true, ↓reduceIte, refer, bind_ok, trial m rfl]
      cases direct with
      | none =>
        rw [read, bind_ok, magnitude_eq power, bind_ok]
        by_cases zero : coefficientValue (stored b).1.coefficient = 0
        · simp [zero]
        · cases (stored b).1.negative <;>
            simp [zero, feelite.feelite_decnum.rounded_power.PowerExponent.get, lift]
      | some direct =>
        cases direct with
        | Err _ => rfl
        | Ok direct =>
          unfold directResult
          let insert := feelite.eval.numeric.store_exact slots span (toStr "**") (.Narrow direct)
          change Std.bind insert _ = Std.bind insert _
          apply congrArg (Std.bind insert)
          funext p
          rcases p with ⟨result, out⟩
          cases result <;> simp [Std.uncurry_apply_pair, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    · simp only [↓reduceIte, read, bind_ok, magnitude_eq power, bind_ok]
      by_cases zero : coefficientValue (stored b).1.coefficient = 0
      · simp [zero]
        rfl
      · cases (stored b).1.negative <;>
          simp [zero, feelite.feelite_decnum.rounded_power.PowerExponent.get, lift]

private theorem narrow_empty (r : ExactDecimalRef) (m : U32) (s : DecimalScale)
    (empty : r.coefficient.val = []) :
    narrow_positive_integer_power r m s = .ok none := by
  have len : r.coefficient.length = 0 := by
    change r.coefficient.val.length = 0
    rw [empty]
    rfl
  simp only [narrow_positive_integer_power, feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.parts,
    bind_ok, Std.uncurry_apply_pair, Slice.len_val, len]

theorem holds : BoundaryFinalStatementTypes.power := by
  intro integers std library slots span base exponent scale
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
  refine ⟨fun none => rejected_eq slots span base e scale _ (fractional none),
    fun k found big => rejected_eq slots span base e scale _ (large k found big),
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
  have search : BoundaryFinalStatementTypes.OperandSearch := integers.rPositionHolds
  have numberSearch := BoundaryFinalStatementTypes.operand_of_search search b (fun hn => readsBase.resolve_left hn)
  have rawSearch : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition := by
    intro it start _ index rest found
    exact feelite.Feelite.DivisionWordSearch.premise search it start index rest found
  obtain ⟨ref, refer, expRef, signRef, coRef, empty⟩ :=
    NarrowPower.operand_fields rawSearch (stored b).1
  have refer := numberSearch.trans refer
  have wordPositive (nonempty : ref.coefficient.val ≠ []) :
      0 < feelite.Feelite.DivisionCorePremises.wordsValue ref.coefficient.val :=
    Nat.pos_of_ne_zero (fun zero => nonempty (empty.mpr (coRef.symm.trans zero)))
  obtain ⟨direct, tried, report⟩ :
      ∃ o, (∀ m, val = .Nonzero m false → narrow_positive_integer_power ref m scale = .ok o) ∧
        (∀ m, val = .Nonzero m false → NarrowPower.Reports
          (coefficientValue (stored b).1.coefficient) (stored b).1.exponent.val (stored b).1.negative m.val scale.val o) := by
    rcases shape with ⟨_, rfl⟩ | ⟨kNonzero, m, rfl, magnitude⟩
    · refine ⟨none, ?_, ?_⟩ <;> (intro _ h; cases h)
    · by_cases negative : k < 0
      · simp only [decide_eq_true negative]
        refine ⟨none, ?_, ?_⟩ <;> (intro _ h; cases h)
      · have positive : 0 < m.val := by have := abs_pos.2 kNonzero; omega
        obtain ⟨out, tried, report⟩ := NarrowPower.narrow library.trailingZeros library.scale ref m scale positive wordPositive
        simp only [decide_eq_false negative, feelite.eval.numeric.IntegerExponent.Nonzero.injEq, and_true]
        refine ⟨out, fun a eq => eq ▸ tried, fun a eq => ?_⟩
        subst a
        simpa only [← coRef, ← expRef, ← signRef] using report
  rw [accepted_eq power slots span b e scale val ref direct run
    (read_fields b (fun hn => readsBase.resolve_left hn)) refer empty tried]
  have zero_iff : value (stored b) = 0 ↔ coefficientValue (stored b).1.coefficient = 0 :=
    value_zero_iff (stored b).1
  refine ⟨fun x0 k0 => ?_, fun x0 negative => ?_, fun x0 positive => ?_, fun x1 k0 => ?_,
    fun x1 k1 scaleBound => ?_⟩
  · rcases shape with ⟨_, rfl⟩ | ⟨k1, _⟩
    · simp [decided, zero_iff.mp x0]
    · exact absurd k0 k1
  · rcases shape with ⟨k0, _⟩ | ⟨_, m, rfl, _⟩
    · omega
    · simp [decided, negative, zero_iff.mp x0]
  · rcases shape with ⟨k0, _⟩ | ⟨_, m, rfl, _⟩
    · omega
    · have notNeg : ¬ k < 0 := by omega
      have none := narrow_empty ref m scale (empty.mpr (zero_iff.mp x0))
      have eq := Result.ok_injective ((tried m (by simp [notNeg])).symm.trans none)
      obtain ⟨n, built, stored⟩ := unsigned 0#u64
      exact ⟨n, by simp [decided, eq, notNeg, zero_iff.mp x0, built], by simpa using stored⟩
  · rcases shape with ⟨_, rfl⟩ | ⟨k1, _⟩
    · obtain ⟨n, built, resultHolds⟩ := unsigned 1#u64
      have notzero : coefficientValue (stored b).1.coefficient ≠ 0 := fun z => x1 (zero_iff.mpr z)
      exact ⟨n, by simp [decided, notzero, built], by simpa using resultHolds⟩
    · exact absurd k0 k1
  · rcases shape with ⟨k0, _⟩ | ⟨_, m, rfl, magnitude⟩
    · exact absurd k0 k1
    let request : PowerOperands := {
      base := { (stored b).1 with negative := false }
      power := m
      inverse := decide (k < 0)
      negative := (stored b).1.negative && ((m &&& 1#u32) != 0#u32)
      scale }
    have requests : Requests request (numberValue (stored b) ^ k) scale := by
      refine ⟨?_, ?_, ?_, rfl, ?_⟩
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

    have baseNonzero : coefficientValue (stored b).1.coefficient ≠ 0 := fun z => x1 (zero_iff.mpr z)
    by_cases negative : k < 0
    · exact Or.inl ⟨request, by simp [decided, negative, baseNonzero, request], requests⟩
    · cases direct with
      | none => exact Or.inl ⟨request, by simp [decided, negative, baseNonzero, request], requests⟩
      | some result =>
        have kpos : 0 < k := by omega
        have eq : (m.val : ℤ) = k := magnitude.trans (abs_of_nonneg (by omega))
        refine Or.inr ⟨kpos, ?_⟩
        have post := evaluated_direct library slots span (stored b).1 m scale result scaleBound baseNonzero
          (report m (by simp [negative]))
        simpa only [eq, decided, decide_eq_false negative, Bool.false_eq_true, ↓reduceIte, numberValue] using post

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

namespace Feelite.BoundaryProof

theorem power_holds : BoundaryFinalStatementTypes.power := BoundaryPowerProof.holds
theorem finish_holds : BoundaryFinalStatementTypes.finish := BoundaryPowerProof.finish_holds
theorem kind_holds : BoundaryFinalStatementTypes.kind := BoundaryPowerProof.kind_holds

#print axioms power_holds
#print axioms finish_holds
#print axioms kind_holds

end Feelite.BoundaryProof
