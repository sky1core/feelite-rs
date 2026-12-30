import DivisionFinish
import DivisionQuantumModelArithmetic
import Mathlib.Algebra.Order.Field.Power

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum feelite_decnum.fixed_division
open private hasStop from DivisionCorePremises

noncomputable def finishQuantumResult (r : QuantumResult) (mode : wide.QuantumRounding) (negative : Bool) :
    Result RawDivisionResult :=
  match r with
  | .Ok packet => wide.finish_rounded_quantum Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient packet mode negative
  | .Err e => .ok (.Err e)

def tickCapacity (mode : wide.QuantumRounding) : Nat :=
  match mode with
  | .HalfEven => 10 ^ 76
  | _ => capacity

def exceedsTicks (limit : Nat) (quantum : Int) (input value : ℚ) : Prop :=
  input ≠ value ∧ (limit : ℚ) * (10 : ℚ) ^ quantum ≤ |value|

def roundedAt (limit : Nat) (quantum : Int) (input value : ℚ) (out : RawDivisionResult) : Prop :=
  (exceedsTicks limit quantum input value → out = .Err .Unrepresentable) ∧
  (¬ exceedsTicks limit quantum input value → RoundedResultFor value out)

def outsideRoundingRange (kind : CompactDivisionKind) (q : ℚ) : Prop :=
  match kind with
  | .Exact => False
  | .Floor | .Ceil => exceedsTicks capacity 0 q (requiredValue kind q)
  | .HalfEven scale => exceedsTicks (10 ^ 76) (-(scale.val : Int)) q (requiredValue kind q)

def checkedQuotient (a b : FixedExactDecimal) (kind : CompactDivisionKind)
    (r : DivisionResult) : Prop :=
  let exceeded := outsideRoundingRange kind (exactValue a / exactValue b)
  (exceeded → r = .Err .Unrepresentable) ∧ (¬ exceeded → AllowedResult a b kind r)

def divisionWithRoundingRange (kernel : Kernel) : Prop :=
  ∀ a b kind, InDomain kind → ∃ result,
    kernel a b kind = .ok result ∧ checkedQuotient a b kind (DivisionSpec.resultView result)

private theorem tick_test {p r d : Nat} {exponent quantum : Int} {x y : ℚ}
    (mode : wide.QuantumRounding) (negative : Bool)
    (hd : 0 < d) (hr : r < d) (stop : quantum = exponent ∨ r = 0)
    (scaled : x = ((p : ℚ) + (r : ℚ) / (d : ℚ)) * (10 : ℚ) ^ exponent)
    (output : y = decimalValue (signedCoefficient (p + incrementUnits mode p r d) negative) exponent) :
    exceedsTicks (tickCapacity mode) quantum (if negative then -x else x) y ↔
      r ≠ 0 ∧ tickCapacity mode ≤ p + incrementUnits mode p r d := by
  rw [exceedsTicks, scaled, output, decimalValue_eq]
  by_cases zero : r = 0
  · subst r
    cases negative <;> simp [incrementUnits_exact, signedCoefficient]
  have e := stop.resolve_right zero
  subst quantum
  have frac : 0 < (r : ℚ) / d := div_pos (by exact_mod_cast Nat.pos_of_ne_zero zero)
    (by exact_mod_cast hd)
  have hi : (r : ℚ) / d < 1 :=
    (div_lt_one (show (0 : ℚ) < d by exact_mod_cast hd)).mpr (by exact_mod_cast hr)
  let z := p + incrementUnits mode p r d
  have near : z = p ∨ z = p + 1 := by
    have := incrementUnits_le mode p r d
    dsimp only [z]
    omega
  have diff : (p : ℚ) + (r : ℚ) / d ≠ z := by
    rcases near with hz | hz <;> rw [hz] <;> push_cast <;> linarith
  have power : 0 < (10 : ℚ) ^ exponent := zpow_pos (by norm_num) _
  have mag : (p + (r : ℚ) / d) * (10 : ℚ) ^ exponent ≠ (z : ℚ) * (10 : ℚ) ^ exponent :=
    fun h => diff (mul_right_cancel₀ power.ne' h)
  have limit : (tickCapacity mode : ℚ) * (10 : ℚ) ^ exponent ≤ (z : ℚ) * (10 : ℚ) ^ exponent ↔
      tickCapacity mode ≤ z := by rw [mul_le_mul_iff_left₀ power, Nat.cast_le]
  change ((if negative then -_ else _) ≠ ((signedCoefficient z negative : Int) : ℚ) * _ ∧ _) ↔
    r ≠ 0 ∧ tickCapacity mode ≤ z
  have positive : 0 ≤ (z : ℚ) * (10 : ℚ) ^ exponent := mul_nonneg (Nat.cast_nonneg _) power.le
  cases negative <;>
    simp [signedCoefficient, zero, neg_mul, mag, abs_of_nonneg positive, limit, ← show z = p + _ from rfl]

private theorem quantum_finish_plain {p r d : Nat} {exponent quantum : Int}
    {packet : wide.QuantumQuotient Uint256} {x target : ℚ}
    (hm : QuantumResultMatches (some ⟨p, exponent, compare (2 * r) d, r != 0⟩) (.Ok packet))
    (c : Contracts) (mode : wide.QuantumRounding) (negative : Bool)
    (domain : ExponentInNormalizeDomain exponent)
    (hd : 0 < d) (hr : r < d) (stop : quantum = exponent ∨ r = 0)
    (scaled : x = ((p : ℚ) + (r : ℚ) / (d : ℚ)) * (10 : ℚ) ^ exponent)
    (value : target = decimalValue (signedCoefficient (p + incrementUnits mode p r d) negative) exponent) :
    ∃ out, wide.finish_rounded_quantum Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient packet mode negative = .ok out ∧
      roundedAt (tickCapacity mode) quantum (if negative then -x else x) target out := by
  obtain ⟨hn, he, hmid, hinexact⟩ := hm
  change coefficientValue packet.coefficient = p at hn
  change packet.exponent.val = exponent at he
  change packet.midpoint = compare (2*r) d at hmid
  change packet.inexact = (r != 0) at hinexact
  have inc : (packetIncrement packet mode).toNat = incrementUnits mode p r d := by
    simp only [packetIncrement, hn, hmid, hinexact, incrementUnits]
  have test := tick_test mode negative hd hr stop scaled value
  by_cases fit : withinLimit mode packet.inexact
      (coefficientValue packet.coefficient + (packetIncrement packet mode).toNat) = true
  · obtain ⟨out, run, post⟩ := finish_accepted c packet mode negative (he.symm ▸ domain)
      fit target (by rwa [hn, he, inc])
    refine ⟨out, run, fun excess => ?_, fun _ => post⟩
    obtain ⟨nz, large⟩ := test.mp excess
    rw [hn, inc, hinexact] at fit
    have hcap : capacity ≤ p + incrementUnits mode p r d := by
      cases mode with
      | TowardZero | AwayFromZero => exact large
      | HalfEven =>
        simp [withinLimit, nz] at fit
        exact False.elim (Nat.not_le_of_lt fit large)
    have bound := coefficientValue_lt packet.coefficient
    rw [hn] at bound
    have step := incrementUnits_le mode p r d
    have eq : p + incrementUnits mode p r d = capacity := by omega
    have no : ¬ FitsStorage target := by
      rw [value, eq]
      exact cannot_store_wide_prefix (cut := 0) (by decide) (by decide)
    have correct := post.1
    cases out with
    | Ok stored => exact False.elim (no ((stored_iff_fits _).mp ⟨toFixed stored, correct⟩))
    | Err e => cases e <;> first | rfl | exact False.elim correct
  · have rejected : wide.finish_rounded_quantum Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient packet mode negative =
        .ok (.Err .Unrepresentable) := by
      rw [finish_packet_equation c, ite_eq_right fit]
    rw [hn, inc, hinexact] at fit
    have large : r ≠ 0 ∧ tickCapacity mode ≤ p + incrementUnits mode p r d := by
      cases mode with
      | TowardZero | AwayFromZero => exact False.elim (fit rfl)
      | HalfEven =>
        refine ⟨fun zero => fit (by rw [zero]; rfl), Nat.le_of_not_gt ?_⟩
        intro small
        change p + incrementUnits .HalfEven p r d < 10 ^ 76 at small
        apply fit
        simp only [withinLimit, decide_eq_true small, Bool.or_true]
    exact ⟨_, rejected, fun _ => rfl, fun h => False.elim (h (test.mpr large))⟩

private theorem first_exact_wide {a b steps stop : Nat}
    (ha : a < capacity)
    (first : ∀ i, i < stop → ¬ (i = steps ∨ quotientRemainder a b i = 0))
    (large : capacity ≤ quotientPrefix a b stop)
    (exactRem : quotientRemainder a b stop = 0) :
    quotientPrefix a b stop % 10 ≠ 0 := by
  cases stop with
  | zero =>
    have low : quotientPrefix a b 0 < capacity := by
      simpa [quotientPrefix] using (Nat.div_le_self a b).trans_lt ha
    exact False.elim (low.not_ge large)
  | succ i =>
    intro tail
    apply first i (Nat.lt_succ_self i)
    right
    have div := Nat.div_add_mod (a * 10 ^ (i+1)) b
    change a * 10 ^ (i+1) % b = 0 at exactRem
    change b * quotientPrefix a b (i+1) + _ = _ at div
    rw [exactRem, Nat.add_zero] at div
    have split := Nat.div_add_mod (quotientPrefix a b (i+1)) 10
    rw [tail, Nat.add_zero] at split
    have eq : a * 10 ^ i = b * (quotientPrefix a b (i+1) / 10) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 10 by decide)
      calc
        _ = a * 10 ^ (i + 1) := by rw [Nat.mul_assoc, pow_succ]
        _ = b * quotientPrefix a b (i + 1) := div.symm
        _ = b * (10 * (quotientPrefix a b (i + 1) / 10)) := congrArg (b * ·) split.symm
        _ = _ := by ring
    unfold quotientRemainder
    rw [eq, Nat.mul_mod_right]

private theorem quantum_finish_fields (c : Contracts) (n d : Uint256) (delta quantum : I128)
    (domain : InQuantumDomain n d delta.val quantum.val)
    (mode : wide.QuantumRounding) (negative : Bool) (value : ℚ)
    (rounds : RoundAt mode quantum.val negative
      (scaledRatio (coefficientValue n) (coefficientValue d) delta.val false) value)
    (r : QuantumResult)
    (hmatch : QuantumResultMatches
      (quantumFields (coefficientValue n) (coefficientValue d) delta.val quantum.val) r) :
    ∃ out, finishQuantumResult r mode negative = .ok out ∧ roundedAt (tickCapacity mode) quantum.val
      (if negative then -scaledRatio (coefficientValue n) (coefficientValue d) delta.val false
       else scaledRatio (coefficientValue n) (coefficientValue d) delta.val false) value out := by
  let a := coefficientValue n
  let b := coefficientValue d
  let e := delta.val
  let t := quantum.val
  have hd : 0 < b := domain.2.1
  obtain ⟨_, _, dl, dh, tl, th⟩ := domain
  by_cases less : e < t
  · let divisor := b * 10 ^ (t - e).toNat
    let fields : QuantumFields :=
      ⟨a / divisor, t, compare (2 * (a % divisor)) divisor, a % divisor != 0⟩
    have heq : quantumFields a b e t = some fields := by
      unfold quantumFields
      rw [ite_eq_left less]
    have hm : QuantumResultMatches (some fields) r := heq ▸ hmatch
    have hp : 0 < divisor := Nat.mul_pos hd (by positivity)
    have output := rounds (a / divisor) (a % divisor) divisor t hp (Nat.mod_lt _ hp)
      le_rfl (Or.inl rfl) (scaled_at_coarser_quantum hd less.le)
    have dx : ExponentInNormalizeDomain t := by unfold ExponentInNormalizeDomain; omega
    cases r with
    | Err err => exact False.elim hm
    | Ok packet =>
      exact quantum_finish_plain hm c mode negative dx hp (Nat.mod_lt _ hp)
        (Or.inl rfl) (scaled_at_coarser_quantum hd less.le) output
  · let steps := (e - t).toNat
    let stop := Nat.find (hasStop a b steps)
    let finalPrefix := quotientPrefix a b stop
    let rem := quotientRemainder a b stop
    let whereStop := e - (stop : Int)
    let endpoint := incrementUnits mode finalPrefix rem b
    have hstop : stop = steps ∨ rem = 0 := Nat.find_spec (hasStop a b steps)
    have hle : stop ≤ steps := Nat.find_min' (hasStop a b steps) (Or.inl rfl)
    have hsteps : (steps : Int) = e - t := Int.toNat_of_nonneg (by omega)
    have ge : t ≤ whereStop := by dsimp [whereStop]; omega
    have hr : rem < b := Nat.mod_lt _ hd
    have endpointValue : value = decimalValue (signedCoefficient (finalPrefix + endpoint) negative) whereStop :=
      rounds finalPrefix rem b whereStop hd hr ge (by
        rcases hstop with h | h
        · left
          dsimp [whereStop]
          omega
        · exact Or.inr h) (scaled_at_stream_position a b stop hd e)
    have erange : ExponentInNormalizeDomain whereStop := by
      unfold ExponentInNormalizeDomain
      dsimp [whereStop] at ge ⊢
      omega
    have stopEq : t = whereStop ∨ rem = 0 := by
      rcases hstop with ht | hr
      · left
        dsimp [whereStop]
        omega
      · exact Or.inr hr
    have scaled := scaled_at_stream_position a b stop hd e
    by_cases fits : finalPrefix < capacity
    · let fields : QuantumFields := ⟨finalPrefix, whereStop, compare (2 * rem) b, rem != 0⟩
      have heq : quantumFields a b e t = some fields := by
        unfold quantumFields
        rw [ite_eq_right less]
        change (if finalPrefix < capacity then some fields else none) = _
        rw [ite_eq_left fits]
      have hm : QuantumResultMatches (some fields) r := heq ▸ hmatch
      cases r with
      | Err err => exact False.elim hm
      | Ok packet =>
        exact quantum_finish_plain hm c mode negative erange hd hr stopEq scaled endpointValue
    · have heq : quantumFields a b e t = none := by
        unfold quantumFields
        rw [ite_eq_right less]
        change (if finalPrefix < capacity then _ else none) = _
        rw [ite_eq_right fits]
      have hm : QuantumResultMatches none r := heq ▸ hmatch
      have rejected : r = .Err .Unrepresentable := by
        cases r with
        | Ok packet => exact False.elim hm
        | Err err => cases err <;> first | rfl | exact False.elim hm
      subst r
      refine ⟨.Err .Unrepresentable, rfl, fun _ => rfl, fun small => roundedResultError _ ?_⟩
      have h0 : rem = 0 := by
        by_contra nz
        apply small
        apply (tick_test mode negative hd hr stopEq scaled endpointValue).mpr
        have bound : tickCapacity mode ≤ capacity := by cases mode <;> decide
        exact ⟨nz, bound.trans ((Nat.le_of_not_gt fits).trans (Nat.le_add_right _ _))⟩
      have noTail : finalPrefix % 10 ≠ 0 :=
        first_exact_wide (coefficientValue_lt n) (steps := steps)
          (fun i hi => Nat.find_min (hasStop a b steps) hi) (Nat.le_of_not_gt fits) h0
      have exactInc : endpoint = 0 := by dsimp [endpoint]; rw [h0, incrementUnits_exact]
      rw [endpointValue, exactInc, Nat.add_zero]
      apply cannot_store_wide_prefix (cut := 0)
      · simpa using Nat.le_of_not_gt fits
      · exact noTail

theorem quantum_quotient_correct (c : Contracts) (n d : Uint256) (delta quantum : I128)
    (domain : InQuantumDomain n d delta.val quantum.val)
    (mode : wide.QuantumRounding) (negative : Bool) (value : ℚ)
    (rounds : RoundAt mode quantum.val negative
      (scaledRatio (coefficientValue n) (coefficientValue d) delta.val false) value) :
    ∃ out, (do
      let r ← wide.quantum_quotient Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n d delta quantum
      finishQuantumResult r mode negative) = .ok out ∧ roundedAt (tickCapacity mode) quantum.val
      (if negative then -scaledRatio (coefficientValue n) (coefficientValue d) delta.val false
       else scaledRatio (coefficientValue n) (coefficientValue d) delta.val false) value out := by
  obtain ⟨r, hrun, hm⟩ := c.2.quantum n d delta quantum domain
  change wide.quantum_quotient Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n d delta quantum = .ok r at hrun
  rw [hrun, Std.bind_tc_ok]
  exact quantum_finish_fields c n d delta quantum domain mode negative value rounds r hm


private theorem result_scalar_eq_wide {ty : UScalarTy} (c : Contracts)
    (inst : wide.DivisionCoefficient (UScalar ty))
    (normalizes : NormalizePremise (fun n : UScalar ty => n.val)
      (fixed_exact.normalized.normalize
        inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst))
    (coefficient : UScalar ty) (exponent : I128) (negative : Bool)
    (domain : InNormalizeDomain exponent) (fits : coefficient.val < capacity) :
    wide.result inst coefficient exponent negative =
      wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
        (encode256 coefficient.val) exponent negative := by
  obtain ⟨scalar, scalarRun, _⟩ := normalizes.valueOrUnrepresentable coefficient exponent negative domain
  obtain ⟨wideResult, wideRun, _⟩ := c.2.normalize.valueOrUnrepresentable
    (encode256 coefficient.val) exponent negative domain
  have same := normalizes.result_eq_across c.2.normalize domain domain
    (by rw [coefficientValue_encode256 fits]) scalarRun wideRun
  change fixed_exact.normalized.normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization
    (encode256 coefficient.val) exponent negative = .ok wideResult at wideRun
  unfold wide.result
  rw [scalarRun, wideRun, same]
  cases wideResult <;> simp [core.result.Result.map_err,
    wide.result.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorCompactDivisionError.call_once]

private theorem scalar_finish_of_ticks {ty : UScalarTy} (c : Contracts)
    (inst : wide.DivisionCoefficient (UScalar ty))
    (normalizes : NormalizePremise (fun n : UScalar ty => n.val)
      (fixed_exact.normalized.normalize
        inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst))
    (packet : wide.QuantumQuotient (UScalar ty)) (mode : wide.QuantumRounding) (negative : Bool)
    (odd : inst.decimal_discardDiscardCoefficientInst.is_odd packet.coefficient =
      .ok (packet.coefficient.val % 2 != 0))
    (automatic : ∀ inc, inst.automatic_fits packet.coefficient inc = .ok true)
    (add : roundingIncrement mode packet.inexact packet.midpoint (packet.coefficient.val % 2 != 0) = true →
      ∃ next, inst.decimal_discardDiscardCoefficientInst.add_one packet.coefficient =
        .ok (next, false) ∧ next.val = packet.coefficient.val + 1)
    (domain : InNormalizeDomain packet.exponent)
    (wideCapacity : 2 ^ ty.numBits ≤ capacity) :
    let ticks := packet.coefficient.val + (roundingIncrement mode packet.inexact packet.midpoint
      (packet.coefficient.val % 2 != 0)).toNat
    ∃ r, wide.finish_rounded_quantum inst packet mode negative = .ok r ∧
      RoundedResultFor (normalizeInputValue ticks packet.exponent negative) r := by
  let inc := roundingIncrement mode packet.inexact packet.midpoint
    (packet.coefficient.val % 2 != 0)
  let addAndFinish : Result RawDivisionResult := do
    let (next, carry) ← inst.decimal_discardDiscardCoefficientInst.add_one packet.coefficient
    if carry then .ok (.Err .Unrepresentable)
    else wide.result inst next packet.exponent negative
  have body : wide.finish_rounded_quantum inst packet mode negative =
      (if inc then addAndFinish else wide.result inst packet.coefficient packet.exponent negative) := by
    unfold wide.finish_rounded_quantum
    cases hx : packet.inexact <;> cases mode <;> cases hm : packet.midpoint <;>
      simp [hx, hm, odd, automatic, round.half_even_increment, inc, roundingIncrement, addAndFinish]
  have normalize (output : UScalar ty) :
      ∃ r, wide.result inst output packet.exponent negative = .ok r ∧
        RoundedResultFor (normalizeInputValue output.val packet.exponent negative) r := by
    have fits := output.hBounds.trans_le wideCapacity
    rw [result_scalar_eq_wide c inst normalizes output packet.exponent negative domain fits]
    apply roundedResultAtNormalize c _ _ _ domain
    unfold normalizationValue normalizeInputValue signedCoefficient
    rw [coefficientValue_encode256 fits]
  change ∃ r, wide.finish_rounded_quantum inst packet mode negative = .ok r ∧
    RoundedResultFor (normalizeInputValue (packet.coefficient.val + inc.toNat) packet.exponent negative) r
  rw [body]
  cases h : inc with
  | false => simpa only [Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.add_zero] using normalize packet.coefficient
  | true =>
    obtain ⟨next, nextRun, nextVal⟩ := add h
    obtain ⟨r, run, post⟩ := normalize next
    refine ⟨r, ?_, ?_⟩
    · simp only [ite_true, addAndFinish, nextRun, Std.bind_ok]
      exact run
    · simpa only [nextVal, Bool.toNat_true] using post

private theorem scalar_odd {ty : UScalarTy} (x one zero : UScalar ty) (oneVal : one.val = 1)
    (zeroVal : zero.val = 0)
    (modeled : Result Bool) (run : modeled = .ok ((x &&& one) != zero)) :
    modeled = .ok (x.val % 2 != 0) := by
  rw [run]
  have flag : ((x &&& one) != zero) = (x.val % 2 != 0) := by
    have bits := UScalar.val_and x one
    rw [oneVal, Nat.and_one_is_mod] at bits
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne, UScalar.eq_equiv, bits, zeroVal]
  rw [flag]

theorem finish_word_of_ticks (c : Contracts) (packet : wide.QuantumQuotient U64)
    (mode : wide.QuantumRounding) (negative : Bool) (domain : InNormalizeDomain packet.exponent)
    (fits : roundingIncrement mode packet.inexact packet.midpoint (packet.coefficient.val % 2 != 0) = true →
      packet.coefficient.val + 1 < 2 ^ 64) :
    let ticks := packet.coefficient.val + (roundingIncrement mode packet.inexact packet.midpoint
      (packet.coefficient.val % 2 != 0)).toNat
    ∃ r, wide.finish_rounded_quantum U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      packet mode negative = .ok r ∧
      RoundedResultFor (normalizeInputValue ticks packet.exponent negative) r := by
  refine scalar_finish_of_ticks c _ c.2.normalize64 packet mode negative
    (scalar_odd _ 1#u64 0#u64 rfl rfl _ (by
      simp [U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd, Std.lift])) (fun _ => rfl) ?_ domain (by decide)
  intro increments
  let next := core.num.U64.wrapping_add packet.coefficient 1#u64
  refine ⟨next, ?_, ?_⟩
  · simp [U64.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one, Std.lift, next]
  change (core.num.U64.wrapping_add packet.coefficient 1#u64).val = _
  rw [core.num.U64.wrapping_add_val_eq]
  rw [UScalar.size_def]
  exact Nat.mod_eq_of_lt (fits increments)

theorem finish_double_word_of_ticks (c : Contracts) (packet : wide.QuantumQuotient U128)
    (mode : wide.QuantumRounding) (negative : Bool) (domain : InNormalizeDomain packet.exponent)
    (fits : roundingIncrement mode packet.inexact packet.midpoint (packet.coefficient.val % 2 != 0) = true →
      packet.coefficient.val + 1 < 2 ^ 128) :
    let ticks := packet.coefficient.val + (roundingIncrement mode packet.inexact packet.midpoint
      (packet.coefficient.val % 2 != 0)).toNat
    ∃ r, wide.finish_rounded_quantum U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      packet mode negative = .ok r ∧
      RoundedResultFor (normalizeInputValue ticks packet.exponent negative) r := by
  refine scalar_finish_of_ticks c _ c.2.normalize128 packet mode negative
    (scalar_odd _ 1#u128 0#u128 rfl rfl _ (by
      simp [U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.is_odd, Std.lift])) (fun _ => rfl) ?_ domain (by decide)
  intro increments
  let next := core.num.U128.wrapping_add packet.coefficient 1#u128
  refine ⟨next, ?_, ?_⟩
  · simp [U128.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.add_one, Std.lift, next]
  change (core.num.U128.wrapping_add packet.coefficient 1#u128).val = _
  rw [core.num.U128.wrapping_add_val_eq]
  rw [UScalar.size_def]
  exact Nat.mod_eq_of_lt (fits increments)

private theorem floorTicks_below {n d limit : Nat} (hd : 0 < d) (fit : n < limit) :
    n / d < limit ∧ (n % d ≠ 0 → n / d + 1 < limit) := by
  refine ⟨(Nat.div_le_self ..).trans_lt fit, ?_⟩
  intro nonzero
  have balance := Nat.mod_add_div n d
  have lower : n / d ≤ d * (n / d) := Nat.le_mul_of_pos_left _ hd
  omega

private theorem scalar_fields {width n d : Nat} {delta quantum : Int}
    (domain : InScalarQuantumDomain width n d delta quantum) (wide : 2 ^ width ≤ capacity) :
    ∃ (p r den : Nat) (e : Int),
      scalarQuantumFields width n d delta quantum = some ⟨p, e, compare (2*r) den, r != 0⟩ ∧
      0 < den ∧ r < den ∧ quantum ≤ e ∧ (quantum = e ∨ r = 0) ∧
      e ≤ max quantum delta ∧ p < 2 ^ width ∧ (r ≠ 0 → p + 1 < 2 ^ width) ∧
      (r = 0 → 0 < p) ∧
      scaledRatio n d delta false = ((p : ℚ) + (r : ℚ) / den) * (10 : ℚ) ^ e := by
  obtain ⟨hn, hd, _, _, _, _, _, scaledFits, _⟩ := domain
  by_cases less : delta < quantum
  · let den := d * 10 ^ (quantum - delta).toNat
    have denPositive : 0 < den := Nat.mul_pos hd (Nat.pow_pos (by decide))
    have nFits : n < 2 ^ width := by
      simpa [Int.toNat_of_nonpos (show delta - quantum ≤ 0 by omega)] using scaledFits
    obtain ⟨qFits, incFits⟩ := floorTicks_below denPositive nFits
    refine ⟨n / den, n % den, den, quantum, ?_, denPositive, Nat.mod_lt _ denPositive,
      le_rfl, Or.inl rfl, le_max_left .., qFits, incFits, ?_, scaled_at_coarser_quantum hd less.le⟩
    case refine_2 =>
      intro exactDiv
      have eq := Nat.div_add_mod n den
      rw [exactDiv] at eq
      by_contra! zero
      simp [Nat.eq_zero_of_le_zero zero] at eq
      omega
    have fields : quantumFields n d delta quantum =
        some ⟨n / den, quantum, compare (2 * (n % den)) den, n % den != 0⟩ := by
      rw [quantumFields, ite_eq_left less]
    simp [scalarQuantumFields, fields, Option.filter, qFits]
  · let steps := (delta - quantum).toNat
    let i := Nat.find (hasStop n d steps)
    have iLe : i ≤ steps := Nat.find_min' (hasStop n d steps) (Or.inl rfl)
    have terminal : i = steps ∨ quotientRemainder n d i = 0 := Nat.find_spec (hasStop n d steps)
    have past : ∀ j < i, quotientRemainder n d j ≠ 0 := by
      intro j early exactDiv
      exact (Nat.not_lt_of_ge (Nat.find_min' (hasStop n d steps) (Or.inr exactDiv))) early
    have exponentLe : (i : Int) ≤ delta - quantum := by omega
    have bound := (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) iLe)).trans_lt scaledFits
    obtain ⟨fits, incFits⟩ := floorTicks_below hd bound
    let p := quotientPrefix n d i
    let r := quotientRemainder n d i
    let exponent := delta - (i : Int)
    have reached : quantum = exponent ∨ r = 0 := by
      rcases terminal with done | exactDiv
      · left
        change quantum = delta - (i : Int)
        omega
      · exact Or.inr exactDiv
    have fields := Feelite.QuantumModelArithmetic.fields_at_fitting_stop n d i
      (Int.le_of_not_gt less) iLe terminal past (fits.trans_le wide)
    refine ⟨p, r, d, exponent, ?_, hd, Nat.mod_lt _ hd, by dsimp [exponent]; omega,
      reached, by dsimp [exponent]; omega, fits, incFits, ?_, scaled_at_stream_position n d i hd delta⟩
    case refine_2 =>
      intro exactDiv
      have eq := Nat.div_add_mod (n * 10 ^ i) d
      change n * 10 ^ i % d = 0 at exactDiv
      rw [exactDiv] at eq
      by_contra! zero
      change n * 10 ^ i / d ≤ 0 at zero
      simp [Nat.eq_zero_of_le_zero zero, hn.ne'] at eq
    simp [scalarQuantumFields, fields, Option.filter, p, r, exponent, quotientPrefix, fits]

private theorem normalization_padded {p p' : Nat} {e e' : Int} (negative : Bool)
    (order : e' ≤ e) (padded : p' = p * 10 ^ (e - e').toNat) :
    decimalValue (signedCoefficient p' negative) e' = decimalValue (signedCoefficient p negative) e := by
  rw [padded]
  have eSplit : e = e' + ((e - e').toNat : Int) := by omega
  conv_rhs => rw [decimalValue_eq, eSplit, zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast]
  rw [decimalValue_eq]
  cases negative <;> simp [signedCoefficient, Nat.cast_mul, Nat.cast_pow] <;> ring

private theorem scalar_rounded_correct {ty : UScalarTy}
    (inst : wide.DivisionCoefficient (UScalar ty)) (cap : 2 ^ ty.numBits ≤ 2 ^ 128)
    (quotient : ScalarQuantumPremise ty.numBits (fun n : UScalar ty => n.val) (wide.quantum_quotient inst))
    (finish : ∀ (packet : wide.QuantumQuotient (UScalar ty)) mode negative,
      InNormalizeDomain packet.exponent →
      (roundingIncrement mode packet.inexact packet.midpoint (packet.coefficient.val % 2 != 0) = true →
        packet.coefficient.val + 1 < 2 ^ ty.numBits) →
      let ticks := packet.coefficient.val + (roundingIncrement mode packet.inexact packet.midpoint
        (packet.coefficient.val % 2 != 0)).toNat
      ∃ r, wide.finish_rounded_quantum inst packet mode negative = .ok r ∧
        RoundedResultFor (normalizeInputValue ticks packet.exponent negative) r)
    (n d : UScalar ty) (delta quantum : I128) (mode : wide.QuantumRounding) (negative : Bool)
    (domain : InScalarQuantumDomain ty.numBits n.val d.val delta.val quantum.val)
    (target : ℚ) (rounds : RoundAt mode quantum.val negative (scaledRatio n.val d.val delta.val false) target) :
    ∃ out, wide.rounded inst n d delta quantum mode negative = .ok out ∧
      roundedAt (tickCapacity mode) quantum.val
        (if negative then -scaledRatio n.val d.val delta.val false
         else scaledRatio n.val d.val delta.val false) target out := by
  obtain ⟨p, r, den, exponent, fields, hd, hr, low, stop, high, _, incrementFits, pPositive, scaled⟩ :=
    scalar_fields domain (cap.trans (by decide))
  obtain ⟨packetResult, run, matched⟩ := quotient n d delta quantum domain
  rw [fields] at matched
  cases packetResult with
  | Err error => exact False.elim matched
  | Ok packet =>
    obtain ⟨eLe, padded, exactExponent, midpoint, inexact⟩ := matched
    change packet.exponent.val ≤ exponent at eLe
    change packet.coefficient.val = p * 10 ^ (exponent - packet.exponent.val).toNat at padded
    change ((r != 0) = true → packet.exponent.val = exponent) at exactExponent
    change packet.midpoint = compare (2 * r) den at midpoint
    change packet.inexact = (r != 0) at inexact
    let inc := roundingIncrement mode packet.inexact packet.midpoint (packet.coefficient.val % 2 != 0)
    have whenInexact (h : r ≠ 0) : packet.exponent.val = exponent ∧ packet.coefficient.val = p := by
      have equal := exactExponent (by simp [h])
      refine ⟨equal, ?_⟩
      simpa [equal] using padded
    have incrementBound (h : inc = true) : packet.coefficient.val + 1 < 2 ^ ty.numBits := by
      have nonzero : r ≠ 0 := by
        intro zero
        simp [inc, inexact, zero, roundingIncrement] at h
      rw [(whenInexact nonzero).2]
      exact incrementFits nonzero
    have gap : exponent - packet.exponent.val < 39 := by
      by_cases zero : r = 0
      · by_contra! large
        have power := Nat.pow_le_pow_right (by decide : 0 < (10 : Nat))
          (show 39 ≤ (exponent - packet.exponent.val).toNat by omega)
        have exceeds := power.trans (Nat.le_mul_of_pos_left _ (pPositive zero))
        have fits := packet.coefficient.hBounds.trans_le cap
        rw [padded] at fits
        exact (not_le_of_gt (show p * 10 ^ (exponent - packet.exponent.val).toNat < 10 ^ 39
          from fits.trans (by decide))) exceeds
      · rw [(whenInexact zero).1]
        omega
    have expDomain : InNormalizeDomain packet.exponent := by
      obtain ⟨_, _, dl, dh, ql, qh, _, _, _⟩ := domain
      unfold InNormalizeDomain
      omega
    obtain ⟨out, finished, post⟩ := finish packet mode negative expDomain incrementBound
    have value := rounds p r den exponent hd hr low stop scaled
    have normalized : normalizeInputValue (packet.coefficient.val + inc.toNat) packet.exponent negative = target := by
      by_cases zero : r = 0
      · simp only [zero, incrementUnits_exact, Nat.add_zero] at value
        have noInc : inc = false := by simp [inc, inexact, zero, roundingIncrement]
        rw [value, noInc]
        exact normalization_padded negative eLe padded
      · obtain ⟨exponentEq, coeffEq⟩ := whenInexact zero
        rw [value]
        simp only [normalizeInputValue, inc, inexact, midpoint, coeffEq, exponentEq,
          incrementUnits, signedCoefficient]
    refine ⟨out, ?_, ?_, fun _ => normalized ▸ post⟩
    · unfold wide.rounded
      rw [run, Std.bind_ok]
      simpa only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] using finished
    · intro excess
      obtain ⟨nz, over⟩ := (tick_test mode negative hd hr stop scaled value).mp excess
      have capLe : 2 ^ ty.numBits ≤ tickCapacity mode := cap.trans (by cases mode <;> decide)
      have incLe := incrementUnits_le mode p r den
      have fits := incrementFits nz
      omega

theorem rounded_word_correct (c : Contracts) (n d : U64) (delta quantum : I128)
    (mode : wide.QuantumRounding) (negative : Bool)
    (domain : InScalarQuantumDomain 64 n.val d.val delta.val quantum.val)
    (target : ℚ) (rounds : RoundAt mode quantum.val negative (scaledRatio n.val d.val delta.val false) target) :
    ∃ out, wide.rounded U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n d delta quantum mode negative = .ok out ∧
      roundedAt (tickCapacity mode) quantum.val
        (if negative then -scaledRatio n.val d.val delta.val false
         else scaledRatio n.val d.val delta.val false) target out :=
  scalar_rounded_correct _ (by decide) c.2.quantum64 (finish_word_of_ticks c)
    n d delta quantum mode negative domain target rounds

theorem rounded_double_word_correct (c : Contracts) (n d : U128) (delta quantum : I128)
    (mode : wide.QuantumRounding) (negative : Bool)
    (domain : InScalarQuantumDomain 128 n.val d.val delta.val quantum.val)
    (target : ℚ) (rounds : RoundAt mode quantum.val negative (scaledRatio n.val d.val delta.val false) target) :
    ∃ out, wide.rounded U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n d delta quantum mode negative = .ok out ∧
      roundedAt (tickCapacity mode) quantum.val
        (if negative then -scaledRatio n.val d.val delta.val false
         else scaledRatio n.val d.val delta.val false) target out :=
  scalar_rounded_correct _ (by decide) c.2.quantum128 (finish_double_word_of_ticks c)
    n d delta quantum mode negative domain target rounds

end Feelite.DivisionProof
