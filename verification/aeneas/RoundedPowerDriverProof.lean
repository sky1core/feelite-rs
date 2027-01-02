import RoundedPowerDriverSpec
import BoundaryCommon
import PublicClassificationProof
import Mathlib.Data.Nat.Factorization.Basic

/-!
The hand-written loop `RoundedPowerDriver.drive` ends as `DriveTarget` requires, under the
premises on the kernel stage and on `PowerOperands::stage_bound`, the contracts of `core` for
the charge, and the premises of `eval::numeric::finish_integer_power`.

A stage whose kernel result is `NeedsMorePrecision` has fewer digits than the exact power of
the coefficient without its trailing zeros. The charge of the next stage then grows with the
square of its precision. On a 32-bit platform, a stage whose charge saturates cannot run
after a positive debit. On a 64-bit platform, the exact coefficient width bounds the
workspace for every stage, including the last doubling.
-/

namespace Feelite.RoundedPowerDriver

open Aeneas Aeneas.Std Result ControlFlow
open BoundarySpec (HalfEvenNearest)
open BoundaryCommon (valueOf_eq coefficient_lt)
open BoundaryPowerSpec
open RestatementView (ValidSlots Run SelectsNarrow StoreReturnsAt StoreValue)
open feelite.number (WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open PublicClassificationSpec (coefficientValue valueOf)

theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem usize_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]

/-! ## The charge -/

private theorem wide_work_value (std : CoreUnits) (wide : U128) :
    ∃ u, feelite.eval.wide_work_units wide = .ok u ∧
      u.val = if wide.val ≤ 77 then 0 else min ((wide.val / 64) ^ 2) Usize.max := by
  unfold feelite.eval.wide_work_units
  by_cases small : wide.val ≤ 77
  · have le : wide ≤ 77#u128 := by scalar_tac
    exact ⟨0#usize, by simp only [le, ↓reduceIte], by simp [small]⟩
  · have gt : ¬ wide ≤ 77#u128 := by scalar_tac
    simp only [gt, ↓reduceIte]
    obtain ⟨i, hi, iv⟩ := UScalar.div_spec wide (y := 64#u128) (by decide)
    change i.val = wide.val / 64 at iv
    simp only [hi, Std.bind_ok]
    by_cases fits : i.val ≤ Usize.max
    · obtain ⟨n, hn, nv⟩ := (std.narrow i).1 fits
      obtain ⟨r, hr, rv⟩ := std.mul n n
      simp only [hn, Std.bind_ok, Std.lift, core.result.Result.unwrap_or, hr]
      exact ⟨r, rfl, by simpa only [small, ↓reduceIte, pow_two, ← iv, ← nv] using rv⟩
    · obtain ⟨error, hn⟩ := (std.narrow i).2 (by omega)
      obtain ⟨r, hr, rv⟩ := std.mul core.num.Usize.MAX core.num.Usize.MAX
      have maxVal : (core.num.Usize.MAX).val = Usize.max := UScalar.ofNatCore_val_eq _
      simp only [hn, Std.bind_ok, Std.lift, core.result.Result.unwrap_or, hr]
      have square : Usize.max ≤ Usize.max * Usize.max := Nat.le_mul_self _
      have beyond : Usize.max ≤ (wide.val / 64) ^ 2 :=
        (by omega : Usize.max ≤ wide.val / 64).trans (by simpa [pow_two] using Nat.le_mul_self (wide.val / 64))
      exact ⟨r, rfl, by simpa only [small, ↓reduceIte, maxVal, min_eq_right square, min_eq_right beyond] using rv⟩

/-! ## Signs -/

theorem nearest_neg {x : ℚ} {n : ℤ} (h : HalfEvenNearest x n) : HalfEvenNearest (-x) (-n) := by
  unfold HalfEvenNearest at *
  have same : |-x - ((-n : ℤ) : ℚ)| = |x - (n : ℚ)| := by
    rw [Int.cast_neg, ← neg_sub', abs_neg]
  rw [same]
  rcases h with h | ⟨h, even⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, even.neg⟩

theorem rounded_neg {s : ℕ} {q r : ℚ} (h : Rounded s q r) : Rounded s (-q) (-r) := by
  obtain ⟨n, near, eq⟩ := h
  refine ⟨-n, ?_, ?_⟩
  · rw [neg_mul]
    exact nearest_neg near
  · rw [eq, Int.cast_neg, neg_div]

theorem overflows_neg {s : ℕ} {q : ℚ} (h : Overflows s q) : Overflows s (-q) := by
  rcases h with h | ⟨r, hr, big⟩
  · exact Or.inl (by rwa [abs_neg])
  · exact Or.inr ⟨-r, rounded_neg hr, by rwa [abs_neg]⟩

/-- The base of a request has a nonzero coefficient, and the request denotes the exact power
of its magnitude with the sign of the request. -/
theorem request_facts {r : PowerOperands} {q : ℚ} {scale : DecimalScale}
    (h : Requests r q scale) :
    0 < coefficientValue r.base.coefficient ∧
      q = (if r.negative then -1 else 1) * exactPower r.base r.power r.inverse := by
  obtain ⟨positive, -, -, -, denotes⟩ := h
  have ten : (0 : ℚ) < (10 : ℚ) ^ r.base.exponent.val := zpow_pos (by norm_num) _
  have value : valueOf r.base =
      (coefficientValue r.base.coefficient : ℚ) * (10 : ℚ) ^ r.base.exponent.val ∧
      0 < coefficientValue r.base.coefficient := by
    have eq := valueOf_eq r.base
    rw [eq] at positive
    cases sign : r.base.negative
    · rw [sign] at eq positive
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast] at eq positive
      refine ⟨eq, ?_⟩
      have : (0 : ℚ) < (coefficientValue r.base.coefficient : ℚ) :=
        (mul_pos_iff_of_pos_right ten).mp positive
      exact_mod_cast this
    · rw [sign] at positive
      simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast] at positive
      have nonneg : (0 : ℚ) ≤ (coefficientValue r.base.coefficient : ℚ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg nonneg ten.le]
  refine ⟨value.2, ?_⟩
  rw [← denotes]
  unfold requested exactPower
  rw [value.1]
  cases r.inverse
  · simp only [Bool.false_eq_true, ↓reduceIte, zpow_natCast]
  · simp only [↓reduceIte, zpow_neg, zpow_natCast]

/-! ## The workspace -/

private theorem workspace_returns : workspace_spec := by
  intro p h
  have one : (1#usize).val = 1 := rfl
  have five : (5#usize).val = 5 := rfl
  obtain ⟨i, hi, iv⟩ := checked (Usize.add_spec (x := p) (y := 1#usize) (by rw [one]; omega))
  rw [one] at iv
  obtain ⟨size, hsize, sv⟩ := checked (Usize.mul_spec (x := 5#usize) (y := i)
    (by rw [five, iv]; exact h))
  rw [five, iv] at sv
  obtain ⟨v, hv, -, len⟩ := checked
    (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 size rfl)
  refine ⟨{ precision := p, storage := v }, ?_, rfl, ?_⟩
  · unfold feelite.feelite_decnum.rounded_power.PowerWorkspace.new
      feelite.feelite_decnum.rounded_power.PowerPrecision.workspace_size
      feelite.feelite_decnum.rounded_power.STAGE_REGIONS
    simp only [hi, Std.bind_ok, hsize, hv]
  · change v.length = _
    rw [len, sv]

section
open RestatementView (encode stored)
open feelite.number (Number)

private theorem from_parts_value {c : feelite.feelite_decnum.Uint256} {e : I64} {negative : Bool}
    {v : FixedExactDecimal} (parts : FixedExactDecimal.from_parts c e negative = .ok v) :
    PublicClassificationSpec.valueOf v =
      (if negative then -1 else 1) * (coefficientValue c : ℚ) * (10 : ℚ) ^ e.val := by
  unfold FixedExactDecimal.from_parts at parts
  rw [PublicClassificationProof.is_zero_eq_decide, Std.bind_ok] at parts
  by_cases zero : coefficientValue c = 0
  · simp only [zero, decide_true, ite_true, Std.bind_ok] at parts
    cases Result.ok_injective parts
    simp [valueOf_eq, zero]
  · simp only [zero, decide_false, Bool.false_eq_true, ite_false, Std.bind_ok] at parts
    cases Result.ok_injective parts
    rw [valueOf_eq]
    cases negative <;> simp

theorem finish_body_holds (domain : PublicClassificationPremises.Contracts) (kernel : Stage) (finish : Finish)
    (body : ∀ slots span request precision,
      finish slots span request precision = (do
        let workspace ← feelite.feelite_decnum.rounded_power.PowerWorkspace.new precision
        let (result, _) ← kernel request.base request.power request.scale request.inverse workspace
        match result with
        | .Value coefficient exponent =>
          let (value, out) ← Number.from_fixed slots coefficient exponent request.negative
          .ok (.Ok (.Complete value), out)
        | .Overflow =>
          let failure ← feelite.eval.numeric.range_overflow span (toStr "**")
          .ok (.Err failure, slots)
        | .NeedsMorePrecision => .ok (.Ok .Refine, slots))) : FinishTarget finish kernel := by
  intro slots span request precision result workspace rest made computed
  rw [body]
  simp only [made, computed, Std.bind_ok, Std.uncurry_apply_pair]
  cases result with
  | Overflow => rfl
  | NeedsMorePrecision => rfl
  | Value c e =>
    intro exponent valid v classification parts classified content
    have classifier := _root_.classifyNumber_holds domain
    have fromExact := NumberStorageProof.from_exact classifier exponent slots v valid content
    have inputClassified : PublicClassificationSpec.allowedResult (coefficientValue v.coefficient) v.exponent.val classification := by
      obtain ⟨r, allowed, came⟩ := classifier v.coefficient v.exponent
      exact Result.ok_injective (came.symm.trans classified) ▸ allowed
    have contentPost : holdsNumber (encode (v, classification))
          ((if request.negative then -1 else 1) * (coefficientValue c : ℚ) * (10 : ℚ) ^ e.val) := by
      unfold holdsNumber
      rw [NumberStorageProof.encoded_fields exponent v classification]
      exact ⟨from_parts_value parts, inputClassified⟩
    have narrowRun : SelectsNarrow v →
        Number.from_exact slots v = .ok (encode (v, classification), slots) := by
      intro narrow
      obtain ⟨storage, select, encoded, _, width⟩ := NumberStorageProof.selected exponent v classification
      obtain ⟨n, rfl⟩ := width.mp narrow
      unfold Number.from_exact
      simp only [classified, select, Std.bind_ok, NumberStorageProof.place.1, ← encoded]
      rfl
    change Run _ (Std.bind (Number.from_fixed slots c e request.negative) _) _
    unfold Number.from_fixed
    rw [parts, Std.bind_ok]
    refine ⟨?_, ?_⟩
    · rintro ⟨stage, out⟩ ret
      obtain ⟨⟨n, slots'⟩, run, tail⟩ := NumberStorageProof.bind_returned ret
      cases Result.ok_injective tail
      obtain ⟨r, numberEq, validOut, classifiedOut, _⟩ := fromExact.1 _ run
      have same := Result.ok_injective (classifiedOut.symm.trans classified)
      rw [same] at numberEq
      change n = encode (v, classification) at numberEq
      refine ⟨validOut, fun narrow => ?_, fun _ => ⟨n, rfl, numberEq, by simpa only [numberEq] using contentPost⟩⟩
      exact congrArg Prod.snd (Result.ok_injective (run.symm.trans (narrowRun narrow)))
    · intro returns
      obtain ⟨⟨n, out⟩, run⟩ := fromExact.2
        (returns.imp id (fun hr => ⟨classification, classified, hr⟩))
      exact ⟨(.Ok (.Complete n), out), by rw [run, Std.bind_ok]; rfl⟩

theorem finish_contract (domain : PublicClassificationPremises.Contracts) :
    FinishTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage :=
  finish_body_holds domain _ _ (fun _ _ _ _ => rfl)

end

/-! ## The loop -/

theorem width_le (c : ℕ) (pos : 0 < c) (h : c < 2 ^ 256) : width c ≤ 78 := by
  have lt : c < 10 ^ 78 := lt_trans h (by norm_num)
  have := Nat.log_lt_of_lt_pow pos.ne' lt
  unfold width
  omega

/-- `spend` ends at a stop that is reported, at the limit when fewer units remain than the
charge, or deducts the charge; a nonzero charge is deducted only without a stop. -/
theorem spend_cases (stop : Bool) (rem units : Usize) :
    (spend stop rem units = .inr .stopped ∧ stop = true) ∨
    (spend stop rem units = .inr .limit ∧ rem.val < units.val) ∨
    (∃ left : Usize, spend stop rem units = .inl left ∧ left.val + units.val = rem.val ∧
      (units.val ≠ 0 → stop = false)) := by
  unfold spend
  by_cases zero : units = 0#usize
  · have unitsVal : units.val = 0 := by rw [zero]; rfl
    exact Or.inr (Or.inr ⟨rem, by simp only [zero, ↓reduceIte], by omega,
      fun nonzero => absurd unitsVal nonzero⟩)
  · cases stop
    · have sub := Usize.checked_sub_bv_spec rem units
      cases hsub : Usize.checked_sub rem units with
      | some left =>
        rw [hsub] at sub
        exact Or.inr (Or.inr ⟨left, by simp only [zero, ↓reduceIte, Bool.false_eq_true],
          by omega, fun _ => rfl⟩)
      | none =>
        rw [hsub] at sub
        exact Or.inr (Or.inl ⟨by simp only [zero, ↓reduceIte, Bool.false_eq_true], sub⟩)
    · exact Or.inl ⟨by simp only [zero, ↓reduceIte], rfl⟩

private theorem before_charge (stop : Bool) (rem units : Usize) {α : Type}
    (stopped limit : α) (next : Usize → α) :
    (if units ≠ 0#usize ∧ stop = true then stopped else
      match Usize.checked_sub rem units with
      | none => limit
      | some left => next left) =
    (match spend stop rem units with
    | .inr .stopped => stopped
    | .inr _ => limit
    | .inl left => next left) := by
  by_cases zero : units = 0#usize
  · subst units
    have sub : Usize.checked_sub rem 0#usize = some rem := by
      cases h : Usize.checked_sub rem 0#usize with
      | none =>
        have spec := Usize.checked_sub_bv_spec rem 0#usize
        rw [h] at spec
        change rem.val < 0 at spec
        omega
      | some left =>
        have spec := Usize.checked_sub_bv_spec rem 0#usize
        rw [h] at spec
        have eq : left = rem := UScalar.eq_of_val_eq (by simpa only [show (0#usize).val = 0 from rfl, Nat.sub_zero] using spec.2.1)
        rw [eq]
    simp [spend, sub]
  · cases stop <;> simp [spend, zero]
    cases h : Usize.checked_sub rem units <;> rfl

private theorem parts_return (c : feelite.feelite_decnum.Uint256) (e : I64) (negative : Bool) :
    ∃ v, FixedExactDecimal.from_parts c e negative = .ok v := by
  unfold FixedExactDecimal.from_parts
  rw [PublicClassificationProof.is_zero_eq_decide, Std.bind_ok]
  by_cases zero : coefficientValue c = 0 <;> simp [zero, Std.bind_ok]

private theorem signed_value {s : ℕ} {q r : ℚ} (negative : Bool)
    (range : ¬ Overflows s q) (round : Rounded s q r) :
    ¬ Overflows s ((if negative then -1 else 1) * q) ∧
      Rounded s ((if negative then -1 else 1) * q) ((if negative then -1 else 1) * r) := by
  cases negative
  · simpa using And.intro range round
  · simp only [↓reduceIte, neg_one_mul]
    exact ⟨fun over => range (by simpa using overflows_neg over), rounded_neg round⟩

private theorem next_precision_bounds {bound p next fuel : ℕ}
    (fuelBound : 2 * bound - p ≤ fuel + 1) (low : 308 ≤ p) (high : p < bound)
    (doubled : next = p * 2) : 2 * bound - next ≤ fuel ∧ 308 ≤ next ∧ next < 2 * bound := by
  omega

private def precisionCutoff : ℕ := if Usize.max = U32.max then 2 ^ 25 else 2 ^ 40

private theorem precision_cutoff_room :
    2 * precisionCutoff ≤ Usize.max ∧ 5 * (precisionCutoff + 1) ≤ Usize.max ∧
      308 < precisionCutoff := by
  rcases Usize.bounds_eq with h | h <;> simp [precisionCutoff, h, U32.max_eq, U64.max_eq]

private theorem precision_cutoff_kernel : 90 * precisionCutoff ≤ U64.max := by
  have u64 : U64.max = 2 ^ 64 - 1 := by scalar_tac
  unfold precisionCutoff
  split <;> rw [u64] <;> decide

private theorem admitted_precision {p rem operations blocks units : Usize} {wide : U128}
    {coefficientWidth : ℕ} {power : U32} (width78 : coefficientWidth ≤ 78)
    (npos : 0 < power.val) (wv : wide.val = min p.val (coefficientWidth * power.val))
    (ops4 : 2 ≤ power.val → 4 ≤ operations.val)
    (bv : blocks.val = if wide.val ≤ 77 then 0 else min ((wide.val / 64) ^ 2) Usize.max)
    (uv : units.val = min (operations.val * blocks.val) Usize.max)
    (inv : p.val = 308 ∨ ∃ p0, p.val = 2 * p0 ∧ p0 < coefficientWidth * power.val ∧
      p0 < precisionCutoff ∧ rem.val < Usize.max)
    (charged : units.val ≤ rem.val) : p.val < precisionCutoff := by
  obtain ⟨_, _, starts⟩ := precision_cutoff_room
  rcases inv with first | ⟨p0, double, more, _, debited⟩
  · omega
  · by_cases platform : Usize.max = U32.max
    · by_contra! big
      simp only [precisionCutoff, platform, ↓reduceIte] at big
      have wideLarge : 2 ^ 18 ≤ wide.val / 64 := by rw [wv]; omega
      have square : Usize.max ≤ (wide.val / 64) ^ 2 := by
        rw [platform, U32.max_eq]
        exact (by decide : 2 ^ 32 - 1 ≤ (2 ^ 18 : ℕ) ^ 2).trans (Nat.pow_le_pow_left wideLarge 2)
      have power2 : 2 ≤ power.val := by
        by_contra! one
        have one' : power.val = 1 := by omega
        rw [one'] at more
        omega
      have blocksFull : blocks.val = Usize.max := by
        rw [bv, ite_eq_right (by omega), min_eq_right square]
      have product : Usize.max ≤ operations.val * blocks.val := by
        rw [blocksFull]
        exact Nat.le_mul_of_pos_left _ (by have := ops4 power2; omega)
      rw [uv, min_eq_right product] at charged
      omega
    · have powerBound := U32.lt_succ_max power
      have widthPower := Nat.mul_le_mul_right power.val width78
      simp only [precisionCutoff, platform, ↓reduceIte]
      omega

private theorem precision_charge_positive {p operations blocks units : Usize} {wide : U128}
    {coefficientWidth : ℕ} {power : U32} (width78 : coefficientWidth ≤ 78)
    (npos : 0 < power.val) (wv : wide.val = min p.val (coefficientWidth * power.val))
    (ops4 : 2 ≤ power.val → 4 ≤ operations.val)
    (bv : blocks.val = if wide.val ≤ 77 then 0 else min ((wide.val / 64) ^ 2) Usize.max)
    (uv : units.val = min (operations.val * blocks.val) Usize.max)
    (low : 308 ≤ p.val) (more : p.val < coefficientWidth * power.val) : 0 < units.val := by
  have power2 : 2 ≤ power.val := by
    by_contra! one
    have one' : power.val = 1 := by omega
    rw [one'] at more
    omega
  have wideEq : wide.val = p.val := wv.trans (min_eq_left more.le)
  have widthPositive : 0 < wide.val / 64 := by omega
  have capacityPositive : 0 < Usize.max := usize_ge.trans_lt' (by decide)
  have blocksPositive : 0 < blocks.val := by
    rw [bv, ite_eq_right (by omega)]
    exact lt_min (by positivity) capacityPositive
  rw [uv]
  exact lt_min (Nat.mul_pos (by have := ops4 power2; omega) blocksPositive) capacityPositive

theorem drive_with_finish (stage : Stage) (runFinish : Finish)
    (kernel : (∀ (base : PositiveDecimal) (power : U32) (scale : U8) (inverse : Bool)
    (workspace : PowerWorkspace),
    0 < coefficientValue base.coefficient → 0 < power.val → scale.val ≤ 38 →
    78 ≤ workspace.precision.val → 90 * workspace.precision.val ≤ U64.max →
    workspace.storage.val.length = 5 * (workspace.precision.val + 1) →
    ∃ rp rest,
      stage base power scale inverse
        workspace = .ok (rp, rest) ∧
      Meets scale.val (exactPower base power inverse) rp ∧
      (∀ c t : ℕ, coefficientValue base.coefficient = c * 10 ^ t → ¬ 10 ∣ c →
        width c * power.val ≤ workspace.precision.val → rp ≠ .NeedsMorePrecision))) (bound : StageBound) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract)
    (finish : FinishTarget runFinish stage) : DriveTargets runFinish stage := by
  intro slots stops span operands q scale remaining slotsOk req hs
  obtain ⟨cpos, qeq⟩ := request_facts req
  obtain ⟨-, npos, -, scaleEq, -⟩ := req
  obtain ⟨t, c, bare, split⟩ := Nat.exists_eq_pow_mul_and_not_dvd cpos.ne' 10 (by norm_num)
  have split' : coefficientValue operands.base.coefficient = c * 10 ^ t := by rw [split, mul_comm]
  have cPos : 0 < c := by
    by_contra! zero
    have : c = 0 := by omega
    exact bare (this ▸ dvd_zero 10)
  have width78 : width c ≤ 78 := by
    apply width_le c cPos
    have le : c ≤ coefficientValue operands.base.coefficient := by
      rw [split']
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    exact lt_of_le_of_lt le (coefficient_lt operands.base)
  have cutoffRoom := precision_cutoff_room
  have cutoffKernel := precision_cutoff_kernel
  have u64 : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have main : ∀ (fuel index : ℕ) (rem p : Usize),
      2 * precisionCutoff - p.val ≤ fuel → rem.val ≤ remaining.val → 308 ≤ p.val → p.val < 2 * precisionCutoff →
      (p.val = 308 ∨ ∃ p0, p.val = 2 * p0 ∧ p0 < width c * operands.power.val ∧
        precisionCutoff > p0 ∧ rem.val < Usize.max) →
      let before := loop (passBeforeStorage stage
        stops operands) (index, rem, p)
      let run := loop (passWith runFinish stops span operands) (index, rem, p, slots)
      (NoWideStorage before operands.negative ∨ StoreValue) →
      (∀ result out, run = .ok (result, out) →
        ValidSlots out ∧ EndObservation stops span operands scale.val q remaining result) ∧
      (DriverReturns (StoreReturnsAt slots) before operands.negative →
        Ends stops span operands scale.val q remaining run) := by
    intro fuel
    induction fuel with
    | zero =>
      intro index rem p hf _ _ high
      omega
    | succ fuel ih =>
      intro index rem p hf within low high inv
      obtain ⟨operations, wide, hb, wv, ops4⟩ := bound operands p c t split' bare cPos (by omega)
      obtain ⟨blocks, hw, bv⟩ := wide_work_value std wide
      obtain ⟨units, hm, uv⟩ := std.mul operations blocks
      have charge : Charged operands p units := ⟨operations, wide, blocks, hb, hw, hm⟩
      have beforeStep : passBeforeStorage stage
          stops operands (index, rem, p) = (do
        let bounds ← feelite.eval.numeric.PowerOperands.stage_bound operands p
        let blocks ← feelite.eval.wide_work_units bounds.2
        let units ← feelite.core.num.Usize.saturating_mul bounds.1 blocks
        if units ≠ 0#usize ∧ stops index = true then .ok (done (.stopped, rem))
        else match Usize.checked_sub rem units with
        | none => .ok (done (.limit, rem))
        | some left => do
          let w ← feelite.feelite_decnum.rounded_power.PowerWorkspace.new p
          let report ← stage
            operands.base operands.power operands.scale operands.inverse w
          match report.1 with
          | .NeedsMorePrecision => do
            let next ← feelite.feelite_decnum.rounded_power.PowerPrecision.doubled p
            .ok (cont (index + 1, left, next))
          | _ => .ok (done (.stage report.1, left))) := rfl
      have passStep : passWith runFinish stops span operands (index, rem, p, slots) = (do
        let bounds ← feelite.eval.numeric.PowerOperands.stage_bound operands p
        let blocks ← feelite.eval.wide_work_units bounds.2
        let units ← feelite.core.num.Usize.saturating_mul bounds.1 blocks
        match spend (stops index) rem units with
        | .inr ended => .ok (done ((ended, rem), slots))
        | .inl left => settleWith runFinish span operands index p left slots) := rfl
      dsimp only
      rw [loop.eq_1 (passBeforeStorage stage stops operands)
        (index, rem, p), loop.eq_1 (passWith runFinish stops span operands) (index, rem, p, slots), beforeStep, passStep]
      simp only [hb, Std.bind_ok]
      simp only [hw, Std.bind_ok]
      simp only [hm, Std.bind_ok]
      rw [before_charge]
      rcases spend_cases (stops index) rem units with ⟨spent, stop⟩ | ⟨spent, short⟩ |
          ⟨left, spent, deducted, _⟩
      · simp only [spent, Std.bind_ok]
        have obs : EndObservation stops span operands scale.val q remaining (.stopped, rem) :=
          ⟨within, index, stop⟩
        exact fun _ => ⟨fun _ _ h => by cases Result.ok_injective h; exact ⟨slotsOk, obs⟩,
          fun _ => Or.inl ⟨_, slots, rfl, obs⟩⟩
      · simp only [spent, Std.bind_ok]
        have obs : EndObservation stops span operands scale.val q remaining (.limit, rem) :=
          ⟨within, p, units, charge, by omega, by omega⟩
        exact fun _ => ⟨fun _ _ h => by cases Result.ok_injective h; exact ⟨slotsOk, obs⟩,
          fun _ => Or.inl ⟨_, slots, rfl, obs⟩⟩
      · simp only [spent]
        have settleStep : settleWith runFinish span operands index p left slots =
            Std.bind (runFinish slots span operands p) (fun result =>
              match result.1 with
              | .Ok (.Complete n) => .ok (done ((.value n, left), result.2))
              | .Ok .Refine => Std.bind (feelite.feelite_decnum.rounded_power.PowerPrecision.doubled p)
                  (fun next => .ok (cont (index + 1, left, next, result.2)))
              | .Err f => .ok (done ((.failure f, left), result.2))) := rfl
        rw [settleStep]
        have pSmall := admitted_precision width78 npos wv ops4 bv uv inv (by omega)
        obtain ⟨w, hnew, wp, wlen⟩ := workspace_returns p (by omega)
        obtain ⟨rp, rest, hk, meets, complete⟩ := kernel operands.base operands.power
          operands.scale operands.inverse w cpos (by omega) (by rwa [scaleEq])
          (by rw [wp]; omega) (by rw [wp, u64]; omega) (by rw [wlen, wp])
        rw [wp] at complete
        rw [scaleEq] at meets
        have fin := finish slots span operands p rp w rest hnew hk
        cases rp with
        | Value cf x =>
          simp only [hnew, hk, Std.bind_ok]
          intro content
          obtain ⟨v, parts⟩ := parts_return cf x operands.negative
          let classification := PublicClassificationProof.orderedClassification 38
            (PublicClassificationSpec.decimalDigits (coefficientValue v.coefficient) v.exponent.val)
          have classified : feelite.number.decimal_text.classify_number v.coefficient v.exponent =
              .ok classification := PublicClassificationProof.classifyNumber_exact domain.1 _ _
          have hasContent : SelectsNarrow v ∨ StoreValue := by
            rcases content with narrow | store
            · exact Or.inl (narrow cf x left rfl v parts)
            · exact Or.inr store
          have finite := fin domain.2 slotsOk v classification parts classified
            (fun hn => hasContent.resolve_left hn)
          have facts := signed_value operands.negative meets.1 meets.2
          rw [← qeq] at facts
          let run := runFinish slots span operands p
          have value_result : ∀ stage out, run = .ok (stage, out) →
              ValidSlots out ∧ ∃ n, stage = .Ok (.Complete n) ∧
                EndObservation stops span operands scale.val q remaining (.value n, left) := by
            intro stage out run_eq
            obtain ⟨valid, _, obs⟩ := finite.1 (stage, out) run_eq
            obtain ⟨n, result, _, holds⟩ := obs hasContent
            refine ⟨valid, n, result, by omega, _, facts.1, facts.2, ?_⟩
            simpa only [mul_assoc] using holds
          refine ⟨?_, ?_⟩
          · intro result out returned
            simp only [Std.bind_assoc] at returned
            obtain ⟨⟨stage, states⟩, ran, tail⟩ := NumberStorageProof.bind_returned returned
            obtain ⟨valid, n, rfl, obs⟩ := value_result stage states ran
            simp only [Std.bind_ok] at tail
            cases Result.ok_injective tail
            exact ⟨valid, obs⟩
          · intro returns
            have canReturn := returns cf x left rfl v classification parts classified
            obtain ⟨⟨stage, out⟩, ret⟩ := finite.2 canReturn
            obtain ⟨_, n, rfl, obs⟩ := value_result stage out ret
            exact Or.inl ⟨(.value n, left), out, by simp [ret], obs⟩
        | Overflow =>
          have over : Overflows scale.val q := by
            rw [qeq]
            cases operands.negative
            · simpa only [Bool.false_eq_true, ite_false, one_mul, Meets] using meets
            · simpa only [ite_true, neg_one_mul] using overflows_neg meets
          simp only [hnew, hk, Std.bind_ok]
          intro _
          simp only [Finished] at fin
          rw [fin]
          simp only [Std.bind_assoc, Std.bind_ok]
          refine ⟨?_, fun _ => Or.inr ⟨over, left, slots, by omega, rfl⟩⟩
          intro result out ret
          obtain ⟨f, rf, tail⟩ := NumberStorageProof.bind_returned ret
          cases Result.ok_injective tail
          exact ⟨slotsOk, by omega, over, rf⟩
        | NeedsMorePrecision =>
          have more : p.val < width c * operands.power.val := by
            by_contra! enough
            exact complete c t split' bare enough rfl
          have two : (2#usize).val = 2 := rfl
          obtain ⟨next, hnext, nv⟩ := checked (Usize.mul_spec (x := p) (y := 2#usize)
            (by rw [two]; omega))
          rw [two] at nv
          simp only [hnew, hk, fin, feelite.feelite_decnum.rounded_power.PowerPrecision.doubled,
            hnext, Std.bind_ok]
          obtain ⟨fuelLe, nextLow, nextHigh⟩ := next_precision_bounds hf low pSmall nv
          have leftLe : left.val ≤ remaining.val := by omega
          have positive := precision_charge_positive width78 npos wv ops4 bv uv low more
          exact ih (index + 1) left next fuelLe leftLe nextLow nextHigh
            (Or.inr ⟨p.val, nv.trans (Nat.mul_comm _ _), more, pSmall,
              by have top : rem.val ≤ Usize.max := by scalar_tac
                 omega⟩)
  unfold driveWith driveBeforeStorage feelite.feelite_decnum.rounded_power.PowerPrecision.INITIAL
  have first : (308#usize).val = 308 := rfl
  exact main (2 * precisionCutoff) 0 remaining 308#usize (by omega) le_rfl (by decide) (by omega)
    (Or.inl rfl)

theorem drive_of_finish (kernel : KernelStage) (bound : StageBound) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract)
    (finish : FinishTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage) : DriveTarget :=
  drive_with_finish _ _ kernel bound std domain finish

theorem drive_holds (kernel : KernelStage) (bound : StageBound) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) : DriveTarget :=
  drive_of_finish kernel bound std domain (finish_contract domain.1)

section
open Lean.Order
open RestatementView (Pointer)
open feelite.number (WideNumber NumberStorage Number Repr)
open NumberStorageProof (bind_returned)

unseal Result in
private theorem returned_loop {α β : Type} (body : α → Result (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop)
    (step : ∀ x, inv x → ∀ r, body x = .ok r →
      match r with | .done y => post y | .cont x' => inv x')
    (x : α) (initial : inv x) (r : β) (ret : loop body x = .ok r) : post r := by
  have admissiblePost : admissible (fun f : α → Result β => ∀ y, inv y → ∀ v, f y = .ok v → post v) := by
    apply admissible_pi
    intro y
    apply admissible_pi
    intro _
    apply admissible_apply (β := fun _ : α => Result β)
      (fun _ m => ∀ v, m = .ok v → post v) y
    intro c hc props v eq
    exact props _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc eq) v rfl
  refine loop.fixpoint_induct body _ admissiblePost ?_ x initial r ret
  intro rec ih y valid v ran
  obtain ⟨next, hn, remainder⟩ := bind_returned ran
  have good := step y valid next hn
  cases next with
  | cont next => exact ih next good v remainder
  | done out => exact Result.ok_injective remainder ▸ good

private theorem mod_bound (x : Usize) {r : Usize}
    (run : (x % 8#usize : Result Usize) = .ok r) : r.val < 8 := by
  have spec := Usize.rem_spec x (y := 8#usize) (by decide)
  rw [run] at spec
  rw [(WP.spec_ok r).mp spec]
  exact Nat.mod_lt _ (by decide)

private theorem stored_slots (slots : WideSlots) (value : WideNumber)
    {p : Pointer} {out : WideSlots} (run : WideSlots.store slots value = .ok (p, out)) :
    ValidSlots out := by
  have length : slots.slots.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    simpa only [Array.to_slice, Slice.length, Slice.from_val] using slots.slots.property
  simp only [WideSlots.store, Array.to_slice, Std.lift, Std.bind_ok] at run
  change Std.bind (WideSlots.store_loop slots.next slots.slots value slots.slots.to_slice.len slots.next) _ = .ok _ at run
  rw [length] at run
  obtain ⟨⟨p', a, next⟩, result, tail⟩ := bind_returned run
  simp only [Std.uncurry_apply_pair] at tail
  cases Result.ok_injective tail
  unfold WideSlots.store_loop at result
  refine returned_loop _ (fun _ => True) (fun o => o.2.2.val < 8) ?_ _ trivial _ result
  rintro ⟨index, a⟩ _ r branch
  simp only [WideSlots.store_loop.body] at branch
  obtain ⟨⟨cell, restore⟩, _, tail⟩ := bind_returned branch
  simp only [Std.uncurry_apply_pair] at tail
  cases cell with
  | none =>
    obtain ⟨_, _, tail⟩ := bind_returned tail
    obtain ⟨_, rem, tail⟩ := bind_returned tail
    have valid := mod_bound _ rem
    obtain ⟨_, _, tail⟩ := bind_returned tail
    obtain ⟨_, _, tail⟩ := bind_returned tail
    obtain ⟨_, _, tail⟩ := bind_returned tail
    obtain ⟨⟨_, _⟩, _, tail⟩ := bind_returned tail
    simp only [Std.uncurry_apply_pair] at tail
    obtain ⟨_, _, tail⟩ := bind_returned tail
    cases Result.ok_injective tail
    exact valid
  | some p =>
    obtain ⟨⟨existing, back⟩, _, tail⟩ := bind_returned tail
    simp only [Std.uncurry_apply_pair] at tail
    cases existing with
    | none =>
      obtain ⟨_, _, tail⟩ := bind_returned tail
      obtain ⟨_, _, tail⟩ := bind_returned tail
      split at tail
      · obtain ⟨_, _, tail⟩ := bind_returned tail
        obtain ⟨_, rem, tail⟩ := bind_returned tail
        have valid := mod_bound _ rem
        obtain ⟨_, _, tail⟩ := bind_returned tail
        obtain ⟨_, _, tail⟩ := bind_returned tail
        obtain ⟨_, _, tail⟩ := bind_returned tail
        obtain ⟨⟨_, _⟩, _, tail⟩ := bind_returned tail
        simp only [Std.uncurry_apply_pair] at tail
        obtain ⟨_, _, tail⟩ := bind_returned tail
        cases Result.ok_injective tail
        exact valid
      · cases Result.ok_injective tail
        trivial
    | some w =>
      obtain ⟨_, _, tail⟩ := bind_returned tail
      obtain ⟨_, rem, tail⟩ := bind_returned tail
      obtain ⟨_, _, tail⟩ := bind_returned tail
      cases Result.ok_injective tail
      exact mod_bound _ rem

private theorem placed_slots (storage : NumberStorage) (slots : WideSlots)
    (valid : ValidSlots slots) {n : feelite.number.Number} {out : WideSlots}
    (run : storage.place slots = .ok (n, out)) : ValidSlots out := by
  cases storage with
  | Narrow narrow =>
    cases Result.ok_injective run
    exact valid
  | Wide wide =>
    obtain ⟨⟨p, slots'⟩, ret, tail⟩ := bind_returned run
    cases Result.ok_injective tail
    exact stored_slots slots wide ret

theorem finish_with_valid_slots (kernel : Stage) (finish : Finish)
    (body : ∀ slots span request precision,
      finish slots span request precision = (do
        let workspace ← feelite.feelite_decnum.rounded_power.PowerWorkspace.new precision
        let (result, _) ← kernel request.base request.power request.scale request.inverse workspace
        match result with
        | .Value coefficient exponent =>
          let (value, out) ← Number.from_fixed slots coefficient exponent request.negative
          .ok (.Ok (.Complete value), out)
        | .Overflow =>
          let failure ← feelite.eval.numeric.range_overflow span (toStr "**")
          .ok (.Err failure, slots)
        | .NeedsMorePrecision => .ok (.Ok .Refine, slots)))
    (slots : WideSlots) (valid : ValidSlots slots)
    {span : Span} {operands : PowerOperands} {precision : PowerPrecision}
    {out : BoundarySpec.Outcome PowerStage} {next : WideSlots}
    (run : finish slots span operands precision = .ok (out, next)) :
    ValidSlots next := by
  rw [body] at run
  obtain ⟨_, _, afterWorkspace⟩ := bind_returned run
  obtain ⟨⟨stage, _⟩, _, afterStage⟩ := bind_returned afterWorkspace
  simp only [Std.uncurry_apply_pair] at afterStage
  cases stage with
  | Overflow =>
    obtain ⟨_, _, hr⟩ := bind_returned afterStage
    cases Result.ok_injective hr
    exact valid
  | NeedsMorePrecision =>
    cases Result.ok_injective afterStage
    exact valid
  | Value c e =>
    obtain ⟨⟨_, slots'⟩, fromFixed, hr⟩ := bind_returned afterStage
    cases Result.ok_injective hr
    unfold Number.from_fixed at fromFixed
    obtain ⟨_, _, fromExact⟩ := bind_returned fromFixed
    unfold Number.from_exact at fromExact
    obtain ⟨_, _, afterClassify⟩ := bind_returned fromExact
    obtain ⟨storage, _, afterSelect⟩ := bind_returned afterClassify
    exact placed_slots storage slots valid afterSelect

theorem finish_valid_slots (slots : WideSlots) (valid : ValidSlots slots)
    {span : Span} {operands : PowerOperands} {precision : PowerPrecision}
    {out : BoundarySpec.Outcome PowerStage} {next : WideSlots}
    (run : feelite.eval.numeric.finish_integer_power slots span operands precision = .ok (out, next)) :
    ValidSlots next :=
  finish_with_valid_slots _ _ (fun _ _ _ _ => rfl) slots valid run

private theorem settle_preserves_slots (finish : Finish)
    (finishSlots : ∀ slots, ValidSlots slots →
      ∀ {span operands precision out next}, finish slots span operands precision = .ok (out, next) →
        ValidSlots next)
    (slots : WideSlots) (valid : ValidSlots slots)
    {span : Span} {operands : PowerOperands} {index : ℕ} {precision left : Usize}
    {step : ControlFlow LoopState ((Ended × Usize) × WideSlots)}
    (run : settleWith finish span operands index precision left slots = .ok step) :
    match step with | .cont next => ValidSlots next.2.2.2 | .done out => ValidSlots out.2 := by
  unfold settleWith at run
  change Std.bind (finish slots span operands precision) _ = .ok _ at run
  obtain ⟨⟨result, out⟩, fin, rest⟩ := bind_returned run
  have validOut := finishSlots slots valid fin
  cases result with
  | Err f =>
    cases Result.ok_injective rest
    exact validOut
  | Ok outcome =>
    cases outcome with
    | Complete n =>
      cases Result.ok_injective rest
      exact validOut
    | Refine =>
      obtain ⟨next, _, ret⟩ := bind_returned rest
      cases Result.ok_injective ret
      exact validOut

private theorem pass_with_preserves_slots (finish : Finish)
    (finishSlots : ∀ slots, ValidSlots slots →
      ∀ {span operands precision out next}, finish slots span operands precision = .ok (out, next) →
        ValidSlots next)
    {stops : ℕ → Bool} {span : Span} {operands : PowerOperands}
    {index : ℕ} {remaining precision : Usize} {slots : WideSlots} (valid : ValidSlots slots)
    {step : ControlFlow LoopState ((Ended × Usize) × WideSlots)}
    (run : passWith finish stops span operands (index, remaining, precision, slots) = .ok step) :
    match step with | .cont next => ValidSlots next.2.2.2 | .done out => ValidSlots out.2 := by
  unfold passWith at run
  obtain ⟨⟨operations, wide⟩, _, rest⟩ := bind_returned run
  obtain ⟨blocks, _, rest⟩ := bind_returned rest
  obtain ⟨units, _, rest⟩ := bind_returned rest
  cases h : spend (stops index) remaining units with
  | inl left =>
    rw [h] at rest
    cases step <;> exact settle_preserves_slots finish finishSlots slots valid rest
  | inr ended =>
    rw [h] at rest
    cases Result.ok_injective rest
    exact valid

theorem pass_preserves_slots {stops : ℕ → Bool} {span : Span} {operands : PowerOperands}
    {index : ℕ} {remaining precision : Usize} {slots : WideSlots} (valid : ValidSlots slots)
    {step : ControlFlow LoopState ((Ended × Usize) × WideSlots)}
    (run : pass stops span operands (index, remaining, precision, slots) = .ok step) :
    match step with | .cont next => ValidSlots next.2.2.2 | .done out => ValidSlots out.2 := by
  cases step <;> exact pass_with_preserves_slots _ finish_valid_slots valid run

theorem drive_with_preserves_slots (finish : Finish)
    (finishSlots : ∀ slots, ValidSlots slots →
      ∀ {span operands precision out next}, finish slots span operands precision = .ok (out, next) →
        ValidSlots next)
    {stops : ℕ → Bool} {span : Span} {operands : PowerOperands}
    {remaining : Usize} {slots : WideSlots} (valid : ValidSlots slots)
    {result : Ended × Usize} {out : WideSlots}
    (run : driveWith finish slots stops span operands remaining = .ok (result, out)) : ValidSlots out :=
  returned_loop _ (fun s : LoopState => ValidSlots s.2.2.2) (fun y => ValidSlots y.2)
    (fun ⟨_, _, _, _⟩ h step ran => by cases step <;> exact pass_with_preserves_slots finish finishSlots h ran) _ valid _ run

theorem drive_preserves_slots {stops : ℕ → Bool} {span : Span} {operands : PowerOperands}
    {remaining : Usize} {slots : WideSlots} (valid : ValidSlots slots)
    {result : Ended × Usize} {out : WideSlots}
    (run : drive slots stops span operands remaining = .ok (result, out)) : ValidSlots out :=
  drive_with_preserves_slots _ finish_valid_slots valid run

end

#print axioms drive_holds
#print axioms core_units_model

end Feelite.RoundedPowerDriver
