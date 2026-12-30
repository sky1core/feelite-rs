import DecimalModuloAlignment
import DecimalModuloPadding
import DecimalModuloRemainderValue
import DecimalModuloWordOperations

namespace Feelite.DecimalModuloProof
open Aeneas Aeneas.Std Result
open DecimalModuloSpec DecimalModuloPremises
open feelite_decnum

private theorem floor_remainder_correct (c : Contracts) (r b : Uint256)
    (x : Nat) (h : coefficientValue r = x % coefficientValue b)
    (hb : 0 < coefficientValue b) (opposite : Bool) :
    ∃ out, fixed_modulo.floor_remainder
      Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor r b opposite = .ok out ∧
      coefficientValue out = floorMagnitude x (coefficientValue b) opposite := by
  cases opposite
  · exact ⟨r, rfl, h⟩
  · unfold fixed_modulo.floor_remainder
    simp only [ite_true]
    with_unfolding_all
      change ∃ out, Std.bind (Uint256.is_zero r)
        (fun zero => if zero then .ok r else b.wrapping_sub r) = .ok out ∧ _
    simp only [is_zero_correct, Std.bind_ok]
    by_cases hz : coefficientValue r = 0
    · refine ⟨r, by simp [hz], ?_⟩
      simp [floorMagnitude, ← h, hz]
    · have hlt := Nat.mod_lt x hb
      obtain ⟨out, run, val⟩ := wrapping_sub_from_decomposition c b r 0 (coefficientValue b)
        (by simp) (by omega)
        (by have := coefficient_bound b; omega)
      refine ⟨out, by simpa [hz] using run, ?_⟩
      rw [val]
      simp [floorMagnitude, ← h, hz]

private theorem exactValue_def (a : FixedExactDecimal) :
    exactValue a = decimalValue (signedCoefficient a.negative (coefficientValue a.coefficient))
      a.exponent.val := rfl

private theorem exactValue_nonzero (a : FixedExactDecimal) (h : coefficientValue a.coefficient ≠ 0) :
    exactValue a ≠ 0 :=
  decimalValue_signed_nonzero _ _ _ h

private theorem exactValue_zero (a : FixedExactDecimal) (h : coefficientValue a.coefficient = 0) :
    exactValue a = 0 := by rw [exactValue_def, h]; simp [decimalValue, signedCoefficient]

private theorem zero_value : coefficientValue
    (toFixed fixed_exact.normalized.ExactDecimal.ZERO).coefficient = 0 := by
  with_unfolding_all rfl

private theorem nondivisible_complement (x y : Nat) (hxy : x ≤ y)
    (hy : y % 10 = 0) (hx : x % 10 ≠ 0) : (y - x) % 10 ≠ 0 := by
  intro hz
  have h := Nat.add_mod (y - x) x 10
  rw [Nat.sub_add_cancel hxy, hz, Nat.zero_add, Nat.mod_mod, hy] at h
  exact hx h.symm

private theorem highDivisor (x y : Nat) (k : Nat) (hx : x < y * 10^k)
    (hk : 0 < k) (hn : x % 10 ≠ 0) :
    (y * 10^k - x) % 10 ≠ 0 := by
  apply nondivisible_complement _ _ hx.le _ hn
  rw [show k = (k - 1) + 1 by omega, pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

private theorem floorMagnitude_of_lt (x y : Nat) (opp : Bool) (h : x < y) :
    floorMagnitude x y opp = if opp then (if x = 0 then 0 else y - x) else x := by
  unfold floorMagnitude
  rw [Nat.mod_eq_of_lt h]
  cases opp <;> by_cases hx : x = 0 <;> simp [hx]

private def RemainderResult (value : ℚ) : RawModuloResult → Prop
  | .Ok stored => exactValue (toFixed stored) = value
  | .Err .CoefficientOverflow => ¬ FitsCoefficient value
  | .Err .DivisionByZero => False

theorem wide_modulo_in_correct (c : Contracts)
    (shifted : ∀ (a d : Uint256) (n : U64), 0 < coefficientValue d →
      ∃ r, fixed_modulo.shifted_remainder a n d = .ok r ∧
        coefficientValue r = (coefficientValue a * 10^n.val) % coefficientValue d)
    (a b : Uint256) (hb : 0 < coefficientValue b) (alignment : fixed_modulo.Alignment)
    (e : I64) (opposite negative : Bool)
    (reduced : ∀ gap, alignment = .Divisor gap → 0 < gap.val ∧ coefficientValue a % 10 ≠ 0) :
    let (x, y) := match alignment with
      | .Dividend gap => (coefficientValue a * 10^gap.val, coefficientValue b)
      | .Divisor gap => (coefficientValue a, coefficientValue b * 10^gap.val)
    ∃ result, fixed_modulo.modulo_in
      Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor a b alignment e opposite negative =
        .ok result ∧
      RemainderResult (decimalValue (signedCoefficient negative (floorMagnitude x y opposite)) e.val) result := by
  let A := coefficientValue a
  let B := coefficientValue b
  have success (v : Uint256) (x y : Nat) (value : coefficientValue v = floorMagnitude x y opposite) :
      ∃ result, fixed_modulo.result Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor
        v e negative = .ok result ∧
        RemainderResult (decimalValue (signedCoefficient negative (floorMagnitude x y opposite)) e.val) result := by
    obtain ⟨stored, run, correct⟩ := result_correct c v e negative
    refine ⟨.Ok stored, run, ?_⟩
    change exactValue (toFixed stored) = _
    rw [correct, exactValue_def, value]
  have exactBranch (d : Uint256) (gap : U64) (hd : 0 < coefficientValue d) :
      ∃ result, Std.bind (fixed_modulo.shifted_remainder a gap d) (fun r =>
        Std.bind (fixed_modulo.floor_remainder
          Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor r d opposite) (fun v =>
        fixed_modulo.result Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor v e negative))
        = .ok result ∧ RemainderResult
          (decimalValue (signedCoefficient negative
            (floorMagnitude (A * 10^gap.val) (coefficientValue d) opposite)) e.val) result := by
    obtain ⟨r, run, value⟩ := shifted a d gap hd
    obtain ⟨v, floorRun, floorVal⟩ := floor_remainder_correct c r d _ value hd opposite
    simp only [run, floorRun, Std.bind_ok]
    exact success v _ _ floorVal
  cases alignment with
  | Dividend gap =>
    simpa only [fixed_modulo.modulo_in, Std.bind_ok, Std.uncurry_apply_pair,
      Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.shifted,
      Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.modulus_value,
      fixed_division.NonzeroDivisor.value, A] using exactBranch b gap hb
  | Divisor gap =>
    obtain ⟨gapPos, indivisible⟩ := reduced gap rfl
    let Y := B * 10^gap.val
    have ha := coefficient_bound a
    have hn : A ≠ 0 := by omega
    have hY : 0 < Y := Nat.mul_pos hb (Nat.pow_pos (by decide))
    have tooWide (large : capacity ≤ Y - A) (lt : A < Y) (opp : opposite = true) :
        ¬ FitsCoefficient (decimalValue (signedCoefficient negative (floorMagnitude A Y opposite)) e.val) := by
      rw [floorMagnitude_of_lt A Y opposite lt, opp]
      simp only [hn, ite_false, ite_true]
      exact wide_no_decimal_fit _ _ _ large (highDivisor A B gap.val lt gapPos indivisible)
    obtain ⟨aligned, run, val⟩ := decimal_shift_correct c b gap (by omega)
    unfold fixed_modulo.modulo_in
    simp only [Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.align, run,
      Std.bind_ok]
    cases aligned with
    | Exact scaled =>
      have eq : coefficientValue scaled = Y := val
      have hp : 0 < coefficientValue scaled := by omega
      simpa only [Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.shifted,
        Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.modulus_value,
        fixed_division.NonzeroDivisor.value, Std.bind_ok, Std.uncurry_apply_pair,
        show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one, eq, A, Y, B] using
        exactBranch scaled 0#u64 hp
    | OneCarry low =>
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      have lowValue : coefficientValue low + capacity = Y := val
      have lt : A < Y := by omega
      by_cases opp : opposite = true
      · simp only [opp, ite_true, Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.less_than]
        obtain ⟨ord, ordRun, ordVal⟩ := cmp_mag_correct c low a
        simp only [ordRun, Std.bind_ok, decide_eq_true_eq]
        by_cases below : ord < 0#i8
        · rw [ite_eq_left below]
          have ltBound : Y - A < capacity := by have := ordVal.mp below; omega
          obtain ⟨out, outRun, outVal⟩ :=
            wrapping_sub_from_decomposition c low a 1 Y (by simpa using lowValue) lt.le ltBound
          simp only [Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor.subtract, outRun, Std.bind_ok]
          have magnitude : coefficientValue out = floorMagnitude A Y opposite := by
            rw [outVal, floorMagnitude_of_lt A Y opposite lt, opp]
            simp [hn, A]
          simpa only [opp, A, Y, B] using success out A Y magnitude
        · rw [ite_eq_right below]
          exact ⟨.Err .CoefficientOverflow, rfl,
            by simpa only [RemainderResult, opp, A, Y, B] using
              tooWide (by have := mt ordVal.mpr below; omega) lt opp⟩
      · rw [ite_eq_right opp]
        apply success a A Y
        rw [floorMagnitude_of_lt A Y opposite lt, ite_eq_right opp]
    | Wider =>
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      have large : 2 * capacity ≤ Y := val
      have lt : A < Y := by omega
      by_cases opp : opposite = true
      · simp only [opp, ite_true]
        exact ⟨.Err .CoefficientOverflow, rfl,
          by simpa only [RemainderResult, opp, A, Y, B] using tooWide (by omega) lt opp⟩
      · rw [ite_eq_right opp]
        apply success a A Y
        rw [floorMagnitude_of_lt A Y opposite lt, ite_eq_right opp]

private theorem scalarFloorRemainder {ty : UScalarTy}
    (ws : fixed_modulo.Workspace (UScalar ty) (UScalar ty))
    (zeroRun : ∀ r, ws.fixed_exactnormalizedCoefficientInst.NormalizationInst.is_zero r =
      .ok (decide (r.val = 0)))
    (subRun : ∀ b r, ws.subtract b r = .ok (UScalar.wrapping_sub b r))
    (r b : UScalar ty) (x : Nat) (hr : r.val = x % b.val) (hb : 0 < b.val) (opposite : Bool) :
    ∃ out, fixed_modulo.floor_remainder ws r b opposite = .ok out ∧
      out.val = floorMagnitude x b.val opposite := by
  cases opposite
  · exact ⟨r, rfl, hr⟩
  · unfold fixed_modulo.floor_remainder
    simp only [ite_true, zeroRun, Std.bind_ok]
    by_cases hz : r.val = 0
    · exact ⟨r, by simp [hz], by simp [floorMagnitude, ← hr, hz]⟩
    · refine ⟨UScalar.wrapping_sub b r, by simp [hz, subRun], ?_⟩
      have hlt : r.val < b.val := hr ▸ Nat.mod_lt x hb
      have hsize : b.val < UScalar.size ty := by
        rw [UScalar.size_def]
        exact b.hBounds
      rw [UScalar.wrapping_sub_val_eq,
        show b.val + (UScalar.size ty - r.val) = UScalar.size ty + (b.val - r.val) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp [floorMagnitude, ← hr, hz]

theorem word_floor_remainder_correct (r b : U64) (x : Nat)
    (hr : r.val = x % b.val) (hb : 0 < b.val) (opposite : Bool) :
    ∃ out, fixed_modulo.floor_remainder U64.Insts.Feelite_decnumFixed_moduloWorkspaceU64
      r b opposite = .ok out ∧ out.val = floorMagnitude x b.val opposite :=
  scalarFloorRemainder U64.Insts.Feelite_decnumFixed_moduloWorkspaceU64 (fun r => by
    with_unfolding_all change Result.ok (decide (r = 0#u64)) = _
    simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl])
    (fun _ _ => rfl) r b x hr hb opposite

theorem double_word_floor_remainder_correct (r b : U128) (x : Nat)
    (hr : r.val = x % b.val) (hb : 0 < b.val) (opposite : Bool) :
    ∃ out, fixed_modulo.floor_remainder U128.Insts.Feelite_decnumFixed_moduloWorkspaceU128
      r b opposite = .ok out ∧ out.val = floorMagnitude x b.val opposite :=
  scalarFloorRemainder U128.Insts.Feelite_decnumFixed_moduloWorkspaceU128 (fun r => by
    with_unfolding_all change Result.ok (decide (r = 0#u128)) = _
    simp only [UScalar.eq_equiv, show (0#u128).val = 0 from rfl])
    (fun _ _ => rfl) r b x hr hb opposite

private def AlignedScaleFits (a b bound : Nat) : fixed_modulo.Alignment → Prop
  | .Dividend gap => a * 10 ^ gap.val < bound
  | .Divisor gap => b * 10 ^ gap.val < bound

private theorem scalar_align_correct {ty : UScalarTy} (power : U32 → Result (UScalar ty))
    (b : UScalar ty) (gap : U64) (p : UScalar ty)
    (powerRun : power (UScalar.cast .U32 gap) = .ok p)
    (powerValue : p.val = 10 ^ gap.val)
    (bound : b.val * 10 ^ gap.val < UScalar.size ty) :
    ∃ out, (do
      let i ← Std.lift (UScalar.cast .U32 gap)
      let factor ← power i
      let scaled ← b * factor
      ok (fixed_modulo.AlignedDivisor.Exact (C := UScalar ty) scaled)) = .ok (.Exact out) ∧
      out.val = b.val * 10 ^ gap.val := by
  obtain ⟨out, run, value⟩ := checked (UScalar.mul_spec (x := b) (y := p) (by
    rw [UScalar.size_def] at bound
    rw [powerValue, UScalar.max]
    have hn : 0 < (2 : Nat) ^ ty.numBits := Nat.pow_pos (by decide)
    omega))
  exact ⟨out, by simp only [Std.lift, Std.bind_tc_eq, Std.bind_ok, powerRun, run], value.trans (by rw [powerValue])⟩

private theorem scalar_shifted_correct {ty : UScalarTy} (power : U32 → Result (UScalar ty))
    (a b : UScalar ty) (gap : U64) (hb : 0 < b.val)
    (bound : a.val * 10 ^ gap.val < UScalar.size ty)
    (scale : gap ≠ 0#u64 → ∃ p, power (UScalar.cast .U32 gap) = .ok p ∧ p.val = 10 ^ gap.val) :
    ∃ out, Std.bind (if gap = 0#u64 then ok a else do
      let i ← Std.lift (UScalar.cast .U32 gap)
      let p ← power i
      a * p) (fun aligned => aligned % b) = .ok out ∧
      out.val = (a.val * 10 ^ gap.val) % b.val := by
  by_cases h : gap = 0#u64
  · subst gap
    obtain ⟨out, run, value⟩ := checked (UScalar.rem_spec a (y := b) (by omega))
    exact ⟨out, by simpa only [ite_true, Std.bind_ok] using run,
      by simpa only [show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one] using value⟩
  · obtain ⟨p, powerRun, powerValue⟩ := scale h
    obtain ⟨scaled, run, value⟩ := checked (UScalar.mul_spec (x := a) (y := p) (by
      rw [UScalar.size_def] at bound
      rw [powerValue, UScalar.max]
      have hn : 0 < (2 : Nat) ^ ty.numBits := Nat.pow_pos (by decide)
      omega))
    obtain ⟨out, rem, rv⟩ := checked (UScalar.rem_spec scaled (y := b) (by omega))
    refine ⟨out, ?_, ?_⟩
    · simp only [h, ite_false, Std.lift, Std.bind_ok, powerRun, run, rem]
    · rw [rv, value, powerValue]

private theorem scalar_modulo_in_correct {ty : UScalarTy}
    (ws : fixed_modulo.Workspace (UScalar ty) (UScalar ty))
    (normalize : NormalizePremise (fun n => n.val) (fixed_exact.normalized.normalize
      ws.fixed_exactnormalizedCoefficientInst.NormalizationInst))
    (width : UScalar.size ty ≤ 2 ^ 256)
    (modulus : ∀ d, ws.modulus_value d = .ok d)
    (a b : UScalar ty) (hb : 0 < b.val)
    (shifted : ∀ (b : UScalar ty) (gap : U64), 0 < b.val →
      a.val * 10 ^ gap.val < UScalar.size ty →
      ∃ out, ws.shifted a gap b = .ok out ∧ out.val = (a.val * 10 ^ gap.val) % b.val)
    (align : ∀ (gap : U64), b.val * 10 ^ gap.val < UScalar.size ty →
      ∃ out, ws.align b gap = .ok (.Exact out) ∧ out.val = b.val * 10 ^ gap.val)
    (floor : ∀ (r b : UScalar ty) (x : Nat), r.val = x % b.val → 0 < b.val →
      ∀ opposite, ∃ out, fixed_modulo.floor_remainder ws r b opposite = .ok out ∧
        out.val = floorMagnitude x b.val opposite)
    (alignment : fixed_modulo.Alignment)
    (e : I64) (opposite negative : Bool)
    (bound : AlignedScaleFits a.val b.val (UScalar.size ty) alignment) :
    let (x, y) := match alignment with
      | .Dividend gap => (a.val * 10 ^ gap.val, b.val)
      | .Divisor gap => (a.val, b.val * 10 ^ gap.val)
    ∃ result, fixed_modulo.modulo_in ws a b alignment e opposite negative = .ok result ∧
      RemainderResult (decimalValue (signedCoefficient negative (floorMagnitude x y opposite)) e.val) result := by
  have exactBranch (d : UScalar ty) (gap : U64) (hd : 0 < d.val)
      (fits : a.val * 10 ^ gap.val < UScalar.size ty) :
      ∃ result, (do
        let r ← ws.shifted a gap d
        let m ← ws.modulus_value d
        let out ← fixed_modulo.floor_remainder ws r m opposite
        fixed_modulo.result ws out e negative) = .ok result ∧
      RemainderResult (decimalValue
        (signedCoefficient negative (floorMagnitude (a.val * 10 ^ gap.val) d.val opposite)) e.val) result := by
    obtain ⟨r, hr, rv⟩ := shifted d gap hd fits
    obtain ⟨out, run, value⟩ := floor r d _ rv hd opposite
    have h : out.val < UScalar.size ty := by rw [UScalar.size_def]; exact out.hBounds
    obtain ⟨stored, result, exactResult⟩ :=
      scalar_result_correct ws (fun n => n.val) normalize out (h.trans_le width) e negative
    refine ⟨.Ok stored, by simp only [hr, modulus, run, result, Std.bind_tc_eq, Std.bind_ok], ?_⟩
    simpa only [RemainderResult, ← value, signedCoefficient] using exactResult
  cases alignment with
  | Dividend gap =>
    simpa only [fixed_modulo.modulo_in, Std.bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair] using
      exactBranch b gap hb bound
  | Divisor gap =>
    obtain ⟨d, run, value⟩ := align gap bound
    have hd : 0 < d.val := value ▸ Nat.mul_pos hb (Nat.pow_pos (by decide))
    have fits : a.val * 10 ^ (0#u64).val < UScalar.size ty := by
      simp only [show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one, UScalar.size_def]
      exact a.hBounds
    simpa only [fixed_modulo.modulo_in, run, Std.bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair,
      show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one, value] using exactBranch d 0#u64 hd fits

private theorem gap_fits (x k cap maxGap : Nat) (positive : 0 < x)
    (fits : x * 10 ^ k < cap) (threshold : cap ≤ 10 ^ (maxGap + 1)) :
    k ≤ maxGap := by
  by_contra! large
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 10) large
  have h2 := Nat.le_mul_of_pos_left (10 ^ k) positive
  omega

private theorem word_modulo_in_correct (c : Contracts) (a b : U64)
    (ha : 0 < a.val) (hb : 0 < b.val) (alignment : fixed_modulo.Alignment)
    (e : I64) (opposite negative : Bool)
    (bound : AlignedScaleFits a.val b.val (UScalar.size .U64) alignment) :
    let (x, y) := match alignment with
      | .Dividend gap => (a.val * 10 ^ gap.val, b.val)
      | .Divisor gap => (a.val, b.val * 10 ^ gap.val)
    ∃ result, fixed_modulo.modulo_in U64.Insts.Feelite_decnumFixed_moduloWorkspaceU64
      a b alignment e opposite negative = .ok result ∧
      RemainderResult (decimalValue (signedCoefficient negative (floorMagnitude x y opposite)) e.val) result := by
  have power (x : Nat) (gap : U64) (positive : 0 < x) (fits : x * 10 ^ gap.val < (UScalar.size .U64)) :
      ∃ p, decimal_limb.small_power10 (UScalar.cast .U32 gap) = .ok p ∧
        p.val = 10 ^ gap.val := by
    have g := gap_fits x gap.val (UScalar.size .U64) 19 positive fits (by rw [UScalar.size_def]; decide)
    have k := cast_gap gap (by omega)
    simpa only [k] using small_power10_correct (UScalar.cast .U32 gap) (by omega)
  refine scalar_modulo_in_correct U64.Insts.Feelite_decnumFixed_moduloWorkspaceU64
    c.normalize64Holds (by rw [UScalar.size_def]; decide) (fun _ => rfl) a b hb ?_ ?_
    word_floor_remainder_correct alignment e opposite negative bound
  · intro y gap hy fits
    exact scalar_shifted_correct decimal_limb.small_power10 a y gap hy fits (fun _ => power _ _ ha fits)
  · intro gap fits
    obtain ⟨p, run, value⟩ := power b.val gap hb fits
    exact scalar_align_correct decimal_limb.small_power10 b gap p run value fits

private theorem power10_u128_correct (places : U32) (bound : places.val ≤ 38) :
    ∃ divisor, decimal_limb.power10_u128 places = .ok divisor ∧ divisor.val = 10 ^ places.val := by
  obtain ⟨table, run, rows⟩ := Feelite.ModuloDecimalPowerTable.powers10_correct
  let i := UScalar.cast .Usize places
  have iVal : i.val = places.val := U32.cast_Usize_val_eq places
  obtain ⟨row, read, rowVal⟩ := checked
    (Array.index_usize_spec table i (by
      change i.val < table.val.length
      rw [Array.length_eq]
      change i.val < 78
      rw [iVal]
      omega))
  obtain ⟨low, high, a, b, words⟩ := four_words row.val row.property
  obtain ⟨divisor, packed, value⟩ := coefficient_u128_correct low high
  refine ⟨divisor, ?_, ?_⟩
  · unfold decimal_limb.power10_u128
    rw [run, Std.bind_ok]
    simp only [Std.lift, Std.bind_ok]
    rw [read, Std.bind_ok]
    simpa only [Array.index_usize, Array.getElem?_Usize_eq, words,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok] using packed
  · have rowValue : wordsValue row.val = 10 ^ places.val := by
      rw [rowVal]
      simpa only [iVal] using rows i.val (by rw [iVal]; exact bound.trans_lt (by decide))
    have below : (10 : Nat) ^ places.val < radix ^ 2 :=
      (Nat.pow_le_pow_right (by decide) bound).trans_lt (by decide)
    rw [words] at rowValue
    change low.val + radix * (high.val + radix * (a.val + radix * b.val)) = _ at rowValue
    rw [value, ← rowValue]
    change low.val + 18446744073709551616 * high.val =
      low.val + 18446744073709551616 *
        (high.val + 18446744073709551616 * (a.val + 18446744073709551616 * b.val))
    change 10 ^ places.val < 340282366920938463463374607431768211456 at below
    change low.val + 18446744073709551616 *
      (high.val + 18446744073709551616 * (a.val + 18446744073709551616 * b.val)) = _ at rowValue
    omega

private theorem double_word_modulo_in_correct (c : Contracts) (a b : U128)
    (ha : 0 < a.val) (hb : 0 < b.val) (alignment : fixed_modulo.Alignment)
    (e : I64) (opposite negative : Bool)
    (bound : AlignedScaleFits a.val b.val (UScalar.size .U128) alignment) :
    let (x, y) := match alignment with
      | .Dividend gap => (a.val * 10 ^ gap.val, b.val)
      | .Divisor gap => (a.val, b.val * 10 ^ gap.val)
    ∃ result, fixed_modulo.modulo_in U128.Insts.Feelite_decnumFixed_moduloWorkspaceU128
      a b alignment e opposite negative = .ok result ∧
      RemainderResult (decimalValue (signedCoefficient negative (floorMagnitude x y opposite)) e.val) result := by
  have power (x : Nat) (gap : U64) (positive : 0 < x) (fits : x * 10 ^ gap.val < (UScalar.size .U128)) :
      ∃ p, decimal_limb.power10_u128 (UScalar.cast .U32 gap) = .ok p ∧
        p.val = 10 ^ gap.val := by
    have g := gap_fits x gap.val (UScalar.size .U128) 38 positive fits (by rw [UScalar.size_def]; decide)
    have k := cast_gap gap (by omega)
    simpa only [k] using power10_u128_correct (UScalar.cast .U32 gap) (by omega)
  refine scalar_modulo_in_correct U128.Insts.Feelite_decnumFixed_moduloWorkspaceU128
    c.normalize128Holds (by rw [UScalar.size_def]; decide) (fun _ => rfl) a b hb ?_ ?_
    double_word_floor_remainder_correct alignment e opposite negative bound
  · intro y gap hy fits
    exact scalar_shifted_correct decimal_limb.power10_u128 a y gap hy fits (fun _ => power _ _ ha fits)
  · intro gap fits
    obtain ⟨p, run, value⟩ := power b.val gap hb fits
    exact scalar_align_correct decimal_limb.power10_u128 b gap p run value fits

private def alignedMagnitudes (a b : Nat) (alignment : fixed_modulo.Alignment) : Nat × Nat :=
  match alignment with
  | .Dividend gap => (a * 10 ^ gap.val, b)
  | .Divisor gap => (a, b * 10 ^ gap.val)

private theorem aligned_magnitudes_ge (a b : Nat) (alignment : fixed_modulo.Alignment) :
    a ≤ (alignedMagnitudes a b alignment).1 ∧ b ≤ (alignedMagnitudes a b alignment).2 := by
  cases alignment with
  | Dividend gap =>
    exact ⟨Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)), le_rfl⟩
  | Divisor gap =>
    exact ⟨le_rfl, Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))⟩

private theorem aligned_scale_fits (a b cap : Nat) (direction : fixed_modulo.Alignment)
    (fits : (alignedMagnitudes a b direction).1 < cap ∧ (alignedMagnitudes a b direction).2 < cap) :
    AlignedScaleFits a b cap direction := by
  cases direction
  · exact fits.1
  · exact fits.2

private def WidthFits (width : fixed_exact.normalized.Width) (x y : Nat) : Prop :=
  match width with
  | .Word => x < 2 ^ 64 ∧ y < 2 ^ 64
  | .DoubleWord => x < 2 ^ 128 ∧ y < 2 ^ 128
  | .EightWords => True

private theorem modulo_workspaces_correct (c : Contracts)
    (shifted : ∀ (a d : Uint256) (n : U64), 0 < coefficientValue d →
      ∃ r, fixed_modulo.shifted_remainder a n d = .ok r ∧
        coefficientValue r = (coefficientValue a * 10^n.val) % coefficientValue d)
    (a b : fixed_exact.normalized.ExactDecimalRef)
    (validA : ModuloOperand a) (validB : ModuloOperand b)
    (alignment : fixed_modulo.Alignment) (exponent : I64)
    (width : fixed_exact.normalized.Width)
    (fits : let (x, y) := alignedMagnitudes (wordsValue a.coefficient.val) (wordsValue b.coefficient.val) alignment
      WidthFits width x y)
    (reduced : ∀ gap, alignment = .Divisor gap →
      0 < gap.val ∧ wordsValue a.coefficient.val % 10 ≠ 0) :
    let aWords := a.coefficient
    let bWords := b.coefficient
    let opposite := a.negative != b.negative
    let (x, y) := alignedMagnitudes (wordsValue aWords.val) (wordsValue bWords.val) alignment
    ∃ result, (match width with
      | .Word => do
        let v ← U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read aWords
        let w ← U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read bWords
        fixed_modulo.modulo_in U64.Insts.Feelite_decnumFixed_moduloWorkspaceU64 v w alignment exponent opposite b.negative
      | .DoubleWord => do
        let v ← U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read aWords
        let w ← U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read bWords
        fixed_modulo.modulo_in U128.Insts.Feelite_decnumFixed_moduloWorkspaceU128 v w alignment exponent opposite b.negative
      | .EightWords => do
        let d ← Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read bWords
        let o ← fixed_division.NonzeroDivisor.new d
        let r ← core.option.Option.ok_or o fixed_modulo.FixedModuloError.DivisionByZero
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue d' => do
          let v ← Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read aWords
          fixed_modulo.modulo_in Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor
            v d' alignment exponent opposite b.negative
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            fixed_exact.normalized.ExactDecimal (core.convert.FromSame fixed_modulo.FixedModuloError)
            residual) = .ok result ∧
        RemainderResult (decimalValue (signedCoefficient b.negative (floorMagnitude x y opposite)) exponent.val) result := by
  let A := wordsValue a.coefficient.val
  let B := wordsValue b.coefficient.val
  have ap : 0 < A := validA.positive
  have bp : 0 < B := validB.positive
  have ge := aligned_magnitudes_ge A B alignment
  dsimp only at fits ⊢
  cases width with
  | Word =>
    change (alignedMagnitudes A B alignment).1 < 2 ^ 64 ∧
      (alignedMagnitudes A B alignment).2 < 2 ^ 64 at fits
    have aLen : a.coefficient.val.length = 1 := by
      have le := validA.width 1 (ge.1.trans_lt fits.1)
      have pos := validA.nonempty
      omega
    have bLen : b.coefficient.val.length = 1 := by
      have le := validB.width 1 (ge.2.trans_lt fits.2)
      have pos := validB.nonempty
      omega
    obtain ⟨v, va, vv⟩ := read_u64_correct a.coefficient aLen
    obtain ⟨w, wb, wv⟩ := read_u64_correct b.coefficient bLen
    have bound : AlignedScaleFits v.val w.val (UScalar.size .U64) alignment := by
      rw [vv, wv, UScalar.size_def]
      exact aligned_scale_fits A B (2 ^ 64) alignment fits
    dsimp only
    simp only [Std.bind_tc_eq, Std.bind_ok, va, wb]
    have proof := word_modulo_in_correct c v w (vv ▸ ap) (wv ▸ bp)
      alignment exponent (a.negative != b.negative) b.negative bound
    cases alignment <;> simpa only [vv, wv, alignedMagnitudes] using proof
  | DoubleWord =>
    change (alignedMagnitudes A B alignment).1 < 2 ^ 128 ∧
      (alignedMagnitudes A B alignment).2 < 2 ^ 128 at fits
    obtain ⟨v, va, vv⟩ := read_u128_correct a.coefficient validA.nonempty
      (validA.width 2 (ge.1.trans_lt fits.1))
    obtain ⟨w, wb, wv⟩ := read_u128_correct b.coefficient validB.nonempty
      (validB.width 2 (ge.2.trans_lt fits.2))
    have bound : AlignedScaleFits v.val w.val (UScalar.size .U128) alignment := by
      rw [vv, wv, UScalar.size_def]
      exact aligned_scale_fits A B (2 ^ 128) alignment fits
    dsimp only
    simp only [Std.bind_ok, va, wb]
    have proof := double_word_modulo_in_correct c v w (vv ▸ ap) (wv ▸ bp)
      alignment exponent (a.negative != b.negative) b.negative bound
    cases alignment <;> simpa only [vv, wv, alignedMagnitudes] using proof
  | EightWords =>
    obtain ⟨v, va, vv⟩ := read_uint256_correct a.coefficient validA.length
    obtain ⟨w, wb, wv⟩ := read_uint256_correct b.coefficient validB.length
    have bnonzero : coefficientValue w ≠ 0 := Nat.ne_of_gt (wv ▸ bp)
    simp only [wb, Std.bind_ok, fixed_division.NonzeroDivisor.new,
      is_zero_correct, bnonzero, decide_false, Bool.false_eq_true, ite_false,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, va]
    have proof := wide_modulo_in_correct c shifted v w (wv ▸ bp)
      alignment exponent (a.negative != b.negative) b.negative
      (by simpa only [vv] using reduced)
    cases alignment <;> simpa only [vv, wv, alignedMagnitudes] using proof

private def refValue (d : fixed_exact.normalized.ExactDecimalRef) (e : Int) : ℚ :=
  decimalValue (signedCoefficient d.negative (wordsValue d.coefficient.val)) e

private theorem modulo_aligned_correct (c : Contracts)
    (shifted : ∀ (a d : Uint256) (n : U64), 0 < coefficientValue d →
      ∃ r, fixed_modulo.shifted_remainder a n d = .ok r ∧
        coefficientValue r = (coefficientValue a * 10^n.val) % coefficientValue d)
    (a b : fixed_exact.normalized.ExactDecimalRef)
    (validA : ModuloOperand a) (validB : ModuloOperand b)
    (gap : U64) (gapValue : gap.val = (a.exponent.val - b.exponent.val).natAbs)
    (removed : U32) (canRemove : (removed.val : Int) ≤ max 0 (b.exponent.val - a.exponent.val))
    (reduced : a.exponent.val + removed.val < b.exponent.val → wordsValue a.coefficient.val % 10 ≠ 0) :
    ∃ result, fixed_modulo.modulo_aligned a b gap removed = .ok result ∧
      RemainderResult (requiredRemainder (refValue a (a.exponent.val + removed.val))
        (refValue b b.exponent.val)) result := by
  let A := wordsValue a.coefficient.val
  let B := wordsValue b.coefficient.val
  have bPos : 0 < B := validB.positive
  have safeExp : a.exponent.val + removed.val ≤ max a.exponent.val b.exponent.val := by omega
  obtain ⟨increment, incrRun, incrValue⟩ := c.fromU32Holds removed
  obtain ⟨raised, raiseRun, raiseValue⟩ := checked (IScalar.add_spec (x := a.exponent) (y := increment)
    (by
      have lower : (-9223372036854775808 : Int) ≤ a.exponent.val := a.exponent.hBounds.1
      rw [IScalar.min_I64_eq]
      omega) (by
      have ha : a.exponent.val < 9223372036854775808 := a.exponent.hBounds.2
      have hb : b.exponent.val < 9223372036854775808 := b.exponent.hBounds.2
      rw [IScalar.max_I64_eq]
      omega))
  have exponent : raised.val = a.exponent.val + removed.val := raiseValue.trans (by rw [incrValue])
  obtain ⟨distance, distanceRun, distanceValue⟩ := remaining_limit gap removed (by omega)
  obtain ⟨aBits, aRun, aCap, aFits⟩ := validA.bits
  obtain ⟨bBits, bRun, bCap, bFits⟩ := validB.bits
  unfold fixed_modulo.modulo_aligned
  simp only [fixed_exact.normalized.ExactDecimalRef.parts, Std.bind_ok, Std.uncurry_apply_pair,
    incrRun, raiseRun, Std.lift, distanceRun]
  by_cases hOrder : b.exponent ≤ raised
  · simp only [ite_eq_left hOrder, aRun, bRun, Std.bind_ok, Std.uncurry_apply_pair]
    have hOrderV : b.exponent.val ≤ raised.val := hOrder
    have dist : raised.val = b.exponent.val + distance.val := by omega
    obtain ⟨width, widthRun, widthFits⟩ :=
      width_bounds distance aBits bBits aCap A B aFits bFits
    have fits : WidthFits width (A * 10 ^ distance.val) B := by cases width <;> exact widthFits
    have math : requiredRemainder (refValue a (a.exponent.val + removed.val)) (refValue b b.exponent.val) =
        decimalValue (signedCoefficient b.negative
          (floorMagnitude (A * 10 ^ distance.val) B (a.negative != b.negative))) b.exponent.val := by
      unfold refValue
      rw [← exponent, dist, ← decimalValue_scale]
      exact remainder_aligned _ _ _ _ _ bPos
    rw [math, widthRun, Std.bind_ok]
    exact modulo_workspaces_correct c shifted a b validA validB (.Dividend distance)
      b.exponent width fits (fun _ clash => by cases clash)
  · simp only [ite_eq_right hOrder, aRun, bRun, Std.bind_ok, Std.uncurry_apply_pair]
    have hOrderV : ¬ b.exponent.val ≤ raised.val := hOrder
    have dist : b.exponent.val = raised.val + distance.val := by omega
    obtain ⟨width, widthRun, widthFits⟩ :=
      width_bounds distance bBits aBits bCap B A bFits aFits
    have fits : WidthFits width A (B * 10 ^ distance.val) := by
      cases width
      · exact ⟨widthFits.2, widthFits.1⟩
      · exact ⟨widthFits.2, widthFits.1⟩
      · trivial
    have math : requiredRemainder (refValue a (a.exponent.val + removed.val)) (refValue b b.exponent.val) =
        decimalValue (signedCoefficient b.negative
          (floorMagnitude A (B * 10 ^ distance.val) (a.negative != b.negative))) raised.val := by
      unfold refValue
      rw [← exponent]
      conv_lhs =>
        enter [2, 2]
        rw [dist]
      rw [← decimalValue_scale]
      exact remainder_aligned _ _ _ _ _ (Nat.mul_pos bPos (Nat.pow_pos (by decide)))
    rw [math, widthRun, Std.bind_ok]
    exact modulo_workspaces_correct c shifted a b validA validB (.Divisor distance)
      raised width fits (by
        intro n equal
        cases equal
        exact ⟨by omega, reduced (by omega)⟩)

private theorem valid_operand_from_trim {input : List U64} (d : fixed_exact.normalized.ExactDecimalRef)
    (used : Usize) (contents : d.coefficient.val = input.take used.val)
    (trimmed : Trimmed input used.val) (size : input.length ≤ 4)
    (positive : 0 < wordsValue input) : ModuloOperand d := by
  have sum : wordsValue d.coefficient.val = wordsValue input := contents ▸ trimmed.value
  have ne : d.coefficient.val ≠ [] := by
    intro empty
    rw [empty, words_nil] at sum
    omega
  refine ⟨?_, ⟨d.coefficient.val.getLast ne, List.getLast?_eq_some_getLast ne, ?_⟩⟩
  · rw [contents, List.length_take]
    exact (Nat.min_le_right _ _).trans size
  · apply Nat.pos_of_ne_zero
    exact trimmed.2.2 _ (contents ▸ List.getLast?_eq_some_getLast ne)

private theorem operand_view (c : Contracts) (d : FixedExactDecimal)
    (positive : 0 < coefficientValue d.coefficient) :
    ∃ r, operand d = .ok r ∧ ModuloOperand r ∧
      wordsValue r.coefficient.val = coefficientValue d.coefficient ∧
      r.exponent = d.exponent ∧ r.negative = d.negative := by
  obtain ⟨s, used, run, contents, trim⟩ := operand_correct c d
  refine ⟨_, run, valid_operand_from_trim _ used contents trim (by simp) positive,
    contents ▸ trim.value, rfl, rfl⟩

private theorem exact_ref (a : FixedExactDecimal) (r : fixed_exact.normalized.ExactDecimalRef)
    (coeff : wordsValue r.coefficient.val = coefficientValue a.coefficient)
    (e : r.exponent = a.exponent) (neg : r.negative = a.negative) :
    refValue r r.exponent.val = exactValue a := by
  rw [refValue, coeff, e, neg]
  rfl

private theorem ModuloOperand.zero_test {a : fixed_exact.normalized.ExactDecimalRef}
    (valid : ModuloOperand a) : a.is_zero = .ok false := by
  have nz : a.coefficient.length ≠ 0 := Nat.ne_of_gt valid.nonempty
  simp [fixed_exact.normalized.ExactDecimalRef.is_zero, core.slice.Slice.is_empty, nz]

private theorem narrow_operand_view (c : Contracts) (input : Array U64 2#usize)
    (e : I64) (negative : Bool) (pos : 0 < wordsValue input.val) :
    ∃ r, fixed_exact.normalized.ExactDecimalRef.from_narrow input e negative = .ok r ∧
      ModuloOperand r ∧ wordsValue r.coefficient.val = wordsValue input.val ∧
      r.exponent = e ∧ r.negative = negative := by
  obtain ⟨s, used, run, contents, trim⟩ := from_words_correct c input.to_slice
    (by rw [slice_array_val, Array.length_eq]; decide) e negative
  refine ⟨⟨s, e, negative⟩, ?_, ?_, ?_, rfl, rfl⟩
  · simpa only [fixed_exact.normalized.ExactDecimalRef.from_narrow, Std.lift, Std.bind_ok] using run
  · exact valid_operand_from_trim _ used contents trim
      (by rw [slice_array_val, Array.length_eq]; decide) (by simpa only [slice_array_val] using pos)
  · rw [contents, trim.value, slice_array_val]

private theorem strip_reference_correct (c : Contracts) (tz : TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros)
    (a : fixed_exact.normalized.ExactDecimalRef) (valid : ModuloOperand a) (gap : U64) :
    ∃ (out : fixed_exact.normalized.ExactDecimalRef) (removed : U32),
      (match a.coefficient.val.length with
      | 1 => do
        let word ← Slice.index_usize a.coefficient 0#usize
        let (coefficient, count) ← decimal_factors.strip_u64_trailing_zeros word gap
        let r ← fixed_exact.normalized.ExactDecimalRef.from_narrow
          (Array.make 2#usize [coefficient, 0#u64]) a.exponent a.negative
        ok (r.coefficient, r.exponent, r.negative, count)
      | 2 => do
        let word ← U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read a.coefficient
        let (coefficient, count) ← decimal_factors.strip_u128_trailing_zeros word gap
        let low ← Std.lift (UScalar.cast .U64 coefficient)
        let upper ← coefficient >>> 64#i32
        let high ← Std.lift (UScalar.cast .U64 upper)
        let r ← fixed_exact.normalized.ExactDecimalRef.from_narrow
          (Array.make 2#usize [low, high]) a.exponent a.negative
        ok (r.coefficient, r.exponent, r.negative, count)
      | _ => do
        let word ← Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read a.coefficient
        let (coefficient, count) ← decimal_factors.Uint256.remove_decimal_padding word gap
        let r ← fixed_exact.normalized.ExactDecimalRef.from_wide coefficient a.exponent a.negative
        ok (r.coefficient, r.exponent, r.negative, count)) =
      .ok (out.coefficient, out.exponent, out.negative, removed) ∧
      ModuloOperand out ∧ out.exponent = a.exponent ∧ out.negative = a.negative ∧
      removed.val ≤ gap.val ∧
      wordsValue a.coefficient.val = wordsValue out.coefficient.val * 10 ^ removed.val ∧
      (removed.val < gap.val → wordsValue out.coefficient.val % 10 ≠ 0) := by
  let s := a.coefficient
  have pos : 0 < wordsValue s.val := valid.positive
  have lenPos : 0 < s.val.length := valid.nonempty
  have lenBound : s.val.length ≤ 4 := valid.length
  interval_cases len : s.val.length
  · obtain ⟨w, read, wv⟩ := read_u64_correct s len
    obtain ⟨⟨coef, removed⟩, strip, obs⟩ := strip_u64_correct w gap (wv ▸ pos)
    let row := Array.make 2#usize [coef, 0#u64]
    have rowV : wordsValue row.val = coef.val := by
      simp [row, show (0#u64).val = 0 from rfl]
    have eq : wordsValue s.val = coef.val * 10 ^ removed.val := wv ▸ obs.value
    have cp : 0 < coef.val := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at eq
      omega
    obtain ⟨r, run, vr, rv, er, nr⟩ := narrow_operand_view c row a.exponent a.negative (by omega)
    refine ⟨r, removed, ?_, vr, er, nr, obs.bound, ?_, ?_⟩
    · change payload.read_u64 s = .ok w at read
      change Slice.index_usize s 0#usize = .ok w at read
      simp only [show a.coefficient = s from rfl, read, Std.bind_tc_eq, Std.bind_ok, strip,
        show Array.make 2#usize [coef, 0#u64] = row from rfl, run]
    · rwa [rv, rowV]
    · rw [rv, rowV]
      exact obs.stopped
  · obtain ⟨w, read, wv⟩ := read_u128_correct s (by rw [len]; decide) (by rw [len])
    obtain ⟨⟨coef, removed⟩, strip, obs⟩ := strip_u128_correct tz w gap (wv ▸ pos)
    obtain ⟨high, shift, pack⟩ := two_words_split coef
    let row := Array.make 2#usize [UScalar.cast .U64 coef, UScalar.cast .U64 high]
    have rowV : wordsValue row.val = coef.val := by simpa only [row, Array.make_val] using pack
    have eq : wordsValue s.val = coef.val * 10 ^ removed.val := wv ▸ obs.value
    have cp : 0 < coef.val := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at eq
      omega
    obtain ⟨r, run, vr, rv, er, nr⟩ := narrow_operand_view c row a.exponent a.negative (by omega)
    refine ⟨r, removed, ?_, vr, er, nr, obs.bound, ?_, ?_⟩
    · simp only [show a.coefficient = s from rfl, read, Std.bind_ok, strip,
        Std.uncurry_apply_pair, Std.lift, shift, show Array.make 2#usize [UScalar.cast .U64 coef, UScalar.cast .U64 high] = row from rfl, run]
    · rwa [rv, rowV]
    · rw [rv, rowV]
      exact obs.stopped
  all_goals
    obtain ⟨w, read, wv⟩ := read_uint256_correct s (by simpa only [len] using lenBound)
    obtain ⟨coef, removed, strip, bound, _, eq, _, stops⟩ := c.padding w gap
    have cp : 0 < coefficientValue coef := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at eq
      omega
    obtain ⟨r, run, vr, rv, er, nr⟩ := operand_view c ⟨coef, a.exponent, a.negative⟩ cp
    refine ⟨r, removed, ?_, vr, er, nr, bound, ?_, ?_⟩
    · simp only [show a.coefficient = s from rfl, read, Std.bind_ok, strip,
        Std.uncurry_apply_pair, ← show operand ⟨coef, a.exponent, a.negative⟩ =
          fixed_exact.normalized.ExactDecimalRef.from_wide coef a.exponent a.negative from rfl, run]
    · exact wv ▸ (rv ▸ eq)
    · rw [rv]
      exact stops (Nat.ne_of_gt (wv ▸ pos))

theorem targetOfRemainders (c : Contracts)
    (_remainder_correct : ∀ (a d : Uint256), 0 < coefficientValue d →
      ∃ r, fixed_modulo.remainder a d = .ok r ∧
        coefficientValue r = coefficientValue a % coefficientValue d)
    (shifted_remainder_correct : ∀ (a d : Uint256) (n : U64), 0 < coefficientValue d →
      ∃ r, fixed_modulo.shifted_remainder a n d = .ok r ∧
        coefficientValue r = (coefficientValue a * 10^n.val) % coefficientValue d) :
    Target run := by
  intro a b
  by_cases bz : coefficientValue b.coefficient = 0
  · exact ⟨.Err .DivisionByZero, (modulo_on_zero c a b).1 bz, exactValue_zero b bz⟩
  by_cases az : coefficientValue a.coefficient = 0
  · refine ⟨.Ok fixed_exact.normalized.ExactDecimal.ZERO, (modulo_on_zero c a b).2 bz az,
      exactValue_nonzero b bz, ?_⟩
    rw [exactValue_zero _ zero_value, exactValue_zero a az]
    simp [requiredRemainder, quotientProduct, floorQuotient,
      show Rat.floor (0 : ℚ) = 0 by decide]
  obtain ⟨x, xr, xv, xc, xe, xn⟩ := operand_view c a (Nat.pos_of_ne_zero az)
  obtain ⟨y, yr, yv, yc, ye, yn⟩ := operand_view c b (Nat.pos_of_ne_zero bz)
  have xa := exact_ref a x xc xe xn
  have yb := exact_ref b y yc ye yn
  have finish (out : RawModuloResult) (observation :
      RemainderResult (requiredRemainder (exactValue a) (exactValue b)) out) :
      AllowedResult a b (resultView out) := by
    cases out with
    | Ok n => exact ⟨exactValue_nonzero b bz, observation⟩
    | Err e =>
      cases e with
      | DivisionByZero => exact False.elim observation
      | CoefficientOverflow => exact ⟨exactValue_nonzero b bz, observation⟩
  unfold run withOperands
  rw [xr, Std.bind_ok, yr, Std.bind_ok]
  unfold fixed_modulo.decimal_modulo
  simp only [yv.zero_test, xv.zero_test, Std.bind_ok, Bool.false_eq_true, ite_false,
    fixed_exact.normalized.ExactDecimalRef.parts, Std.uncurry_apply_pair]
  obtain ⟨gap, gapRun, gapValue⟩ := c.absDiffHolds x.exponent y.exponent
  rw [gapRun, Std.bind_ok]
  by_cases h : y.exponent ≤ x.exponent
  · rw [ite_eq_left h]
    obtain ⟨out, outRun, value⟩ := modulo_aligned_correct c shifted_remainder_correct
      x y xv yv gap gapValue 0#u32 (by change (0 : Int) ≤ max 0 _; exact le_max_left _ _) (by
        have hh : y.exponent.val ≤ x.exponent.val := h
        intro clash
        change x.exponent.val + 0 < y.exponent.val at clash
        omega)
    refine ⟨out, outRun, finish out ?_⟩
    simpa only [show (0#u32).val = 0 from rfl, Nat.cast_zero, Int.add_zero, xa, yb] using value
  · rw [ite_eq_right h]
    have hv : x.exponent.val < y.exponent.val := by
      change ¬ y.exponent.val ≤ x.exponent.val at h
      omega
    obtain ⟨r, removed, strip, valid, re, rn, count, coeff, fully⟩ := strip_reference_correct c c.trailingZerosHolds x xv gap
    have countFits : (removed.val : Int) ≤ max 0 (y.exponent.val - r.exponent.val) := by
      rw [re]
      omega
    have adjustedGap : gap.val = (r.exponent.val - y.exponent.val).natAbs := by simpa only [re] using gapValue
    have stopped : r.exponent.val + removed.val < y.exponent.val →
        wordsValue r.coefficient.val % 10 ≠ 0 := by
      intro left
      rw [re] at left
      exact fully (by omega)
    have preserved : refValue r (r.exponent.val + removed.val) = exactValue a := by
      rw [← xa, refValue, refValue, coeff, ← decimalValue_scale, re, rn]
    obtain ⟨out, outRun, value⟩ := modulo_aligned_correct c shifted_remainder_correct
      r y valid yv gap adjustedGap removed countFits stopped
    refine ⟨out, ?_, finish out (by simpa only [preserved, yb] using value)⟩
    have execStrip := congrArg
      (fun r => Std.bind r (fun (words, e, negative, count) =>
        fixed_modulo.modulo_aligned ⟨words, e, negative⟩ y gap count)) strip
    have runAligned := execStrip.trans (by
      simp only [Std.bind_ok]
      cases r
      exact outRun)
    exact runAligned

end Feelite.DecimalModuloProof
