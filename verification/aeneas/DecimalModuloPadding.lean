import DecimalModuloWords

namespace Feelite.DecimalModuloProof
open Aeneas Aeneas.Std Result
open DecimalModuloPremises DecimalModuloSpec
open feelite_decnum

theorem raise_exponent_correct (c : Contracts) (a : Uint256) (base ceiling : I64)
    (h : base.val ≤ ceiling.val) (ha : coefficientValue a ≠ 0) :
    ∃ (gap : U64) (reduced : Uint256) (removed : U32) (increment e : I64),
      feelite_decnum.core.num.I64.abs_diff base ceiling = .ok gap ∧
      decimal_factors.Uint256.remove_decimal_padding a gap = .ok (reduced, removed) ∧
      I64.Insts.CoreConvertFromU32.from removed = .ok increment ∧
      base + increment = (.ok e : Result I64) ∧
      (gap.val : Int) = ceiling.val - base.val ∧ e.val = base.val + removed.val ∧ e.val ≤ ceiling.val ∧ coefficientValue reduced ≠ 0 ∧
      coefficientValue a = coefficientValue reduced * 10 ^ removed.val ∧
      (e.val < ceiling.val → coefficientValue reduced % 10 ≠ 0) := by
  obtain ⟨gap, hg, hgap⟩ := c.absDiffHolds base ceiling
  obtain ⟨reduced, removed, hremove, hle, _, hcoeff, _, hrest⟩ := c.padding a gap
  have hred : coefficientValue reduced ≠ 0 := by
    intro zero
    exact ha (by simp [hcoeff, zero])
  obtain ⟨increment, hi, hiv⟩ := c.fromU32Holds removed
  have hgev : (gap.val : Int) = ceiling.val - base.val := by omega
  have hupper : base.val + increment.val ≤ ceiling.val := by omega
  obtain ⟨e, he, hev⟩ := checked (I64.add_spec (x := base) (y := increment) (by scalar_tac) (by scalar_tac))
  exact ⟨gap, reduced, removed, increment, e, hg, hremove, hi, he, hgev, by omega, by omega, hred,
    hcoeff, fun hh => hrest ha (by omega)⟩

theorem decimalValue_remove (coef : Nat) (n : Nat) (e : Int) (negative : Bool) :
    decimalValue (if negative then -((coef * 10 ^ n : Nat) : Int) else ((coef * 10 ^ n : Nat) : Int)) e =
      decimalValue (if negative then -(coef : Int) else (coef : Int)) (e + n) := by
  rw [decimalValue, decimalValue, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
  cases negative <;> simp <;> ring

private theorem widened (e : I64) : (core.convert.num.FromI128I64.from e).val = e.val :=
  core.convert.num.FromI128I64.from_val_eq e

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem stored_wide_correct (a : Uint256) (e : I64) (negative : Bool) :
    ∃ sc, fixed_exact.normalized.StoredCoefficient.from_wide a = .ok sc ∧
      ∃ d, fixed_exact.normalized.StoredCoefficient.decimal sc e negative = .ok d ∧
        exactValue (toFixed d) = exactValue ⟨a, e, negative⟩ := by
  obtain ⟨lo, hi, upper, top, hw⟩ := four_words a.val a.property
  have hval : coefficientValue a = lo.val + radix * (hi.val + radix * (upper.val + radix * top.val)) := by
    rw [coefficient_words, hw]
    simp
  unfold fixed_exact.normalized.StoredCoefficient.from_wide
  try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.from_wide
  simp only [Array.index_usize,
    Array.getElem?_Usize_eq, hw, show (0#usize).val = 0 from rfl,
    show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
    show (3#usize).val = 3 from rfl, List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  split
  · split
    · change coefficientValue a = lo.val + radix * (hi.val + radix * (0 + radix * 0)) at hval
      simp only [Nat.mul_zero, Nat.add_zero] at hval
      have shift := U128.ShiftLeft_IScalar_spec (core.convert.num.FromU128U64.from hi)
        64#i32 (by decide) (by decide)
      first
      | unfold decimal_limb.coefficient_u128
      | unfold _root_.feelite_decnum.decimal_limb.coefficient_u128
      obtain ⟨high, hhigh, hh⟩ := checked shift
      simp only [Std.lift, Std.bind_ok, hhigh]
      let coef := high ||| core.convert.num.FromU128U64.from lo
      have hcoef : coef.val = coefficientValue a := by
        have hhi : hi.val < radix := U64.lt_succ_max hi
        have hlo : lo.val < radix := U64.lt_succ_max lo
        have hshift : hi.val <<< 64 < U128.size := by
          rw [Nat.shiftLeft_eq]
          rw [U128.size, U128.numBits, UScalarTy.numBits]
          change hi.val * radix < radix * radix
          exact Nat.mul_lt_mul_of_pos_right hhi (by decide)
        change (high ||| core.convert.num.FromU128U64.from lo).val = _
        rw [UScalar.val_or, hh.1, core.convert.num.FromU128U64.from_val_eq,
          core.convert.num.FromU128U64.from_val_eq]
        change (hi.val <<< 64) % U128.size ||| lo.val = _
        rw [Nat.mod_eq_of_lt hshift, ← Nat.shiftLeft_add_eq_or_of_lt (i := 64) hlo,
          Nat.shiftLeft_eq, hval]
        change hi.val * radix + lo.val = lo.val + radix * hi.val
        ring
      refine ⟨.Narrow coef, rfl, ?_⟩
      unfold fixed_exact.normalized.StoredCoefficient.decimal
      try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal
      dsimp only
      generalize hc : coef = storedCoefficient at hcoef ⊢
      split
      · refine ⟨_, rfl, ?_⟩
        have hz : coefficientValue a = 0 := by
          rw [← hcoef]
          rfl
        with_unfolding_all change exactValue (toFixed (.Narrow ⟨0#u128, 0#i64, false⟩)) = _
        cases negative <;> simp [exactValue, narrow_value, hz, decimalValue]
      · refine ⟨_, rfl, ?_⟩
        change decimalValue (if negative then -(coefficientValue (toFixed (.Narrow
          ⟨storedCoefficient, e, negative⟩)).coefficient : Int)
          else coefficientValue (toFixed (.Narrow ⟨storedCoefficient, e, negative⟩)).coefficient) e.val =
          decimalValue (if negative then -(coefficientValue a : Int) else coefficientValue a) e.val
        rw [narrow_value, hcoef]
    · exact ⟨.Wide a, rfl, .Wide ⟨a, e, negative⟩, rfl, rfl⟩
  · exact ⟨.Wide a, rfl, .Wide ⟨a, e, negative⟩, rfl, rfl⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem result_correct (c : Contracts) (a : Uint256) (e : I64) (negative : Bool) :
    ∃ stored, fixed_modulo.result Uint256.Insts.Feelite_decnumFixed_moduloWorkspaceNonzeroDivisor a e negative =
      .ok (.Ok stored) ∧ exactValue (toFixed stored) = exactValue ⟨a, e, negative⟩ := by
  unfold fixed_modulo.result fixed_exact.normalized.normalize
  try unfold _root_.feelite_decnum.fixed_exact.normalized.normalize
  have zeroTest :
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.is_zero a =
        .ok (decide (coefficientValue a = 0)) := by
    with_unfolding_all exact is_zero_correct a
  simp only [Std.lift, Std.bind_ok, zeroTest]
  by_cases ha : coefficientValue a = 0
  · refine ⟨.Narrow ⟨0#u128, 0#i64, false⟩, ?_, ?_⟩
    · simp [ha, core.result.Result.map_err]
      all_goals with_unfolding_all rfl
    · cases negative <;> simp [exactValue, decimalValue, narrow_value, ha]
  · let m := core.convert.num.FromI128I64.from core.num.I64.MAX
    let w := core.convert.num.FromI128I64.from e
    have hm : m.val = 9223372036854775807 := widened _
    have hw : w.val = e.val := widened _
    have he := e.hBounds
    change -9223372036854775808 ≤ e.val ∧ e.val < 9223372036854775808 at he
    have le : ¬ m < w := by scalar_tac
    have le' : ¬ core.convert.num.FromI128I64.from core.num.I64.MAX <
        core.convert.num.FromI128I64.from e := le
    simp only [ha, decide_false, Bool.false_eq_true, ite_false, le']
    obtain ⟨diff, hdiff, hdiffval⟩ := checked (I128.sub_spec (x := m) (y := w) (by scalar_tac) (by scalar_tac))
    rw [hdiff, Std.bind_ok]
    let cap := UScalar.hcast .I128 core.num.U64.MAX
    have hcap : cap.val = 18446744073709551615 := by decide
    have hmin : diff.val ≤ cap.val := by omega
    have hnonneg : 0 ≤ diff.val := by omega
    have hlimit : ((scalarStripLimit diff).val : Int) = m.val - w.val := by
      unfold scalarStripLimit
      rw [IScalar.hcast_val_eq]
      change (((core.cmp.impls.OrdI128.min diff cap).val % 18446744073709551616).toNat : Int) = _
      rw [core.cmp.impls.OrdI128.min_val, min_eq_left hmin,
        Int.emod_eq_of_lt hnonneg (by omega), Int.toNat_of_nonneg hnonneg, hdiffval]
    change ∃ stored, _ = (.ok (.Ok stored) : Result RawModuloResult) ∧ _
    obtain ⟨reduced, removed, hstrip, hbound, hval⟩ := strip_wide_correct c a diff
    rw [hstrip]
    obtain ⟨increment, widen, hinc⟩ := c.widenU32Holds removed
    obtain ⟨next, hnext, hnextval⟩ := checked (I128.add_spec (x := w) (y := increment)
      (by scalar_tac) (by scalar_tac))
    obtain ⟨z, hz, hzval⟩ := (c.toI64Holds next).1 (by
      unfold FitsI64
      omega)
    obtain ⟨sc, hsc, d, hd, hv⟩ := stored_wide_correct reduced z negative
    refine ⟨d, ?_, ?_⟩
    · simp only [hsc, widen, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      have hnext' : core.convert.num.FromI128I64.from e + increment =
          (ok next : Result I128) := hnext
      simp only [Std.uncurry_apply_pair, hnext', Std.bind_ok]
      first
      | rw [hz]
      | have cast :
          _root_.feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from next =
            .ok (.Ok z) := by with_unfolding_all exact hz
        rw [cast]
      simp only [core.result.Result.map_err, Std.bind_ok]
      with_unfolding_all
        change Std.bind (Std.bind (fixed_exact.normalized.StoredCoefficient.decimal sc z negative)
          (fun value => .ok (.Ok value : core.result.Result fixed_exact.normalized.ExactDecimal
            fixed_exact.normalized.FixedExactError))) _ = _
      simp only [hd, Std.bind_ok]
    · change _ = decimalValue _ e.val
      rw [hv]
      change decimalValue _ z.val = decimalValue _ e.val
      rw [show z.val = e.val + removed.val by omega, hval]
      exact (decimalValue_remove (coefficientValue reduced) removed.val e.val negative).symm

theorem scalar_result_correct {C M : Type} (ws : fixed_modulo.Workspace C M)
    (magnitude : C → Nat) (normalize :
      NormalizePremise magnitude (fixed_exact.normalized.normalize
        ws.fixed_exactnormalizedCoefficientInst.NormalizationInst))
    (a : C) (bound : magnitude a < 2 ^ 256) (e : I64) (negative : Bool) :
    ∃ stored, fixed_modulo.result ws a e negative = .ok (.Ok stored) ∧
      exactValue (toFixed stored) =
        decimalValue (if negative then -(magnitude a : Int) else magnitude a) e.val := by
  let w := core.convert.num.FromI128I64.from e
  have hw : w.val = e.val := widened e
  have he : FitsI64 w.val := by rw [hw]; exact e.hBounds
  obtain ⟨r, run, observation, _⟩ := normalize a w negative he
  cases r with
  | Ok stored =>
    refine ⟨stored, ?_, ?_⟩
    · unfold fixed_modulo.result
      simp only [Std.lift, Std.bind_ok, show core.convert.num.FromI128I64.from e = w from rfl,
        run, core.result.Result.map_err]
    · simpa only [NormalizationObservation, normalizationValue, hw] using observation
  | Err err =>
    cases err
    have h : Storable (normalizationValue (magnitude a) w negative) := by
      refine ⟨if negative then -(magnitude a : Int) else magnitude a, w.val, ?_, he, rfl⟩
      cases negative <;> simpa using bound
    exact (observation h).elim

structure StrippedScalar {ty : UScalarTy} (original limit : Nat) (out : UScalar ty × U32) : Prop where
  bound : out.2.val ≤ limit
  value : original = out.1.val * 10 ^ out.2.val
  stopped : out.2.val < limit → out.1.val % 10 ≠ 0

theorem strip_u64_correct (a : U64) (limit : U64) (positive : 0 < a.val) :
    ∃ out, decimal_factors.strip_u64_trailing_zeros a limit = .ok out ∧
      StrippedScalar a.val limit.val out := by
  unfold decimal_factors.strip_u64_trailing_zeros decimal_factors.strip_u64_trailing_zeros_loop
  apply checked
  refine loop.spec_decr_nat (fun s : U64 × U32 => s.1.val)
    (fun s => s.2.val ≤ limit.val ∧ a.val = s.1.val * 10 ^ s.2.val)
    (StrippedScalar a.val limit.val)
    (fun s => decimal_factors.strip_u64_trailing_zeros_loop.body limit s.1 s.2)
    (a, 0#u32) ?_ (by simp [show (0#u32).val = 0 from rfl])
  rintro ⟨word, removed⟩ ⟨bounded, value⟩
  dsimp only at bounded value
  have nonzero : word.val ≠ 0 := by
    intro h
    simp [h] at value
    omega
  have count : removed.val < 20 := by
    by_contra! h
    have huge := Nat.pow_le_pow_right (by decide : 0 < 10) h
    have lower := Nat.le_mul_of_pos_left (10 ^ removed.val) (Nat.pos_of_ne_zero nonzero)
    have upper : a.val < 18446744073709551616 := U64.lt_succ_max a
    omega
  have wordNonzero : word ≠ 0#u64 := by
    intro h
    exact nonzero (by rw [h]; rfl)
  unfold decimal_factors.strip_u64_trailing_zeros_loop.body
  simp only [Std.lift, Std.bind_ok, UScalar.lt_equiv, core.convert.num.FromU64U32.from_val_eq,
    bne_iff_ne, core.num.U64.is_multiple_of, UScalar.is_multiple_of,
    beq_iff_eq, show (10#u64).val = 10 from rfl]
  by_cases gap : removed.val < limit.val
  · rw [ite_eq_left gap, ite_eq_left wordNonzero]
    by_cases divisible : word.val % 10 = 0
    · simp only [divisible, ite_true]
      obtain ⟨q, divRun, qv⟩ := UScalar.div_spec word (y := 10#u64) (by decide)
      obtain ⟨n, addRun, nv⟩ := checked (UScalar.add_spec (x := removed) (y := 1#u32) (by
        rw [UScalar.max_U32_eq]
        change removed.val + 1 ≤ 4294967295
        omega))
      simp only [divRun, addRun, Std.bind_ok, WP.spec_ok]
      change (n.val ≤ limit.val ∧ a.val = q.val * 10 ^ n.val) ∧ q.val < word.val
      change n.val = removed.val + 1 at nv
      change q.val = word.val / 10 at qv
      have exactDivision : q.val * 10 = word.val := by
        rw [qv, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divisible)]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [nv, pow_succ, Nat.mul_comm (10 ^ removed.val), ← Nat.mul_assoc, exactDivision]
      exact value
    · simp only [divisible, ite_false, WP.spec_ok]
      exact ⟨bounded, value, fun _ => divisible⟩
  · rw [ite_eq_right gap, WP.spec_ok]
    exact ⟨bounded, value, fun h => (gap h).elim⟩

private theorem strip_places_lt {original reduced removed k : Nat} (pos : 0 < reduced)
    (value : original = reduced * 10 ^ removed) (bound : original < 10 ^ k) :
    removed < k := by
  by_contra! h
  have p := Nat.pow_le_pow_right (by decide : 0 < 10) h
  have v := Nat.le_mul_of_pos_left (10 ^ removed) pos
  omega

private theorem add_removed (a b : U32) (bound : a.val + b.val ≤ 64) :
    ∃ out : U32, a + b = Result.ok out ∧ out.val = a.val + b.val :=
  checked (UScalar.add_spec (x := a) (y := b) (by
    rw [UScalar.max_U32_eq]
    omega))

theorem remaining_limit (limit : U64) (removed : U32) (bound : removed.val ≤ limit.val) :
    ∃ remaining : U64, limit - core.convert.num.FromU64U32.from removed = Result.ok remaining ∧
      remaining.val = limit.val - removed.val := by
  have le : (core.convert.num.FromU64U32.from removed).val ≤ limit.val := by
    simpa only [core.convert.num.FromU64U32.from_val_eq] using bound
  obtain ⟨out, run, value, _⟩ := checked (U64.sub_spec le)
  exact ⟨out, run, by simpa only [core.convert.num.FromU64U32.from_val_eq] using value⟩

private theorem strip_exact_reconstruct {a b q n k : Nat}
    (initial : a = b * 10 ^ n) (step : b = q * 10 ^ k) :
    a = q * 10 ^ (n + k) := by
  rw [initial, step, pow_add, Nat.mul_comm (10 ^ n), Nat.mul_assoc]

private structure Strip128State (original limit : Nat) (s : U128 × U32) : Prop where
  wide : radix ≤ s.1.val
  remaining : s.2.val < limit
  value : original = s.1.val * 10 ^ s.2.val
  divisible : s.1.val % 10 = 0

private theorem strip_u128_chunks_step (tz : TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros) (a : U128) (limit : U64)
    (state : U128 × U32) (inv : Strip128State a.val limit.val state) :
    decimal_factors.strip_u128_chunks_loop.body limit state.1 state.2 ⦃ r =>
      match r with
      | .done out => StrippedScalar a.val limit.val out
      | .cont next => Strip128State a.val limit.val next ∧ next.1.val < state.1.val ⦄ := by
  obtain ⟨word, removed⟩ := state
  obtain ⟨wide, remaining, value, divisible⟩ := inv
  dsimp only at wide remaining value divisible
  have radixPos : 0 < radix := by decide
  have positive : 0 < word.val := by omega
  have absBound : a.val < (10 : Nat) ^ 39 :=
    (U128.lt_succ_max a).trans (by decide)
  have nSmall := strip_places_lt positive value absBound
  let low := UScalar.cast .U64 word
  have lowV : low.val = word.val % radix := UScalar.cast_val_eq .U64 word
  obtain ⟨zeroes, tzRun, _, tzV⟩ := tz low
  have even : low.val % 2 = 0 := by
    have h : word.val % 2 = 0 := Nat.mod_eq_zero_of_dvd
      (dvd_trans (by decide : 2 ∣ 10) (Nat.dvd_of_mod_eq_zero divisible))
    rwa [lowV, show radix = 2 * (2 ^ 63) from rfl, Nat.mod_mul_right_mod]
  have zPos : 1 ≤ zeroes.val := (tzV 1 (by decide)).1 (Nat.dvd_of_mod_eq_zero even)
  obtain ⟨room, roomRun, roomV⟩ := remaining_limit limit removed (by omega)
  let chunk := core.cmp.impls.OrdU32.min zeroes decimal_limb.POWER10_CHUNK_DIGITS
  have chunkV : chunk.val = min zeroes.val 19 := by
    unfold chunk
    rw [core.cmp.impls.OrdU32.min_val, decimal_limb.POWER10_CHUNK_DIGITS]
    rfl
  let amount := core.cmp.impls.OrdU64.min room (core.convert.num.FromU64U32.from chunk)
  have amountV : amount.val = min (limit.val - removed.val) (min zeroes.val 19) := by
    rw [core.cmp.impls.OrdU64.min_val, core.convert.num.FromU64U32.from_val_eq, roomV, chunkV]
  have aSmall : amount.val ≤ 19 := by omega
  let places := UScalar.cast .U32 amount
  have placesV : places.val = amount.val := cast_gap amount (by omega)
  have pSmall : places.val ≤ 19 := by omega
  have pPos : 0 < places.val := by omega
  have pRoom : removed.val + places.val ≤ limit.val := by omega
  obtain ⟨p, powerRun, powerV⟩ := small_power10_correct places pSmall
  let divisor := core.convert.num.FromU128U64.from p
  have divisorV : divisor.val = 10 ^ places.val :=
    (core.convert.num.FromU128U64.from_val_eq p).trans powerV
  have dPos : 0 < divisor.val := divisorV ▸ Nat.pow_pos (by decide)
  obtain ⟨quot, quotRun, quotV⟩ := UScalar.div_spec word (y := divisor) (by omega)
  change quot.val = word.val / divisor.val at quotV
  have prodBound : quot.val * divisor.val ≤ word.val := by
    rw [quotV]
    exact Nat.div_mul_le_self _ _
  obtain ⟨prod, mulRun, prodV⟩ := checked (UScalar.mul_spec (x := quot) (y := divisor) (by
    rw [UScalar.max_U128_eq]
    exact prodBound.trans (Nat.le_of_lt_succ (U128.lt_succ_max word))))
  obtain ⟨rem, subRun, remV, _⟩ := checked (U128.sub_spec (x := word) (y := prod) (by omega))
  change rem.val = word.val - prod.val at remV
  have repr : word.val = quot.val * divisor.val + rem.val := by omega
  have modV : rem.val = word.val % divisor.val := by
    have h := Nat.mod_add_div word.val divisor.val
    rw [← quotV, Nat.mul_comm divisor.val] at h
    omega
  have remLt : rem.val < divisor.val := modV ▸ Nat.mod_lt _ dPos
  let tail := UScalar.cast .U64 rem
  have tailV : tail.val = rem.val := by
    rw [UScalar.cast_val_eq]
    change rem.val % radix = rem.val
    exact Nat.mod_eq_of_lt (remLt.trans_le (divisorV ▸
      (Nat.pow_le_pow_right (by decide) pSmall).trans (by decide)))
  unfold decimal_factors.strip_u128_chunks_loop.body decimal_factors.trailing_zero_chunk
  simp only [Std.lift, Std.bind_ok, roomRun, show UScalar.cast .U64 word = low from rfl, tzRun,
    show core.cmp.impls.OrdU32.min zeroes decimal_limb.POWER10_CHUNK_DIGITS = chunk from rfl,
    show core.cmp.impls.OrdU64.min room (core.convert.num.FromU64U32.from chunk) = amount from rfl,
    show UScalar.cast .U32 amount = places from rfl, powerRun,
    show core.convert.num.FromU128U64.from p = divisor from rfl,
    quotRun, mulRun, subRun, show UScalar.cast .U64 rem = tail from rfl, bne_iff_ne]
  by_cases tZero : tail = 0#u64
  · rw [ite_eq_right (not_not_intro tZero)]
    have rz : rem.val = 0 := by rw [← tailV, tZero]; rfl
    have exactDivision : word.val = quot.val * 10 ^ places.val := by
      rw [repr, rz, divisorV, Nat.add_zero]
    obtain ⟨n, nRun, nv⟩ := add_removed removed places (by omega)
    rw [nRun, Std.bind_ok]
    have preserved : a.val = quot.val * 10 ^ n.val :=
      nv ▸ strip_exact_reconstruct value exactDivision
    have qPos : 0 < quot.val := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at exactDivision
      omega
    let maximum := core.convert.num.FromU128U64.from core.num.U64.MAX
    have maximumV : maximum.val = radix - 1 := by decide
    by_cases small : quot ≤ maximum
    · rw [ite_eq_left small]
      let q := UScalar.cast .U64 quot
      have smallV : quot.val ≤ maximum.val := small
      have qV : q.val = quot.val := by
        rw [UScalar.cast_val_eq]
        change quot.val % radix = quot.val
        exact Nat.mod_eq_of_lt (by
      have : 0 < radix := by decide
      omega)
      obtain ⟨rest, restRun, restV⟩ := remaining_limit limit n (by omega)
      obtain ⟨out, stripRun, obs⟩ := strip_u64_correct q rest (by omega)
      have outPos : 0 < out.1.val := by
        by_contra! h
        have v := obs.value
        simp [Nat.eq_zero_of_le_zero h] at v
        omega
      have combined : n.val + out.2.val ≤ 64 := by
        have total : n.val + out.2.val < 39 := strip_places_lt outPos
          (strip_exact_reconstruct preserved (show quot.val = out.1.val * 10 ^ out.2.val from qV ▸ obs.value)) absBound
        omega
      obtain ⟨count, countRun, countV⟩ := add_removed n out.2 combined
      have stripPair : decimal_factors.strip_u64_trailing_zeros q rest =
          Result.ok (out.1, out.2) := by simpa only [Prod.mk.eta] using stripRun
      simp only [show UScalar.cast .U64 quot = q from rfl, restRun, Std.bind_ok,
        stripPair, Std.uncurry_apply_pair, countRun, WP.spec_ok]
      have bnd := obs.bound
      refine ⟨show count.val ≤ limit.val by omega, ?_, ?_⟩
      · change a.val = (core.convert.num.FromU128U64.from out.1).val * 10 ^ count.val
        rw [core.convert.num.FromU128U64.from_val_eq, countV]
        exact strip_exact_reconstruct preserved (qV ▸ obs.value)
      · intro h
        change count.val < limit.val at h
        rw [core.convert.num.FromU128U64.from_val_eq]
        exact obs.stopped (by omega)
    · rw [ite_eq_right small]
      have large : radix ≤ quot.val := by
        change ¬ quot.val ≤ maximum.val at small
        have : 0 < radix := by decide
        omega
      by_cases finished : n.val = limit.val
      · have eq : core.convert.num.FromU64U32.from n = limit :=
          (UScalar.eq_equiv ..).mpr ((core.convert.num.FromU64U32.from_val_eq n).trans finished)
        simp only [eq, ite_true, WP.spec_ok]
        exact ⟨finished.le, preserved, fun h => (Nat.ne_of_lt h finished).elim⟩
      · have ne : core.convert.num.FromU64U32.from n ≠ limit := by
          intro h
          apply finished
          simpa only [core.convert.num.FromU64U32.from_val_eq] using congrArg UScalar.val h
        simp only [ne, ite_false, core.num.U128.is_multiple_of, UScalar.is_multiple_of, beq_iff_eq,
          show (10#u128).val = 10 from rfl, Std.bind_ok]
        by_cases again : quot.val % 10 = 0
        · simp only [again, ite_true, WP.spec_ok]
          have powerGe : 10 ≤ (10 : Nat) ^ places.val :=
            Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) pPos
          have grow := Nat.mul_le_mul_left quot.val powerGe
          exact ⟨⟨large, show n.val < limit.val by omega, preserved, again⟩, by omega⟩
        · simp only [again, ite_false, WP.spec_ok]
          exact ⟨show n.val ≤ limit.val by omega, preserved, fun _ => again⟩
  · rw [ite_eq_left tZero]
    have tPos : 0 < tail.val := Nat.pos_of_ne_zero (fun h => tZero ((UScalar.eq_equiv ..).mpr h))
    obtain ⟨out, stripRun, obs⟩ := strip_u64_correct tail core.num.U64.MAX tPos
    have oPos : 0 < out.1.val := by
      by_contra! h
      have v := obs.value
      simp [Nat.eq_zero_of_le_zero h] at v
      omega
    have removedSmall : out.2.val < places.val :=
      strip_places_lt oPos obs.value (by omega)
    have divided := obs.stopped (show out.2.val < core.num.U64.MAX.val from by
      change out.2.val < 18446744073709551615
      omega)
    have stripWord : decimal_factors.strip_word_trailing_zeros tail = Result.ok out := by
      unfold decimal_factors.strip_word_trailing_zeros
      have h : (tail != 0#u64) = true := (bne_iff_ne ..).mpr tZero
      simp only [h, massert, ite_true, Std.bind_ok, stripRun]
    have stripPair : decimal_factors.strip_word_trailing_zeros tail =
        Result.ok (out.1, out.2) := by simpa only [Prod.mk.eta] using stripWord
    simp only [stripPair, Std.bind_ok, Std.uncurry_apply_pair]
    obtain ⟨delta, diffRun, diffV, _⟩ := checked (U32.sub_spec (x := places) (y := out.2) (by omega))
    change delta.val = places.val - out.2.val at diffV
    have deltaPos : 0 < delta.val := by omega
    obtain ⟨scale, scaleRun, scaleV⟩ := small_power10_correct delta (by omega)
    let qScale := core.convert.num.FromU128U64.from scale
    have qScaleV : qScale.val = 10 ^ delta.val :=
      (core.convert.num.FromU128U64.from_val_eq scale).trans scaleV
    let last := core.convert.num.FromU128U64.from out.1
    have lastV : last.val = out.1.val := core.convert.num.FromU128U64.from_val_eq out.1
    have decomposition :
        word.val = (quot.val * qScale.val + last.val) * 10 ^ out.2.val := by
      rw [Nat.add_mul, Nat.mul_assoc, qScaleV, ← pow_add, show delta.val + out.2.val = places.val by omega,
        ← divisorV, lastV, ← obs.value, tailV, ← repr]
    have fits : quot.val * qScale.val + last.val ≤ word.val := decomposition ▸
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    obtain ⟨q', qRun, qV⟩ := checked (UScalar.mul_spec (x := quot) (y := qScale) (by
      rw [UScalar.max_U128_eq]
      have h := Nat.le_of_lt_succ (U128.lt_succ_max word)
      omega))
    obtain ⟨final, fRun, fV⟩ := checked (UScalar.add_spec (x := q') (y := last) (by
      rw [UScalar.max_U128_eq]
      have h := Nat.le_of_lt_succ (U128.lt_succ_max word)
      omega))
    obtain ⟨count, countRun, countV⟩ := add_removed removed out.2 (by omega)
    simp only [diffRun, Std.bind_ok, scaleRun,
      show core.convert.num.FromU128U64.from scale = qScale from rfl,
      show core.convert.num.FromU128U64.from out.1 = last from rfl, qRun, fRun, countRun,
      WP.spec_ok]
    refine ⟨show count.val ≤ limit.val by omega, ?_, ?_⟩
    · change a.val = final.val * 10 ^ count.val
      rw [countV]
      exact strip_exact_reconstruct value (by rwa [fV, qV])
    · intro _
      rw [fV, qV, qScaleV, lastV, Nat.add_mod]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt deltaPos)
      rw [hk, pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      exact divided

theorem strip_u128_correct (tz : TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros) (word : U128) (limit : U64)
    (positive : 0 < word.val) :
    ∃ out, decimal_factors.strip_u128_trailing_zeros word limit = .ok out ∧
      StrippedScalar word.val limit.val out := by
  unfold decimal_factors.strip_u128_trailing_zeros
  simp only [Std.lift, Std.bind_ok]
  let max := core.convert.num.FromU128U64.from core.num.U64.MAX
  have maxV : max.val = radix - 1 := by decide
  by_cases small : word ≤ max
  · rw [ite_eq_left small]
    let w := UScalar.cast .U64 word
    have le : word.val ≤ max.val := small
    have wv : w.val = word.val := by
      rw [UScalar.cast_val_eq]
      change word.val % radix = word.val
      exact Nat.mod_eq_of_lt (by
          have : 0 < radix := by decide
          omega)
    obtain ⟨out, run, obs⟩ := strip_u64_correct w limit (by omega)
    refine ⟨(core.convert.num.FromU128U64.from out.1, out.2), ?_, ?_⟩
    · simp only [show UScalar.cast .U64 word = w from rfl, run, Std.bind_ok]
      cases out
      rfl
    · exact ⟨obs.bound, by rw [core.convert.num.FromU128U64.from_val_eq, ← obs.value, wv],
        fun h => by simpa only [core.convert.num.FromU128U64.from_val_eq] using obs.stopped h⟩
  · rw [ite_eq_right small]
    by_cases lZero : limit = 0#u64
    · refine ⟨(word, 0#u32), by rw [ite_eq_left lZero], ⟨?_, ?_, ?_⟩⟩
      · change 0 ≤ limit.val
        omega
      · simp [show (0#u32).val = 0 from rfl]
      · rw [lZero]
        intro h
        change 0 < 0 at h
        omega
    · rw [ite_eq_right lZero]
      simp only [core.num.U128.is_multiple_of, UScalar.is_multiple_of,
        show (10#u128).val = 10 from rfl, beq_iff_eq, Std.bind_ok]
      by_cases d : word.val % 10 = 0
      · rw [ite_eq_left d]
        unfold decimal_factors.strip_u128_chunks decimal_factors.strip_u128_chunks_loop
        apply checked
        refine loop.spec_decr_nat (fun s : U128 × U32 => s.1.val)
          (Strip128State word.val limit.val) (StrippedScalar word.val limit.val)
          (fun s => decimal_factors.strip_u128_chunks_loop.body limit s.1 s.2) (word, 0#u32)
          (fun st inv => by
            have h := strip_u128_chunks_step tz word limit st inv
            convert h using 1
            funext r
            cases r <;> rfl) ⟨?_, ?_, ?_, d⟩
        · change ¬ word.val ≤ max.val at small
          change radix ≤ word.val
          have : 0 < radix := by decide
          omega
        · change 0 < limit.val
          exact Nat.pos_of_ne_zero (fun h => lZero ((UScalar.eq_equiv ..).mpr h))
        · simp [show (0#u32).val = 0 from rfl]
      · exact ⟨(word, 0#u32), by rw [ite_eq_right d],
          ⟨Nat.zero_le _, by simp [show (0#u32).val = 0 from rfl], fun _ => d⟩⟩

end Feelite.DecimalModuloProof
