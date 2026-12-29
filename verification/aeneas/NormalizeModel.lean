import NormalizeStorage

namespace Feelite.DecimalNormalization

open Aeneas Aeneas.Std
open Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec
open feelite_decnum.fixed_exact.normalized

theorem swap_backward {α : Type} (a b a' b' : α) :
    core.mem.swap a b = (b, a) ∧ core.mem.swap a' b' = (b', a') := ⟨rfl, rfl⟩

def storedMagnitude : StoredCoefficient → Nat
  | .Narrow n => n.val
  | .Wide n => coefficientValue n

def storedWidth : StoredCoefficient → Prop
  | .Narrow _ => True
  | .Wide n => 2 ^ 128 ≤ coefficientValue n

private theorem narrowMagnitude (n : NarrowDecimal) :
    coefficientValue (toFixed (.Narrow n)).coefficient = n.coefficient.val := by
  have fits : n.coefficient.val < radix * radix := U128.lt_succ_max n.coefficient
  have high : n.coefficient.val / radix < radix :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).2 fits
  change (n.coefficient.val % radix) % radix +
    radix * (n.coefficient.val / radix % radix + radix * (0 + radix * (0 + radix * 0))) =
      n.coefficient.val
  simp only [mul_zero, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt high, Nat.mod_add_div]

set_option linter.unusedTactic false in
private theorem decimal_ok (c : StoredCoefficient) (e : I64) (negative : Bool)
    (width : storedWidth c) (positive : 0 < storedMagnitude c)
    (reduced : e.val = MaxExponent ∨ storedMagnitude c % 10 ≠ 0) :
    ∃ d, StoredCoefficient.decimal c e negative = .ok d ∧
      NormalizeObservation (decimalValue (signedCoefficient (storedMagnitude c) negative) e.val) (.Ok d) ∧
      WidthCanonical (.Ok d) := by
  have canonical : ∀ s : DivisionSpec.FixedExactDecimal,
      coefficientValue s.coefficient = storedMagnitude c → s.exponent = e → Canonical s := by
    intro s mag exp
    constructor
    · omega
    · intro _ below div
      change s.exponent.val ≠ MaxExponent at below
      rw [mag] at div
      exact (reduced.resolve_left (by simpa only [exp] using below)) (Nat.mod_eq_zero_of_dvd div)
  cases c with
  | Narrow n =>
    have nz : n ≠ 0#u128 := fun eq => by simp [storedMagnitude, eq] at positive
    let d : ExactDecimal := .Narrow ⟨n, e, negative⟩
    have mag : coefficientValue (toFixed d).coefficient = n.val :=
      narrowMagnitude ⟨n, e, negative⟩
    refine ⟨d, ?_, ⟨?_, canonical (toFixed d) mag rfl⟩, trivial⟩
    · simp only [StoredCoefficient.decimal]
      try simp only [_root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal]
      split
      · exact (nz rfl).elim
      · rfl
    · change decimalValue (signedCoefficient (coefficientValue (toFixed d).coefficient) negative) e.val = _
      rw [mag]
      rfl
  | Wide n =>
    exact ⟨.Wide ⟨n, e, negative⟩, rfl, ⟨rfl, canonical _ rfl rfl⟩, width⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem normalize_zero {C : Type} (inst : Normalization C) (c : C)
    (e : I128) (negative : Bool) (zero : inst.is_zero c = .ok true) :
    normalize inst c e negative = .ok (.Ok ExactDecimal.ZERO) ∧
    NormalizeObservation (normalizeInputValue 0 e negative) (.Ok ExactDecimal.ZERO) ∧
    WidthCanonical (.Ok ExactDecimal.ZERO) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold feelite_decnum.fixed_exact.normalized.normalize
    try unfold _root_.feelite_decnum.fixed_exact.normalized.normalize
    simp only [zero, Std.bind_ok, ↓reduceIte]
    all_goals with_unfolding_all rfl
  · unfold NormalizeObservation ExactDecimal.ZERO
    constructor
    · cases negative <;> simp [normalizeInputValue, exactValue, toFixed, coefficientValue, decimalValue]
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => (h rfl).elim⟩
  · unfold ExactDecimal.ZERO
    trivial

private theorem reduced_overflow {q : Nat} {e : Int} (negative : Bool)
    (large : 2 ^ 256 ≤ q)
    (reduced : e = MaxExponent ∨ q % 10 ≠ 0) :
    ¬ FitsStorage (decimalValue (signedCoefficient q negative) e) := by
  have cap : e = MaxExponent → FitsStorage (decimalValue (signedCoefficient q negative) e) → False := by
    intro cap fits
    have h := above_max_storage_lower_bound negative (le_of_eq cap.symm) fits
    rw [cap, sub_self] at h
    simp at h
    omega
  intro fits
  rcases reduced with atCap | hq
  · exact cap atCap fits
  obtain ⟨c, f, bound, _, value⟩ := fits
  have notTen : ¬ (10 : Int) ∣ signedCoefficient q negative := by
    intro h
    have d : (10 : Int) ∣ (q : Int) := by
      cases negative <;> simpa [signedCoefficient] using h
    exact hq (Nat.mod_eq_zero_of_dvd (by exact_mod_cast d))
  rw [decimalValue_eq, decimalValue_eq] at value
  have fe : f ≤ e := by
    by_contra! ef
    have := (PublicClassificationSpecIndependent.normalForm_unique_le ef.le notTen value.symm).2
    omega
  let k := (e - f).toNat
  have ek : e = f + (k : Int) := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ e - f)]
    omega
  have hs : (10 : ℚ) ^ e = (10 : ℚ) ^ f * 10 ^ k := by
    conv_lhs => rw [ek]
    rw [zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast]
  have rational : (c : ℚ) = (signedCoefficient q negative : ℚ) * 10 ^ k := by
    apply mul_right_cancel₀ (zpow_ne_zero f (by decide : (10 : ℚ) ≠ 0))
    rw [value, hs]
    ring
  have integer : c = signedCoefficient q negative * (10 : Int) ^ k := by exact_mod_cast rational
  have magnitude : c.natAbs = q * 10 ^ k := by
    rw [integer, Int.natAbs_mul, Int.natAbs_pow]
    cases negative <;> simp [signedCoefficient]
  rw [magnitude] at bound
  have := Nat.le_mul_of_pos_right q (Nat.pow_pos (by decide : 0 < 10) (n := k))
  omega

structure NormalizationLeaves {C : Type} (inst : Normalization C) (c : C) (magnitude : Nat) : Prop where
  zero : inst.is_zero c = .ok (decide (magnitude = 0))
  pad : ∀ p, 0 < magnitude →
    ∃ r, inst.pad c p = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = magnitude * 10 ^ p.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ magnitude * 10 ^ p.val
  strip : ∀ (limit : I128), 0 ≤ limit.val → 0 < magnitude →
    ∃ r, ∃ q k : Nat, inst.strip c limit = .ok r ∧
      magnitude = q * 10 ^ k ∧ (k : Int) ≤ limit.val ∧
      ((k : Int) < limit.val → q % 10 ≠ 0) ∧
      match r with
      | .Ok (v, removed) => storedMagnitude v = q ∧ removed.val = k ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ q

private theorem maxI64Val : (core.num.I64.MAX : I64).val = MaxExponent := by
  unfold core.num.I64.MAX
  rw [IScalar.ofInt_val_eq]
  decide +kernel

def NormalizeSignedCast : Prop :=
  ∀ e : I128,
    (FitsI64 e.val →
      ∃ x, feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Ok x) ∧
        x.val = e.val) ∧
    (¬ FitsI64 e.val →
      ∃ err, feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Err err))

def NormalizeUnsignedCast : Prop :=
  ∀ e : I128, 0 ≤ e.val → e.val < 2 ^ 64 →
    ∃ x, feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Ok x) ∧
      (x.val : Int) = e.val

def NormalizeUnsignedRefusal : Prop :=
  ∀ e : I128, 2 ^ 64 ≤ e.val →
    ∃ err, feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from e = .ok (.Err err)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem normalize_observes_at_distance {C : Type} {inst : Normalization C} {magnitude : Nat}
    {c : C} (signedCast : NormalizeSignedCast) (unsignedCast : NormalizeUnsignedCast)
    (leaves : NormalizationLeaves inst c magnitude) (e : I128) (negative : Bool)
    (domain : DistanceFits e.val)
    (far : MaxExponent + 2 ^ 64 ≤ e.val → NormalizeUnsignedRefusal) :
    ∃ r, normalize inst c e negative = .ok r ∧
      NormalizeObservation (normalizeInputValue magnitude e negative) r ∧ WidthCanonical r := by
  by_cases zero : magnitude = 0
  · have run := normalize_zero inst c e negative (by simpa [zero] using leaves.zero)
    exact ⟨.Ok ExactDecimal.ZERO, by simpa only [zero] using run⟩
  have positive : 0 < magnitude := Nat.pos_of_ne_zero zero
  have nonzero : inst.is_zero c = .ok false := by simpa [zero] using leaves.zero
  let max := core.convert.num.FromI128I64.from core.num.I64.MAX
  have maxVal : max.val = MaxExponent := by
    change (core.convert.num.FromI128I64.from core.num.I64.MAX).val = _
    rw [core.convert.num.FromI128I64.from_val_eq, maxI64Val]
  have inputVal : normalizeInputValue magnitude e negative =
      decimalValue (signedCoefficient magnitude negative) e.val := rfl
  have fail_of {q : ℚ} (h : ¬ FitsStorage q) :
      NormalizeObservation q (.Err .Unrepresentable) :=
    fun fit => h ((stored_iff_fits q).1 fit)
  unfold DistanceFits at domain
  have eLo : -(2 ^ 127 : Int) ≤ e.val := e.hBounds.1
  have eHi : e.val < 2 ^ 127 := e.hBounds.2
  unfold NormalizeSignedCast at signedCast
  unfold NormalizeUnsignedCast at unsignedCast
  unfold NormalizeUnsignedRefusal at far
  try simp only [feelite.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from] at signedCast
  try simp only [feelite.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from] at unsignedCast far
  unfold feelite_decnum.fixed_exact.normalized.normalize
  try unfold _root_.feelite_decnum.fixed_exact.normalized.normalize
  simp only [nonzero, Std.lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp only [show core.convert.num.FromI128I64.from core.num.I64.MAX = max from rfl]
  by_cases above : max < e
  · rw [ite_eq_left above]
    have aboveVal : max.val < e.val := above
    rw [maxVal] at aboveVal
    obtain ⟨delta, sub, deltaVal⟩ := checked
      (IScalar.sub_spec (x := e) (y := max)
        (by rw [IScalar.min_I128_eq, maxVal]; unfold MaxExponent at *; omega)
        (by rw [IScalar.max_I128_eq, maxVal]; unfold MaxExponent at *; omega))
    have dlo : 0 ≤ delta.val := by omega
    by_cases dhi : delta.val < 2 ^ 64
    · obtain ⟨p, cast, hp⟩ := unsignedCast delta dlo dhi
      obtain ⟨out, run, spec⟩ := leaves.pad p positive
      simp only [sub, cast, Std.bind_ok, core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch, run]
      have shift : (e.val - MaxExponent).toNat = p.val := by omega
      cases out with
      | Err err =>
        cases err
        refine ⟨.Err .Unrepresentable, ?_, fail_of ?_, trivial⟩
        · simp [Std.bind_ok, Std.bind_tc_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        rw [inputVal]
        intro fits
        have lt := above_max_storage_lower_bound negative (by omega : MaxExponent ≤ e.val) fits
        rw [shift] at lt
        exact (Nat.not_lt_of_le spec) lt
      | Ok padded =>
        obtain ⟨mag, width⟩ := spec
        have pos : 0 < storedMagnitude padded := by
          rw [mag]
          exact Nat.mul_pos positive (Nat.pow_pos (by decide))
        obtain ⟨d, store, obs, canonical⟩ :=
          decimal_ok padded core.num.I64.MAX negative width pos (Or.inl maxI64Val)
        refine ⟨.Ok d, ?_, ?_, canonical⟩
        · simp only [Std.bind_ok]
          first
          | change Std.bind (StoredCoefficient.decimal padded core.num.I64.MAX negative)
              (fun n => .ok (core.result.Result.Ok n)) = _
            rw [store, Std.bind_ok]
          | rw [store]
            simp only [Std.bind_ok]
            rfl
        · rw [inputVal, ← show MaxExponent + (p.val : Int) = e.val by omega]
          rwa [maxI64Val, mag, scale_value_by_removal MaxExponent negative rfl] at obs
    · have exceeds : 2 ^ 64 ≤ delta.val := by omega
      obtain ⟨err, cast⟩ := far (by omega) delta exceeds
      refine ⟨.Err .Unrepresentable, ?_, fail_of ?_, trivial⟩
      · simp only [sub, cast, Std.bind_ok, Std.bind_tc_ok, core.result.Result.map_err,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        first
        | unfold feelite_decnum.fixed_exact.normalized.normalize.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
        | unfold _root_.feelite_decnum.fixed_exact.normalized.normalize.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
        simp only [Std.bind_ok, Std.bind_tc_ok]
        all_goals rfl
      rw [inputVal]
      intro fits
      have lt := above_max_storage_lower_bound negative (by omega : MaxExponent ≤ e.val) fits
      have places : 78 ≤ (e.val - MaxExponent).toNat := by omega
      have pow := Nat.pow_le_pow_right (by decide : 0 < 10) places
      have overflow : (2 : Nat) ^ 256 ≤ 10 ^ 78 := by decide
      have product := Nat.le_mul_of_pos_left (10 ^ (e.val - MaxExponent).toNat) positive
      omega
  · rw [ite_eq_right above]
    have below : e.val ≤ max.val := le_of_not_gt above
    rw [maxVal] at below
    obtain ⟨delta, sub, deltaVal⟩ := checked
      (IScalar.sub_spec (x := max) (y := e)
        (by rw [IScalar.min_I128_eq, maxVal]; unfold MaxExponent at *; omega)
        (by rw [IScalar.max_I128_eq, maxVal]; unfold MaxExponent at *; omega))
    have nonnegative : 0 ≤ delta.val := by omega
    obtain ⟨out, q, k, run, relation, kBound, stopped, spec⟩ :=
      leaves.strip delta nonnegative positive
    have canonical : e.val + (k : Int) = MaxExponent ∨ q % 10 ≠ 0 := by
      by_cases h : (k : Int) < delta.val
      · exact Or.inr (stopped h)
      · exact Or.inl (by omega)
    have value : normalizeInputValue magnitude e negative =
        decimalValue (signedCoefficient q negative) (e.val + (k : Int)) :=
      inputVal.trans (scale_value_by_removal e.val negative relation)
    have qpos : 0 < q := by
      by_contra! zeroQ
      simp [Nat.eq_zero_of_le_zero zeroQ] at relation
      omega
    have bounded : e.val + (k : Int) ≤ MaxExponent := by omega
    simp only [sub, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run]
    cases out with
    | Err err =>
      cases err
      refine ⟨.Err .Unrepresentable, ?_, fail_of ?_, trivial⟩
      · simp only [Std.bind_ok, Std.bind_tc_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      rw [value]
      exact reduced_overflow negative spec canonical
    | Ok out =>
      obtain ⟨v, removed⟩ := out
      obtain ⟨mag, count, width⟩ := spec
      obtain ⟨ex, add, exVal⟩ := checked
        (IScalar.add_spec (x := e) (y := removed)
          (by rw [IScalar.min_I128_eq]; omega)
          (by rw [IScalar.max_I128_eq]; unfold MaxExponent at bounded; omega))
      have exHi : ex.val < 2 ^ 63 := by unfold MaxExponent at bounded; omega
      simp only [Std.uncurry_apply_pair, add, Std.bind_ok]
      by_cases exLo : ex.val < -(2 ^ 63 : Int)
      · have refused : ¬ FitsI64 ex.val := by unfold FitsI64; omega
        obtain ⟨err, cast⟩ := (signedCast ex).2 refused
        refine ⟨.Err .Unrepresentable, ?_, fail_of ?_, trivial⟩
        · simp only [cast, Std.bind_ok, Std.bind_tc_ok, core.result.Result.map_err,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          first
          | unfold feelite_decnum.fixed_exact.normalized.normalize.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
          | unfold _root_.feelite_decnum.fixed_exact.normalized.normalize.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
          simp only [Std.bind_ok, Std.bind_tc_ok]
        have notCap : e.val + (k : Int) ≠ MaxExponent := by unfold MaxExponent; omega
        rw [value]
        exact normalized_below_min_refused negative (by omega) (canonical.resolve_left notCap)
      · have fits : FitsI64 ex.val := ⟨le_of_not_gt exLo, exHi⟩
        obtain ⟨stored, cast, storedVal⟩ := (signedCast ex).1 fits
        have canonical' : stored.val = MaxExponent ∨ storedMagnitude v % 10 ≠ 0 := by
          rw [storedVal, exVal, count, mag]
          exact canonical
        obtain ⟨d, store, obs, canonicalWidth⟩ :=
          decimal_ok v stored negative width (mag.symm ▸ qpos) canonical'
        refine ⟨.Ok d, ?_, ?_, canonicalWidth⟩
        · simp only [cast, Std.bind_ok, core.result.Result.map_err]
          change Std.bind (StoredCoefficient.decimal v stored negative)
            (fun n => .ok (core.result.Result.Ok n)) = _
          rw [store, Std.bind_ok]
        · rw [storedVal, exVal, count, mag] at obs
          exact value.symm ▸ obs

theorem normalize_observes {C : Type} {inst : Normalization C} {magnitude : Nat}
    {c : C} (signedCast : NormalizeSignedCast) (unsignedCast : NormalizeUnsignedCast)
    (leaves : NormalizationLeaves inst c magnitude) (e : I128) (negative : Bool)
    (domain : InNormalizeDomain e) :
    ∃ r, normalize inst c e negative = .ok r ∧
      NormalizeObservation (normalizeInputValue magnitude e negative) r ∧ WidthCanonical r := by
  unfold InNormalizeDomain at domain
  apply normalize_observes_at_distance signedCast unsignedCast leaves e negative
  · unfold DistanceFits MaxExponent
    omega
  · unfold MaxExponent
    omega

theorem normalize_correct {C : Type} {inst : Normalization C} {magnitude : C → Nat}
    (signedCast : NormalizeSignedCast) (unsignedCast : NormalizeUnsignedCast)
    (leaves : ∀ c, NormalizationLeaves inst c (magnitude c)) :
    NormalizePremise magnitude (normalize inst) := by
  constructor
  · intro c e negative domain
    obtain ⟨r, run, obs, _⟩ := normalize_observes signedCast unsignedCast (leaves c) e negative domain
    exact ⟨r, run, obs⟩
  · intro c e negative r domain run
    obtain ⟨_, expected, _, width⟩ := normalize_observes signedCast unsignedCast (leaves c) e negative domain
    exact Result.ok_injective (expected.symm.trans run) ▸ width

#print axioms swap_backward
#print axioms normalize_observes
#print axioms normalize_correct
end Feelite.DecimalNormalization
