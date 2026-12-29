import DivisionEntry
import DivisionFactors
import DivisionLimbQuotient
import DivisionWordMultiply
import DivisionExactArithmetic
import DivisionFinish

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum feelite_decnum.fixed_division

private theorem exact_factors {d0 d1 residual twos fives : Nat}
    (h10 : d0 % 10 ≠ 0) (h2 : d1 % 2 ≠ 0)
    (eq2 : d0 = d1 * 2 ^ twos) (eq5 : d1 = residual * 5 ^ fives) :
    residual % 2 ≠ 0 ∧ (twos = 0 ∨ fives = 0) := by
  constructor
  · intro h
    have hdvd : 2 ∣ d1 := by
      rw [eq5]
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
  · by_contra! h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.2
    apply h10
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨residual * 5 ^ j * 2 ^ i, ?_⟩
    rw [eq2, eq5, pow_succ, pow_succ]
    ring

def ExactResultFor (q : ℚ) (r : RawDivisionResult) : Prop :=
  match r with
  | .Err .NonTerminating => ¬ FiniteDecimal q
  | .Ok _ => FiniteDecimal q ∧ ResultForValue q (resultView r) ∧ NormalizationTrace q r
  | _ => FiniteDecimal q ∧ ResultForValue q (resultView r)

open fixed_exact.normalized (Coefficient ExactDecimal ExactDecimalRef Width normalize)

private abbrev Coeff {W : Type} (inst : wide.DivisionCoefficient W) : Coefficient W :=
  inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst

private structure ExactOps {W : Type} (inst : wide.DivisionCoefficient W) (value : W → Nat) where
  width : Nat
  bits : ∃ b, inst.BITS = .ok b ∧ b.val = width
  range : ∀ n, value n < 2 ^ width
  padding : ScalarPaddingPremise value (Coeff inst).strip_padding
  valuation : ∀ n factor, value n ≠ 0 → ∃ reduced count,
    inst.valuation n factor = .ok (reduced, count) ∧ count.val ≤ 255 ∧ value reduced ≠ 0 ∧
      value n = value reduced * factorValue factor ^ count.val ∧ value reduced % factorValue factor ≠ 0
  divide : ∀ n d, 0 < value d → ∃ q r, inst.div_rem n d = .ok (.Ok (q, r)) ∧
    value r < value d ∧ value n = value q * value d + value r
  isZero : ∀ n, (Coeff inst).NormalizationInst.is_zero n = .ok (decide (value n = 0))
  remove : ∀ n factor limit, value n ≠ 0 → ∃ q count,
    inst.remove_factor n factor limit = .ok (q, count) ∧
      count.val ≤ limit.val ∧ value q ≠ 0 ∧ value n = value q * factorValue factor ^ count.val ∧
      (count.val < limit.val → value q % factorValue factor ≠ 0)
  bitLen : ∀ n, ∃ bits, (Coeff inst).bit_len n = .ok bits ∧
    bits.val ≤ width ∧ (bits.val = 0 ↔ value n = 0) ∧
    (0 < bits.val → 2 ^ (bits.val - 1) ≤ value n ∧ value n < 2 ^ bits.val)
  lowWord : ∀ n, value n < 2 ^ 64 → ∃ low, (Coeff inst).low_word n = .ok low ∧ low.val = value n
  lowDouble : ∀ n, value n < 2 ^ 128 → ∃ low,
    (Coeff inst).low_double_word n = .ok low ∧ low.val = value n
  widen : ∀ n, ∃ out, (Coeff inst).into_wide n = .ok out ∧ coefficientValue out = value n
  direct : ∀ n e neg, value n ≠ 0 → ¬ 10 ∣ value n → ∃ d,
    (Coeff inst).into_decimal n e neg = .ok d ∧
      exactValue (toFixed d) = decimalValue (signedCoefficient (value n) neg) e.val ∧
      Canonical (toFixed d) ∧ WidthCanonical (.Ok d)
  normalized : NormalizePremise value (normalize (Coeff inst).NormalizationInst)
  multiply : ∀ n factor count, value n ≠ 0 →
    (width = 256 ∨ value n * factorValue factor ^ count.val < 2 ^ width) →
    ∃ out, inst.multiply n factor count = .ok out ∧
      match out with
      | some q => value q = value n * factorValue factor ^ count.val
      | none => capacity ≤ value n * factorValue factor ^ count.val

private noncomputable abbrev wordDiv := U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
private noncomputable abbrev doubleDiv := U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
private noncomputable abbrev wideDiv := Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient

private noncomputable def wordOps (c : Contracts) : ExactOps wordDiv UScalar.val where
  width := 64
  bits := ⟨_, rfl, by unfold U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.BITS; rfl⟩
  range := U64.lt_succ_max
  padding := c.2.padding64
  valuation := valuation_word c
  divide := scalar_div_rem_value
  isZero := by
    intro n
    change ok (decide (n = 0#u64)) = _
    simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  remove := remove_factor_word c
  bitLen := by
    intro n
    simpa only [Coeff, wordDiv, U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len,
      core.num.U64.leading_zeros, UScalarTy.numBits, Std.lift, Std.bind_ok] using scalar_bit_len_value n core.num.U64.BITS rfl
  lowWord := fun n _ => ⟨n, rfl, rfl⟩
  lowDouble := fun n _ => ⟨_, rfl, U64.cast_U128_val_eq n⟩
  widen := wide_of_word_correct
  direct := direct_storage_word
  normalized := c.2.normalize64
  multiply := by
    intro n factor count h fits
    have fit : n.val * factorValue factor ^ count.val < 2 ^ 64 := fits.resolve_left (by decide)
    obtain ⟨q, run, vq⟩ := multiply_factor_word c n factor count h fit
    exact ⟨some q, run, vq⟩

private noncomputable def doubleOps (c : Contracts) : ExactOps doubleDiv UScalar.val where
  width := 128
  bits := ⟨_, rfl, by unfold U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.BITS; rfl⟩
  range := U128.lt_succ_max
  padding := c.2.padding128
  valuation := valuation_double c
  divide := scalar_div_rem_value
  isZero := by
    intro n
    change ok (decide (n = 0#u128)) = _
    simp only [UScalar.eq_equiv, show (0#u128).val = 0 from rfl]
  remove := remove_factor_double c
  bitLen := by
    intro n
    simpa only [Coeff, doubleDiv, U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len,
      core.num.U128.leading_zeros, UScalarTy.numBits, Std.lift, Std.bind_ok] using scalar_bit_len_value n core.num.U128.BITS rfl
  lowWord := fun n h => ⟨_, rfl, UScalar.cast_val_mod_pow_of_inBounds_eq .U64 _ h⟩
  lowDouble := fun n _ => ⟨n, rfl, rfl⟩
  widen := wide_of_double_correct
  direct := direct_storage_double
  normalized := c.2.normalize128
  multiply := by
    intro n factor count h fits
    have fit : n.val * factorValue factor ^ count.val < 2 ^ 128 := fits.resolve_left (by decide)
    obtain ⟨q, run, vq⟩ := multiply_factor_double c n factor count h fit
    exact ⟨some q, run, vq⟩

private noncomputable def wideOps (c : Contracts) : ExactOps wideDiv coefficientValue where
  width := 256
  bits := ⟨_, rfl, by unfold Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.BITS; rfl⟩
  range := coefficientValue_lt
  padding := c.2.padding
  valuation := valuation_wide c
  divide := by
    intro n d positive
    obtain ⟨q, r, run, bound, value⟩ := fixed_scaled_div_rem_correct c n d positive
    refine ⟨q, r, ?_, bound, value⟩
    have nz : coefficientValue d ≠ 0 := Nat.ne_of_gt positive
    change Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.div_rem n d = _
    simp only [Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.div_rem,
      wide.checked_divisor, NonzeroDivisor.new, is_zero_correct, nz, decide_false,
      Bool.false_eq_true, ite_false, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run]
  isZero := is_zero_correct
  remove := remove_factor_wide c
  bitLen := wide_bit_len_correct c
  lowWord := wide_low_word_correct
  lowDouble := wide_low_double_correct
  widen := fun n => ⟨n, rfl, rfl⟩
  direct := direct_storage_wide
  normalized := c.2.normalize
  multiply := by
    intro n factor count _ _
    obtain ⟨out, run, post⟩ := multiply_factor_wide c n factor count
    exact ⟨out, run, by cases out <;> exact post⟩

private theorem bit_interval {W : Type} {inst : wide.DivisionCoefficient W} {value : W → Nat}
    (ops : ExactOps inst value) (n : W) (nonzero : value n ≠ 0) :
    ∃ bits, (Coeff inst).bit_len n = .ok bits ∧ 0 < bits.val ∧ bits.val ≤ ops.width ∧
      2 ^ (bits.val - 1) ≤ value n ∧ value n < 2 ^ bits.val := by
  obtain ⟨bits, run, bound, zero, interval⟩ := ops.bitLen n
  have pos := Nat.pos_of_ne_zero (mt zero.mp nonzero)
  exact ⟨bits, run, pos, bound, interval pos⟩

private theorem padding_for_exact {W : Type} {inst : wide.DivisionCoefficient W} {value : W → Nat}
    (ops : ExactOps inst value) (a : W) (ha : value a ≠ 0) :
    ∃ reduced count, (Coeff inst).strip_padding a core.num.U64.MAX = .ok (reduced, count) ∧
      count.val ≤ 255 ∧ value reduced ≠ 0 ∧ value a = value reduced * 10 ^ count.val ∧
      value reduced % 10 ≠ 0 := by
  obtain ⟨reduced, count, run, _, small, valueEq, _, ends⟩ := ops.padding a core.num.U64.MAX
  refine ⟨reduced, count, run, by omega, ?_, valueEq, ends ha ?_⟩
  · intro zero
    exact ha (by simp [valueEq, zero])
  · change count.val < 18446744073709551615
    omega

private def StoredExact (q : ℚ) (r : RawDivisionResult) : Prop :=
  RoundedResultFor q r ∧ (∀ d, r = .Ok d → WidthCanonical (.Ok d))

private theorem reduced_exact {W : Type} {inst : wide.DivisionCoefficient W} {value : W → Nat}
    (c : Contracts) (ops : ExactOps inst value) (n : W) (e : I128) (negative : Bool)
    (domain : ExponentInNormalizeDomain e.val) (nonzero : value n ≠ 0) (reduced : ¬ 10 ∣ value n) :
    ∃ r, wide.reduced_quotient_result inst n e negative = .ok r ∧
      StoredExact (decimalValue (signedCoefficient (value n) negative) e.val) r := by
  let q := decimalValue (signedCoefficient (value n) negative) e.val
  have signedReduced : ¬ (10 : Int) ∣ signedCoefficient (value n) negative := by
    have nat : ¬ (10 : Int) ∣ (value n : Int) := by exact_mod_cast reduced
    cases negative <;> simpa [signedCoefficient] using nat
  by_cases below : e.val < -(2 ^ 63 : Int)
  · refine ⟨.Err .Unrepresentable, reduced_quotient_below_min inst n e negative below,
      roundedResultError q (too_small_without_trailing_zero below signedReduced), ?_⟩
    intro _ h
    cases h
  obtain ⟨n', _, v⟩ := ops.widen n
  have qwide : normalizationValue n' e negative = q := by simp only [normalizationValue, v, q]
  by_cases above : (2 ^ 63 - 1 : Int) < e.val
  · obtain ⟨r, run, obs⟩ := ops.normalized.valueOrUnrepresentable n e negative domain
    have wr := ops.normalized.widthCanonical n e negative r domain run
    have hhigh : e > 9223372036854775807#i128 := above
    have route : wide.reduced_quotient_result inst n e negative = wide.result inst n e negative := by
      obtain ⟨_, refusal⟩ := (exponentCastHolds e).2 (fun fits => by have := fits.2; omega)
      have high : e > core.convert.num.FromI128I64.from core.num.I64.MAX := hhigh
      simp only [wide.reduced_quotient_result, refusal, Std.lift, Std.bind_ok, high, ite_true]
    rw [route]
    unfold wide.result
    change ∃ out, Std.bind (normalize (Coeff inst).NormalizationInst n e negative) _ = _ ∧ _
    rw [run, Std.bind_ok]
    cases r with
    | Ok d =>
      have actual : exactValue (toFixed d) = q := obs.1
      obtain ⟨wideResult, wideRun, _⟩ := c.2.normalize.valueOrUnrepresentable n' e negative domain
      have same : (.Ok d : NormalizeResult) = wideResult :=
        ops.normalized.result_eq_across c.2.normalize domain domain
          (by change q = normalizationValue n' e negative; exact qwide.symm) run wideRun
      have h : wide.result wideDiv n' e negative = .ok (.Ok d) := by
        have nw : normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n' e negative =
            .ok (.Ok d) := same ▸ wideRun
        unfold wide.result
        rw [nw, Std.bind_ok]
        rfl
      refine ⟨.Ok d, rfl, ⟨actual, ?_⟩, ?_⟩
      · intro _ _
        exact ⟨n', e, negative, domain, qwide, h⟩
      · intro _ h
        cases h
        exact wr
    | Err err =>
      cases err
      refine ⟨.Err .Unrepresentable, ?_, roundedResultError q
        (fun fit => obs ((stored_iff_fits q).2 fit)), ?_⟩
      · simp only [core.result.Result.map_err,
          wide.result.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorCompactDivisionError.call_once,
          Std.bind_tc_ok]
      · intro _ h
        cases h
  · obtain ⟨cast, castRun, cv⟩ := (exponentCastHolds e).1 ⟨by omega, by omega⟩
    obtain ⟨d, run, obs, canonical, width⟩ := ops.direct n cast negative nonzero reduced
    rw [cv] at obs
    have h := direct_matches_normalization c n' e negative domain d (obs.trans qwide.symm) canonical width
    refine ⟨.Ok d, ?_, ⟨obs, ?_⟩, ?_⟩
    · simp only [wide.reduced_quotient_result, castRun, Std.bind_ok]
      change Std.bind ((Coeff inst).into_decimal n cast negative) _ = _
      rw [run, Std.bind_ok]
    · intro _ _
      exact ⟨n', e, negative, domain, qwide, h⟩
    · intro _ h
      cases h
      exact width

private theorem finish_exact_value {W : Type} {inst : wide.DivisionCoefficient W} {value : W → Nat}
    (c : Contracts) (ops : ExactOps inst value) (n : W) (e : I128) (negative : Bool)
    (factor : decimal_factors.DecimalFactor) (count : U32)
    (domain : ExponentInNormalizeDomain e.val) (nonzero : value n ≠ 0)
    (fits : ops.width = 256 ∨ value n * factorValue factor ^ count.val < 2 ^ ops.width)
    (reduced : ¬ 10 ∣ value n * factorValue factor ^ count.val) :
    ∃ r, wide.finish_exact inst n factor count e negative = .ok r ∧
      StoredExact (decimalValue (signedCoefficient (value n * factorValue factor ^ count.val) negative) e.val) r := by
  obtain ⟨out, run, observation⟩ := ops.multiply n factor count nonzero fits
  unfold wide.finish_exact
  rw [run, Std.bind_ok]
  cases out with
  | none =>
    have large : capacity ≤ value n * factorValue factor ^ count.val := observation
    refine ⟨.Err .Unrepresentable, ?_, roundedResultError _ ?_, ?_⟩
    · simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · apply too_wide_without_trailing_zero (by simpa only [signedCoefficient_natAbs] using large)
      intro dvd
      obtain ⟨z, hz⟩ := dvd
      exact reduced ⟨z.natAbs, by simpa [Int.natAbs_mul, signedCoefficient_natAbs] using congrArg Int.natAbs hz⟩
    · intro _ h
      cases h
  | some q =>
    have hv : value q = value n * factorValue factor ^ count.val := observation
    have hq : value q ≠ 0 := by
      rw [hv]
      exact Nat.mul_ne_zero nonzero (pow_ne_zero _ (by have := factorValue_ge factor; omega))
    have post := reduced_exact c ops q e negative domain hq (by rwa [hv])
    rw [hv] at post
    simpa only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      Std.bind_ok] using post

private theorem finish_at_width {W : Type} {inst : wide.DivisionCoefficient W} {value : W → Nat}
    (c : Contracts) (ops : ExactOps inst value) (n : W) (e : I128) (negative : Bool)
    (factor : decimal_factors.DecimalFactor) (count growth : U32)
    (domain : ExponentInNormalizeDomain e.val) (nonzero : value n ≠ 0)
    (gBound : growth.val ≤ 600) (wBound : ops.width ≤ 256)
    (covers : factorValue factor ^ count.val ≤ 2 ^ growth.val)
    (reduced : ¬ 10 ∣ value n * factorValue factor ^ count.val) :
    ∃ r, (do
      let bits ← (Coeff inst).bit_len n
      let total ← bits + growth
      let w ← Width.for_bits total
      match w with
      | .Word =>
        let low ← (Coeff inst).low_word n
        wide.finish_exact wordDiv low factor count e negative
      | .DoubleWord =>
        let low ← (Coeff inst).low_double_word n
        wide.finish_exact doubleDiv low factor count e negative
      | .EightWords =>
        let wideN ← (Coeff inst).into_wide n
        wide.finish_exact wideDiv wideN factor count e negative) = .ok r ∧
      StoredExact (decimalValue (signedCoefficient (value n * factorValue factor ^ count.val) negative) e.val) r := by
  obtain ⟨bits, bitsRun, _, bitsBound, _, upper⟩ := bit_interval ops n nonzero
  obtain ⟨total, totalRun, totalValue⟩ := checked
    (U32.add_spec (x := bits) (y := growth) (by scalar_tac))
  have productBound : value n * factorValue factor ^ count.val < 2 ^ total.val := by
    rw [totalValue, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le upper covers (Nat.pow_pos (by decide))
  have below (k : Nat) (h : total.val ≤ k) : value n * factorValue factor ^ count.val < 2 ^ k :=
    productBound.trans_le (Nat.pow_le_pow_right (by decide) h)
  have nBelow (k : Nat) (h : total.val ≤ k) : value n < 2 ^ k :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have := factorValue_ge factor; omega))).trans_lt (below k h)
  simp only [Std.bind_tc_eq, bitsRun, totalRun, Std.bind_ok, width_for_bits_correct]
  by_cases word : total.val ≤ 64
  · obtain ⟨low, run, v⟩ := ops.lowWord n (nBelow _ word)
    simp only [ite_eq_left word, run, Std.bind_ok]
    have h := finish_exact_value c (wordOps c) low e negative factor count domain
      (by rwa [v]) (Or.inr (by rw [v]; exact below _ word)) (by rwa [v])
    rwa [v] at h
  · by_cases double : total.val ≤ 128
    · obtain ⟨low, run, v⟩ := ops.lowDouble n (nBelow _ double)
      simp only [ite_eq_right word, ite_eq_left double, run, Std.bind_ok]
      have h := finish_exact_value c (doubleOps c) low e negative factor count domain
        (by rwa [v]) (Or.inr (by rw [v]; exact below _ double)) (by rwa [v])
      rwa [v] at h
    · obtain ⟨wideN, run, v⟩ := ops.widen n
      simp only [ite_eq_right word, ite_eq_right double, run, Std.bind_ok]
      have h := finish_exact_value c (wideOps c) wideN e negative factor count domain
        (by rwa [v]) (Or.inl rfl) (by rwa [v])
      rwa [v] at h

private theorem choose_factor (t f : U32) (ht : t.val ≤ 255) (hf : f.val ≤ 255) :
    ∃ factor count growth, (if t > f then do
      let count ← t - f
      let scaled ← count * 137#u32
      let divided ← scaled / 59#u32
      let growth ← 1#u32 + divided
      ok (decimal_factors.DecimalFactor.Five, count, growth)
      else do
        let count ← f - t
        ok (decimal_factors.DecimalFactor.Two, count, count)) = .ok (factor, count, growth) ∧
      growth.val ≤ 600 ∧
      factorValue factor ^ count.val ≤ 2 ^ growth.val ∧
      factorValue factor ^ count.val = 2 ^ (max t.val f.val - t.val) * 5 ^ (max t.val f.val - f.val) := by
  by_cases side : f.val < t.val
  · obtain ⟨count, rc, vc, _⟩ := checked (U32.sub_spec (x := t) (y := f) (by omega))
    obtain ⟨scaled, rs, vs⟩ := checked (U32.mul_spec (x := count) (y := 137#u32) (by scalar_tac))
    obtain ⟨divided, rd, vd⟩ := UScalar.div_spec scaled (by decide : (59#u32).val ≠ 0)
    obtain ⟨growth, rg, vg⟩ := checked (U32.add_spec (x := 1#u32) (y := divided) (by scalar_tac))
    have gv : growth.val = 1 + count.val * 137 / 59 := by rw [vg, vd, vs]; rfl
    refine ⟨.Five, count, growth, ?_, by omega, ?_, ?_⟩
    · simp only [ite_eq_left (show t > f from side), rc, rs, rd, rg, Std.bind_tc_eq, Std.bind_ok]
    · rw [gv]
      exact (five_power_growth_bound count.val).le
    · rw [max_eq_left side.le, Nat.sub_self, pow_zero, one_mul, vc]
      rfl
  · obtain ⟨count, rc, vc, _⟩ := checked (U32.sub_spec (x := f) (y := t) (by omega))
    refine ⟨.Two, count, count, ?_, by omega, le_rfl, ?_⟩
    · simp only [ite_eq_right (show ¬t > f from side), rc, Std.bind_ok]
    · rw [max_eq_right (by omega : t.val ≤ f.val), Nat.sub_self, pow_zero, mul_one, vc]
      rfl

private theorem reduce_exact {W : Type} {inst : wide.DivisionCoefficient W} {value : W → Nat}
    (c : Contracts) (ops : ExactOps inst value) (n residual : W) (twos fives : U32)
    (exponent : I128) (negative : Bool)
    (hn : value n ≠ 0) (h10 : value n % 10 ≠ 0) (hr : value residual ≠ 0)
    (hr2 : value residual % 2 ≠ 0) (hr5 : value residual % 5 ≠ 0)
    (oneSide : twos.val = 0 ∨ fives.val = 0) (ht : twos.val ≤ 255) (hf : fives.val ≤ 255)
    (el : -(2 ^ 64 + 254 : Int) ≤ exponent.val) (eh : exponent.val ≤ 2 ^ 64 + 254)
    (widthBound : ops.width ≤ 256) :
    ∃ r, wide.reduce_and_complete inst n residual twos fives exponent negative = .ok r ∧
      ExactResultFor (scaledRatio (value n) (value residual * 2 ^ twos.val * 5 ^ fives.val)
        exponent.val negative) r ∧
      (∀ d, r = .Ok d → WidthCanonical (.Ok d)) := by
  let denominator := value residual * 2 ^ twos.val * 5 ^ fives.val
  let q := scaledRatio (value n) denominator exponent.val negative
  obtain ⟨n1, rem, divRun, remBound, division⟩ := ops.divide n residual (Nat.pos_of_ne_zero hr)
  unfold wide.reduce_and_complete
  simp only [divRun, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  change ∃ r, Std.bind ((Coeff inst).NormalizationInst.is_zero rem) _ = .ok r ∧ _
  rw [ops.isZero, Std.bind_ok]
  by_cases zero : value rem = 0
  · simp only [zero, decide_true, ite_true]
    have n1eq : value n = value n1 * value residual := by simpa [zero] using division
    have hn1 : value n1 ≠ 0 := by intro hz; exact hn (by simp [n1eq, hz])
    obtain ⟨n2, ct, rt, hct, hn2, n2eq, hctmax⟩ := ops.remove n1 .Two twos hn1
    obtain ⟨n3, cf, rf, hcf, hn3, n3eq, hcfmax⟩ := ops.remove n2 .Five fives hn2
    change value n1 = value n2 * 2 ^ ct.val at n2eq
    change value n2 = value n3 * 5 ^ cf.val at n3eq
    obtain ⟨t, runT, tv, _⟩ := checked (U32.sub_spec (x := twos) (y := ct) hct)
    obtain ⟨f, runF, fv, _⟩ := checked (U32.sub_spec (x := fives) (y := cf) hcf)
    let places := core.cmp.impls.OrdU32.max t f
    have hp : places.val = max t.val f.val := core.cmp.impls.OrdU32.max_val _ _
    have hplaces : places.val ≤ 255 := by rw [hp]; exact max_le (by omega) (by omega)
    obtain ⟨p, rp, pv⟩ := c.1.fromU32 places
    change feelite_decnum.I128.Insts.CoreConvertFromU32.from places = .ok p at rp
    have bounds : I128.min ≤ exponent.val - p.val ∧ exponent.val - p.val ≤ I128.max := by
      rw [I128.min_eq, I128.max_eq]
      omega
    obtain ⟨e, re, ev⟩ := checked (I128.sub_spec (x := exponent) (y := p) bounds.1 bounds.2)
    have domain : ExponentInNormalizeDomain e.val := by
      unfold ExponentInNormalizeDomain
      omega
    have noTen : value n3 % 10 ≠ 0 := by
      intro hz
      apply h10
      rw [n1eq, n2eq, n3eq]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hz) _) _) _)
    have mod2 : 0 < t.val → value n3 % 2 ≠ 0 := by
      intro ht' h
      apply hctmax (by omega)
      rw [n3eq]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
    have mod5 : 0 < f.val → value n3 % 5 ≠ 0 := fun hf' => hcfmax (by omega)
    have side : t.val = 0 ∨ f.val = 0 := by rcases oneSide with h | h <;> omega
    let k := 2 ^ (places.val - t.val) * 5 ^ (places.val - f.val)
    have reduced : ¬ 10 ∣ value n3 * k := by
      rw [show value n3 * k = value n3 * 2 ^ (places.val - t.val) * 5 ^ (places.val - f.val) by
        unfold k; rw [mul_assoc]]
      rw [hp]
      exact exact_product_no_tens noTen side mod2 mod5
    have math : q = decimalValue (signedCoefficient (value n3 * k) negative) e.val := by
      have nc : value n = value residual * (value n3 * (2 ^ ct.val * 5 ^ cf.val)) := by
        rw [n1eq, n2eq, n3eq]
        ring
      dsimp only [q, denominator, k]
      rw [ev, pv, hp, tv, fv]
      simpa only [mul_assoc] using exact_value_of_product hr hct hcf nc exponent.val negative
    have finite : FiniteDecimal q := (finite_iff_decimal _).2 ⟨_, _, math.symm⟩
    have exactPost {r : RawDivisionResult} (h : StoredExact q r) :
        ExactResultFor q r ∧ (∀ d, r = .Ok d → WidthCanonical (.Ok d)) := by
      refine ⟨?_, h.2⟩
      cases r with
      | Ok d => exact ⟨finite, h.1.1, h.1.2 d rfl⟩
      | Err err =>
        cases err with
        | Unrepresentable => exact ⟨finite, h.1.1⟩
        | ZeroDivisor => exact False.elim h.1.1
        | NonTerminating => exact False.elim h.1.1
    change ∃ r, Std.bind (inst.remove_factor n1 .Two twos) _ = .ok r ∧ _
    simp only [rt, rf, Std.bind_ok, Std.uncurry_apply_pair, runT, runF, Std.lift]
    change ∃ r, Std.bind (feelite_decnum.I128.Insts.CoreConvertFromU32.from places) _ = ok r ∧ _
    rw [rp, Std.bind_ok, re, Std.bind_ok]
    change ∃ r, (if places = 0#u32 then _ else _ : Result RawDivisionResult) = ok r ∧ _
    by_cases hzero : places = 0#u32
    · rw [ite_eq_left hzero]
      have kv : k = 1 := by unfold k; rw [hzero]; simp [show (0#u32).val = 0 from rfl]
      rw [kv, mul_one] at reduced math
      obtain ⟨r, run, post⟩ := reduced_exact c ops n3 e negative domain hn3 reduced
      exact ⟨r, run, exactPost (math.symm ▸ post)⟩
    · rw [ite_eq_right hzero]
      obtain ⟨factor, count, growth, chosen, gBound, covers, product⟩ :=
        choose_factor t f (by omega) (by omega)
      change ∃ r, Std.bind (if t > f then _ else _) _ = .ok r ∧ _
      simp only [Std.bind_tc_eq] at chosen
      rw [chosen, Std.bind_ok]
      have prod : factorValue factor ^ count.val = k := by rw [product]; unfold k; rw [hp]
      obtain ⟨r, run, post⟩ := finish_at_width c ops n3 e negative factor count growth
        domain hn3 gBound widthBound covers (by rwa [prod])
      rw [prod, ← math] at post
      exact ⟨r, run, exactPost post⟩
  · simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨.Err .NonTerminating, rfl, ?_, by intro _ h; cases h⟩
    intro finite
    have hden : denominator ≠ 0 := by
      unfold denominator
      exact Nat.mul_ne_zero (Nat.mul_ne_zero hr (by positivity)) (by positivity)
    have divisor : value residual ∣ denominator := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have divides := exact_residual_dvd hden divisor hr2 hr5 finite
    have hmod : value n % value residual = value rem := by
      rw [division, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt remBound]
    exact zero (hmod ▸ Nat.mod_eq_zero_of_dvd divides)

private theorem quotient_exact {W : Type} {inst : wide.DivisionCoefficient W} {value : W → Nat}
    (c : Contracts) (ops : ExactOps inst value) (n d : W) (delta : I128) (negative : Bool)
    (hn : value n ≠ 0) (hd : value d ≠ 0) (dl : -(2 ^ 64 - 1 : Int) ≤ delta.val)
    (dh : delta.val ≤ 2 ^ 64 - 1) :
    ∃ r, wide.exact_quotient inst n d delta negative = .ok r ∧
      ExactResultFor (scaledRatio (value n) (value d) delta.val negative) r ∧
      (∀ out, r = .Ok out → WidthCanonical (.Ok out)) := by
  obtain ⟨n0, nt, rn, hnt, hn0, nv, n10⟩ := padding_for_exact ops n hn
  obtain ⟨d0, dt, rd, hdt, hd0, dv, d10⟩ := padding_for_exact ops d hd
  obtain ⟨d1, t, rt, ht, hd1, d2, d1two⟩ := ops.valuation d0 .Two hd0
  obtain ⟨res, f, rf, hf, hres, d5, res5⟩ := ops.valuation d1 .Five hd1
  obtain ⟨res2, oneSide⟩ := exact_factors d10 d1two d2 d5
  have reducedD : value d0 = value res * 2 ^ t.val * 5 ^ f.val := by
    change value d0 = value d1 * 2 ^ t.val at d2
    change value d1 = value res * 5 ^ f.val at d5
    rw [d2, d5]
    ac_rfl
  obtain ⟨nt128, ntRun, ntVal⟩ := c.1.fromU32 nt
  obtain ⟨dt128, dtRun, dtVal⟩ := c.1.fromU32 dt
  change feelite_decnum.I128.Insts.CoreConvertFromU32.from nt = .ok nt128 at ntRun
  change feelite_decnum.I128.Insts.CoreConvertFromU32.from dt = .ok dt128 at dtRun
  obtain ⟨advanced, advanceRun, advVal⟩ := checked
    (I128.add_spec (x := delta) (y := nt128) (by scalar_tac) (by scalar_tac))
  obtain ⟨e, eRun, ev⟩ := checked
    (I128.sub_spec (x := advanced) (y := dt128) (by scalar_tac) (by scalar_tac))
  have eq : e.val = delta.val + nt.val - dt.val := by omega
  have el : -(2 ^ 64 + 254 : Int) ≤ e.val := by omega
  have eh : e.val ≤ 2 ^ 64 + 254 := by omega
  have qeq : scaledRatio (value n) (value d) delta.val negative =
      scaledRatio (value n0) (value res * 2 ^ t.val * 5 ^ f.val) e.val negative := by
    rw [nv, dv, scaledRatio_remove_tens, reducedD, eq]
  unfold wide.exact_quotient
  rw [qeq]
  simp only [rn, rd, rt, rf, ntRun, dtRun, advanceRun, eRun,
    Std.bind_ok, Std.uncurry_apply_pair]
  obtain ⟨bits, bitsRun, bv⟩ := ops.bits
  rw [bitsRun, Std.bind_ok]
  have wordPath (nf : value n0 < 2 ^ 64) (df : value res < 2 ^ 64) :
      ∃ r, (do
        let a ← (Coeff inst).low_word n0
        let b ← (Coeff inst).low_word res
        wide.reduce_and_complete wordDiv a b t f e negative) = .ok r ∧
        ExactResultFor (scaledRatio (value n0) (value res * 2 ^ t.val * 5 ^ f.val) e.val negative) r ∧
        (∀ out, r = .Ok out → WidthCanonical (.Ok out)) := by
    obtain ⟨a, ra, va⟩ := ops.lowWord n0 nf
    obtain ⟨b, rb, vb⟩ := ops.lowWord res df
    simp only [ra, rb, Std.bind_tc_eq, Std.bind_ok]
    have post := reduce_exact c (wordOps c) a b t f e negative (by rwa [va]) (by rwa [va])
      (by rwa [vb]) (by rwa [vb]) (by rwa [vb]) oneSide ht hf el eh (by change 64 ≤ 256; decide)
    rwa [va, vb] at post
  have doublePath (nf : value n0 < 2 ^ 128) (df : value res < 2 ^ 128) :
      ∃ r, (do
        let a ← (Coeff inst).low_double_word n0
        let b ← (Coeff inst).low_double_word res
        wide.reduce_and_complete doubleDiv a b t f e negative) = .ok r ∧
        ExactResultFor (scaledRatio (value n0) (value res * 2 ^ t.val * 5 ^ f.val) e.val negative) r ∧
        (∀ out, r = .Ok out → WidthCanonical (.Ok out)) := by
    obtain ⟨a, ra, va⟩ := ops.lowDouble n0 nf
    obtain ⟨b, rb, vb⟩ := ops.lowDouble res df
    simp only [ra, rb, Std.bind_tc_eq, Std.bind_ok]
    have post := reduce_exact c (doubleOps c) a b t f e negative (by rwa [va]) (by rwa [va])
      (by rwa [vb]) (by rwa [vb]) (by rwa [vb]) oneSide ht hf el eh (by change 128 ≤ 256; decide)
    rwa [va, vb] at post
  have widePath : ∃ r, (do
      let a ← (Coeff inst).into_wide n0
      let b ← (Coeff inst).into_wide res
      wide.reduce_and_complete wideDiv a b t f e negative) = .ok r ∧
      ExactResultFor (scaledRatio (value n0) (value res * 2 ^ t.val * 5 ^ f.val) e.val negative) r ∧
      (∀ out, r = .Ok out → WidthCanonical (.Ok out)) := by
    obtain ⟨a, ra, va⟩ := ops.widen n0
    obtain ⟨b, rb, vb⟩ := ops.widen res
    simp only [ra, rb, Std.bind_tc_eq, Std.bind_ok]
    have post := reduce_exact c (wideOps c) a b t f e negative (by rwa [va]) (by rwa [va])
      (by rwa [vb]) (by rwa [vb]) (by rwa [vb]) oneSide ht hf el eh (by change 256 ≤ 256; decide)
    rwa [va, vb] at post
  by_cases word : bits = core.num.U64.BITS
  · have opWidth : ops.width = 64 := bv.symm.trans (congrArg UScalar.val word)
    simp only [ite_eq_left word, Std.bind_ok]
    exact wordPath (opWidth ▸ ops.range n0) (opWidth ▸ ops.range res)
  · simp only [ite_eq_right word]
    obtain ⟨nb, runNB, _, _, _, upperN⟩ := bit_interval ops n0 hn0
    rw [runNB, Std.bind_ok]
    by_cases narrow : nb.val ≤ 128
    · have notLarge : ¬nb > core.num.U128.BITS := by change ¬128 < nb.val; omega
      obtain ⟨db, runDB, _, _, _, upperD⟩ := bit_interval ops res hres
      let maxBits := core.cmp.impls.OrdU32.max nb db
      have maxValue : maxBits.val = max nb.val db.val := core.cmp.impls.OrdU32.max_val _ _
      simp only [ite_eq_right notLarge, runDB, Std.lift, Std.bind_ok, width_for_bits_correct]
      have bound (k : Nat) (leK : maxBits.val ≤ k) : value n0 < 2 ^ k ∧ value res < 2 ^ k := by
        rw [maxValue] at leK
        exact ⟨upperN.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
          upperD.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
      by_cases w : maxBits.val ≤ 64
      · rw [ite_eq_left (show (core.cmp.impls.OrdU32.max nb db).val ≤ 64 from w)]
        exact wordPath (bound _ w).1 (bound _ w).2
      · rw [ite_eq_right (show ¬ (core.cmp.impls.OrdU32.max nb db).val ≤ 64 from w)]
        by_cases dw : maxBits.val ≤ 128
        · rw [ite_eq_left dw]
          exact doublePath (bound _ dw).1 (bound _ dw).2
        · rw [ite_eq_right dw]
          exact widePath
    · simp only [ite_eq_left (show nb > core.num.U128.BITS from Nat.lt_of_not_ge narrow), Std.bind_ok]
      exact widePath

theorem exact_quotient_correct (c : Contracts) (n d : Uint256) (delta : I128) (negative : Bool)
    (hn : coefficientValue n ≠ 0) (hd : coefficientValue d ≠ 0)
    (dl : -(2 ^ 64 - 1 : Int) ≤ delta.val) (dh : delta.val ≤ 2 ^ 64 - 1) :
    ∃ r, wide.exact_quotient Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
        n d delta negative = .ok r ∧
      ExactResultFor (scaledRatio (coefficientValue n) (coefficientValue d) delta.val negative) r := by
  obtain ⟨r, run, correct, _⟩ := quotient_exact c (wideOps c) n d delta negative hn hd dl dh
  exact ⟨r, run, correct⟩

theorem exact_quotient_widthCanonical_in_domain (c : Contracts)
    (n d : Uint256) (delta : I128) (negative : Bool)
    (hn : coefficientValue n ≠ 0) (hd : coefficientValue d ≠ 0)
    (dl : -(2 ^ 64 - 1 : Int) ≤ delta.val) (dh : delta.val ≤ 2 ^ 64 - 1)
    {r : ExactDecimal} :
    wide.exact_quotient wideDiv n d delta negative = .ok (.Ok r) → WidthCanonical (.Ok r) := by
  intro run
  obtain ⟨out, computed, _, canonical⟩ := quotient_exact c (wideOps c) n d delta negative hn hd dl dh
  exact canonical r (Result.ok_injective (computed.symm.trans run))

private theorem trimmed_input_properties {d : FixedExactDecimal} {x : ExactDecimalRef}
    {used : Nat} (trim : Trimmed d.coefficient.val used)
    (contents : x.coefficient.val = d.coefficient.val.take used) (hn : exactValue d ≠ 0) :
    0 < x.coefficient.val.length ∧ x.coefficient.val.length ≤ 4 ∧
      wordsValue x.coefficient.val = coefficientValue d.coefficient := by
  have value : wordsValue x.coefficient.val = coefficientValue d.coefficient := by
    rw [contents, trim.value, coefficient_words]
  refine ⟨?_, ?_, value⟩
  · apply Nat.pos_of_ne_zero
    intro empty
    rw [List.length_eq_zero_iff.mp empty, words_nil] at value
    exact hn ((exactValue_zero_iff d).2 value.symm)
  · rw [contents]
    rw [List.length_take, d.coefficient.property]
    exact min_le_right ..

theorem divide_fixed_exact_nonzero (c : Contracts) (a b : FixedExactDecimal)
    (ha : exactValue a ≠ 0) (hb : exactValue b ≠ 0) :
    ∃ r, run a b .Exact = .ok r ∧ AllowedResult a b .Exact (resultView r) ∧
      (∀ stored, r = .Ok stored → NormalizationTrace (exactValue a / exactValue b) r) := by
  obtain ⟨d, hd, hv, hl, hh⟩ := delta_checked a.exponent b.exponent
  obtain ⟨x, hx, xe, xn, _, trimA, contentsA⟩ := operand_correct c a
  obtain ⟨y, hy, ye, yn, _, trimB, contentsB⟩ := operand_correct c b
  obtain ⟨xp, xb, xv⟩ := trimmed_input_properties trimA contentsA ha
  obtain ⟨yp, yb, yv⟩ := trimmed_input_properties trimB contentsB hb
  have an : coefficientValue a.coefficient ≠ 0 := (exactValue_zero_iff a).not.mp ha
  have bn : coefficientValue b.coefficient ≠ 0 := (exactValue_zero_iff b).not.mp hb
  let negative := a.negative != b.negative
  let q := scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) d.val negative
  have result : ∃ r, run a b .Exact = .ok r ∧ ExactResultFor q r := by
    simp only [run, withOperands, hx, hy, Std.bind_ok, wide.divide_fixed,
      operand_is_zero trimA contentsA, operand_is_zero trimB contentsB, ha, hb,
      decide_false, Bool.false_eq_true, ↓reduceIte,
      fixed_exact.normalized.ExactDecimalRef.parts, xe, ye, xn, yn,
      Std.uncurry_apply_pair, Std.lift, hd]
    let size := core.cmp.impls.OrdUsize.max (Slice.len x.coefficient) (Slice.len y.coefficient)
    have sizeVal : size.val = max x.coefficient.val.length y.coefficient.val.length :=
      core.cmp.impls.OrdUsize.max_val _ _
    change ∃ r, (match size.val with
      | 1 => _
      | 2 => _
      | _ => _ : Result RawDivisionResult) = ok r ∧ _
    split
    · have xlen : x.coefficient.val.length = 1 := by omega
      have ylen : y.coefficient.val.length = 1 := by omega
      obtain ⟨n, nr, nv⟩ := division_read_word_correct x.coefficient xlen
      obtain ⟨m, mr, mv⟩ := division_read_word_correct y.coefficient ylen
      rw [xv] at nv
      rw [yv] at mv
      change ∃ r, Std.bind (payload.read_u64 x.coefficient) _ = .ok r ∧ _
      rw [nr, Std.bind_ok]
      change ∃ r, Std.bind (payload.read_u64 y.coefficient) _ = .ok r ∧ _
      rw [mr, Std.bind_ok]
      obtain ⟨r, run, correct, _⟩ := quotient_exact c (wordOps c) n m d negative
        (by rwa [nv]) (by rwa [mv]) hl hh
      exact ⟨r, run, by rwa [nv, mv] at correct⟩
    · obtain ⟨n, nr, nv⟩ :=
        division_read_double_correct x.coefficient xp (by omega)
      obtain ⟨m, mr, mv⟩ :=
        division_read_double_correct y.coefficient yp (by omega)
      rw [xv] at nv
      rw [yv] at mv
      change ∃ r, Std.bind (payload.read_u128 x.coefficient) _ = .ok r ∧ _
      rw [nr, Std.bind_ok]
      change ∃ r, Std.bind (payload.read_u128 y.coefficient) _ = .ok r ∧ _
      rw [mr, Std.bind_ok]
      obtain ⟨r, run, correct, _⟩ := quotient_exact c (doubleOps c) n m d negative
        (by rwa [nv]) (by rwa [mv]) hl hh
      exact ⟨r, run, by rwa [nv, mv] at correct⟩
    · obtain ⟨n, nr, nv⟩ := division_read_wide_correct x.coefficient xb
      obtain ⟨m, mr, mv⟩ := division_read_wide_correct y.coefficient yb
      rw [← coefficient_words, xv] at nv
      rw [← coefficient_words, yv] at mv
      change ∃ r, Std.bind (payload.read_uint256 x.coefficient) _ = .ok r ∧ _
      rw [nr, Std.bind_ok]
      change ∃ r, Std.bind (payload.read_uint256 y.coefficient) _ = .ok r ∧ _
      rw [mr, Std.bind_ok]
      obtain ⟨r, run, correct, _⟩ := quotient_exact c (wideOps c) n m d negative
        (by rwa [nv]) (by rwa [mv]) hl hh
      exact ⟨r, run, by rwa [nv, mv] at correct⟩
  obtain ⟨r, hkernel, hm⟩ := result
  unfold q negative at hm
  rw [hv, scaledRatio_eq_quotient] at hm
  refine ⟨r, hkernel, ?_, ?_⟩
  · cases r with
    | Ok stored => exact ⟨hb, hm.1, hm.2.1⟩
    | Err err =>
      cases err with
      | ZeroDivisor => exact False.elim hm.2
      | NonTerminating => exact ⟨hb, hm⟩
      | Unrepresentable => exact ⟨hb, hm⟩
  · intro stored hs
    subst r
    exact hm.2.2

theorem divide_fixed_exact_holds (c : Contracts) (a b : FixedExactDecimal) :
    ∃ r, run a b .Exact = .ok r ∧ AllowedResult a b .Exact (resultView r) := by
  by_cases hb : exactValue b = 0
  · exact ⟨_, divide_fixed_by_zero c a b .Exact hb⟩
  by_cases ha : exactValue a = 0
  · obtain ⟨stored, hr, hv⟩ := divide_fixed_zero_dividend c a b .Exact ha hb
    exact ⟨_, hr, hv⟩
  obtain ⟨r, hr, hv, _⟩ := divide_fixed_exact_nonzero c a b ha hb
  exact ⟨r, hr, hv⟩


end Feelite.DivisionProof
