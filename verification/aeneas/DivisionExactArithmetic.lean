import DivisionDecimal
import DivisionLimbQuotient
import DivisionFactors

namespace Feelite.DivisionProof

open Feelite.DivisionSpec

def scaledRatio (n d : Nat) (e : Int) (negative : Bool) : ℚ :=
  (signedCoefficient n negative : ℚ) / (d : ℚ) * (10 : ℚ) ^ e

theorem signedCoefficient_natAbs (n : Nat) (negative : Bool) :
    (signedCoefficient n negative).natAbs = n := by
  cases negative <;> simp [signedCoefficient]

theorem scaledRatio_eq_quotient (a b : FixedExactDecimal) :
    scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient)
      (a.exponent.val - b.exponent.val) (a.negative != b.negative) = exactValue a / exactValue b := by
  rw [quotient_value]
  unfold scaledRatio
  cases a.negative <;> cases b.negative <;> simp [signedCoefficient, neg_div, neg_mul]

theorem scaledRatio_remove_tens (n d nt dt : Nat) (e : Int) (negative : Bool) :
    scaledRatio (n * 10 ^ nt) (d * 10 ^ dt) e negative =
      scaledRatio n d (e + nt - dt) negative := by
  have h10 : (10 : ℚ) ≠ 0 := by decide
  have hs : (signedCoefficient (n * 10 ^ nt) negative : ℚ) =
      (signedCoefficient n negative : ℚ) * (10 : ℚ) ^ nt := by
    cases negative <;> simp [signedCoefficient, Nat.cast_mul, Nat.cast_pow]
  unfold scaledRatio
  rw [hs, Nat.cast_mul, Nat.cast_pow, mul_div_mul_comm, zpow_sub₀ h10, zpow_add₀ h10,
    zpow_natCast, zpow_natCast]
  ring

private theorem residual_coprime_ten (r : Nat) (h2 : r % 2 ≠ 0) (h5 : r % 5 ≠ 0) :
    r.Coprime 10 := by
  have a : r.Coprime 2 := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.2
    (fun h => h2 (Nat.mod_eq_zero_of_dvd h))).symm
  have b : r.Coprime 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.2
    (fun h => h5 (Nat.mod_eq_zero_of_dvd h))).symm
  exact a.mul_right b

theorem residual_dvd_of_finite {n d r : Nat} {e : Int} {negative : Bool}
    (hd : d ≠ 0) (hdiv : r ∣ d) (hc : r.Coprime 10)
    (h : FiniteDecimal (scaledRatio n d e negative)) : r ∣ n := by
  obtain ⟨c, f, he⟩ := (finite_iff_decimal _).1 h
  have h10 : (10 : ℚ) ≠ 0 := by decide
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have ratio : (signedCoefficient n negative : ℚ) / (d : ℚ) =
      (c : ℚ) * (10 : ℚ) ^ (f - e) := by
    rw [decimalValue_eq, scaledRatio] at he
    rw [zpow_sub₀ h10, ← mul_div_assoc, he, mul_div_cancel_right₀ _ (zpow_ne_zero _ h10)]
  have clear : ∃ k : Nat, ∃ m : Int,
      signedCoefficient n negative * (10 : Int) ^ k = m * (d : Int) := by
    by_cases hf : 0 ≤ f - e
    · have hp : (10 : ℚ) ^ (f - e) = (10 : ℚ) ^ (f - e).toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg hf, zpow_natCast]
      rw [hp, div_eq_iff hd'] at ratio
      refine ⟨0, c * (10 : Int) ^ (f - e).toNat, ?_⟩
      simp only [pow_zero, mul_one]
      exact_mod_cast ratio
    · let k := (e - f).toNat
      have hf' : f - e = -(k : Int) := by dsimp [k]; omega
      have hpow : (10 : ℚ) ^ k ≠ 0 := pow_ne_zero _ h10
      rw [hf', zpow_neg, zpow_natCast, ← div_eq_mul_inv] at ratio
      have canceled : (signedCoefficient n negative : ℚ) * (10 : ℚ) ^ k =
          (c : ℚ) * (d : ℚ) := by
        field_simp at ratio
        simpa only [mul_comm (d : ℚ)] using ratio
      exact ⟨k, c, by exact_mod_cast canceled⟩
  obtain ⟨k, m, hclear⟩ := clear
  have heq := congrArg Int.natAbs hclear
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    signedCoefficient_natAbs, show (10 : Int).natAbs = 10 by rfl] at heq
  have hnd : d ∣ n * 10 ^ k := ⟨m.natAbs, by rw [heq, Nat.mul_comm]⟩
  exact (hc.pow_right k).dvd_of_dvd_mul_right (hdiv.trans hnd)

theorem exact_residual_dvd {n d r : Nat} {e : Int} {negative : Bool}
    (hd : d ≠ 0) (hdiv : r ∣ d) (h2 : r % 2 ≠ 0) (h5 : r % 5 ≠ 0)
    (h : FiniteDecimal (scaledRatio n d e negative)) : r ∣ n :=
  residual_dvd_of_finite hd hdiv (residual_coprime_ten r h2 h5) h

theorem exact_product_no_tens {n t f : Nat} (hn : n % 10 ≠ 0)
    (oneSide : t = 0 ∨ f = 0) (h2 : 0 < t → n % 2 ≠ 0) (h5 : 0 < f → n % 5 ≠ 0) :
    ¬ 10 ∣ n * 2 ^ (max t f - t) * 5 ^ (max t f - f) := by
  intro h
  rcases oneSide with ht | hf
  · subst t
    by_cases hzero : f = 0
    · subst f
      exact hn (Nat.mod_eq_zero_of_dvd (by simpa using h))
    · have hdiv : 5 ∣ n * 2 ^ f := (by decide : 5 ∣ 10).trans (by simpa using h)
      have nd := (by decide : Nat.Prime 5).dvd_mul.mp hdiv
      rcases nd with hnd | hd
      · exact h5 (Nat.pos_of_ne_zero hzero) (Nat.mod_eq_zero_of_dvd hnd)
      · exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  · subst f
    by_cases hzero : t = 0
    · subst t
      exact hn (Nat.mod_eq_zero_of_dvd (by simpa using h))
    · have hdiv : 2 ∣ n * 5 ^ t := (by decide : 2 ∣ 10).trans (by simpa using h)
      have nd := (by decide : Nat.Prime 2).dvd_mul.mp hdiv
      rcases nd with hnd | hd
      · exact h2 (Nat.pos_of_ne_zero hzero) (Nat.mod_eq_zero_of_dvd hnd)
      · exact (by decide : ¬ 2 ∣ 5) ((by decide : Nat.Prime 2).dvd_of_dvd_pow hd)

theorem exact_value_of_product {n d reduced t f ct cf : Nat}
    (hd : d ≠ 0)
    (hc2 : ct ≤ t) (hc5 : cf ≤ f)
    (hcoeff : n = d * (reduced * (2 ^ ct * 5 ^ cf))) (e : Int) (neg : Bool) :
    scaledRatio n (d * 2 ^ t * 5 ^ f) e neg =
      decimalValue (signedCoefficient
        (reduced * 2 ^ (max (t - ct) (f - cf) - (t - ct)) *
          5 ^ (max (t - ct) (f - cf) - (f - cf))) neg)
        (e - (max (t - ct) (f - cf) : Nat)) := by
  have htwo : (2 : ℚ) ≠ 0 := by decide
  have hfive : (5 : ℚ) ≠ 0 := by decide
  have hten : (10 : ℚ) ≠ 0 := by decide
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  let places := max (t - ct) (f - cf)
  have ht : t + (places - (t - ct)) = places + ct := by
    have := le_max_left (t - ct) (f - cf)
    omega
  have hf : f + (places - (f - cf)) = places + cf := by
    have := le_max_right (t - ct) (f - cf)
    omega
  have hprod : (10 : ℚ) ^ places = 2 ^ places * 5 ^ places := by
    rw [← mul_pow]
    norm_num
  let coefficient := reduced * 2 ^ (places - (t - ct)) * 5 ^ (places - (f - cf))
  have hratio : (n : ℚ) / ((d : ℚ) * 2 ^ t * 5 ^ f) =
      (coefficient : ℚ) / (10 : ℚ) ^ places := by
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hd' (pow_ne_zero _ htwo))
      (pow_ne_zero _ hfive)) (pow_ne_zero _ hten)).2
    rw [hcoeff, hprod]
    push_cast [coefficient]
    calc
      _ = (d : ℚ) * (reduced : ℚ) * (2 : ℚ) ^ (places + ct) * (5 : ℚ) ^ (places + cf) := by
        rw [pow_add, pow_add]
        ring
      _ = _ := by
        rw [← ht, ← hf, pow_add, pow_add]
        ring
  change scaledRatio n (d * 2 ^ t * 5 ^ f) e neg =
    decimalValue (signedCoefficient coefficient neg) (e - (places : Int))
  cases neg <;>
    simp only [scaledRatio, signedCoefficient, Bool.false_eq_true, ite_false, ite_true,
      Int.cast_neg, Int.cast_natCast, decimalValue_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, zpow_sub₀ hten, zpow_natCast, neg_div, hratio] <;>
    ring

open Aeneas Aeneas.Std Result
open feelite_decnum feelite_decnum.fixed_division

private theorem scalar_divide_components {ty : UScalarTy} (n d : UScalar ty)
    (positive : 0 < d.val) :
    ∃ q r, (do
      let q ← n / d
      let product ← q * d
      let r ← n - product
      ok (core.result.Result.Ok (q, r))) = (ok (.Ok (q, r)) :
        Result (core.result.Result (UScalar ty × UScalar ty) CompactDivisionError)) ∧
      r.val = n.val % d.val := by
  obtain ⟨q, qRun, qValue⟩ := UScalar.div_spec n (Nat.ne_of_gt positive)
  have productBound : q.val * d.val ≤ n.val := by
    rw [qValue]
    exact Nat.div_mul_le_self _ _
  have bound : n.val ≤ UScalar.max ty := by
    rw [UScalar.max_def]
    have := n.hBounds
    omega
  obtain ⟨product, productRun, productValue⟩ := checked
    (UScalar.mul_spec (x := q) (y := d) (productBound.trans bound))
  have productLe : product.val ≤ n.val := by rw [productValue]; exact productBound
  obtain ⟨r, rRun, rValue, _⟩ := checked
    (UScalar.sub_spec (x := n) (y := product) productLe)
  have remValue : r.val = n.val % d.val := by
    have eq := Nat.mod_add_div n.val d.val
    rw [rValue, productValue, qValue, Nat.mul_comm (_ / _)]
    omega
  exact ⟨q, r, by simp only [qRun, productRun, rRun, Std.bind_ok], remValue⟩

private theorem reduce_nonterminating_of_remainder {W : Type}
    (inst : wide.DivisionCoefficient W) (n d q r : W) (twos fives : U32)
    (exponent : I128) (negative : Bool)
    (divided : inst.div_rem n d = .ok (.Ok (q, r)))
    (nonzero : inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst.is_zero
      r = .ok false) :
    wide.reduce_and_complete inst n d twos fives exponent negative = .ok (.Err .NonTerminating) := by
  unfold wide.reduce_and_complete
  simp only [divided, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind
    (inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst.is_zero r)
    _ = _
  rw [nonzero, Std.bind_ok]
  rfl

private theorem scalar_reduce_nonterminating {ty : UScalarTy}
    (inst : wide.DivisionCoefficient (UScalar ty))
    (division : ∀ n d, inst.div_rem n d = (do
      let q ← n / d
      let product ← q * d
      let r ← n - product
      ok (.Ok (q, r))))
    (zero : ∀ x, inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst.is_zero
      x = .ok (decide (x.val = 0)))
    (n residual : UScalar ty) (twos fives : U32)
    (exponent : I128) (negative : Bool) (positive : 0 < residual.val)
    (remainder : n.val % residual.val ≠ 0) :
    wide.reduce_and_complete inst n residual twos fives exponent negative = .ok (.Err .NonTerminating) := by
  obtain ⟨q, r, divided, rv⟩ := scalar_divide_components n residual positive
  apply reduce_nonterminating_of_remainder _ _ _ q r _ _ _ _
  · rw [division]
    exact divided
  · rw [zero, rv, decide_eq_false remainder]

theorem reduce_nonterminating_word (n residual : U64) (twos fives : U32)
    (exponent : I128) (negative : Bool) (positive : 0 < residual.val)
    (remainder : n.val % residual.val ≠ 0) :
    wide.reduce_and_complete U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n residual twos fives exponent negative = .ok (.Err .NonTerminating) := by
  apply scalar_reduce_nonterminating _ (fun _ _ => rfl) _ _ _ _ _ _ _ positive remainder
  intro x
  change ok (decide (x = 0#u64)) = ok (decide (x.val = 0))
  simp only [UScalar.eq_equiv, show (0#u64).val = 0 by rfl]

theorem reduce_nonterminating_double_word (n residual : U128) (twos fives : U32)
    (exponent : I128) (negative : Bool) (positive : 0 < residual.val)
    (remainder : n.val % residual.val ≠ 0) :
    wide.reduce_and_complete U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n residual twos fives exponent negative = .ok (.Err .NonTerminating) := by
  apply scalar_reduce_nonterminating _ (fun _ _ => rfl) _ _ _ _ _ _ _ positive remainder
  intro x
  change ok (decide (x = 0#u128)) = ok (decide (x.val = 0))
  simp only [UScalar.eq_equiv, show (0#u128).val = 0 by rfl]

theorem reduce_nonterminating_wide (c : Feelite.DivisionCorePremises.Contracts) (n residual : Uint256)
    (twos fives : U32) (exponent : I128) (negative : Bool)
    (positive : 0 < coefficientValue residual) (remainder : coefficientValue n % coefficientValue residual ≠ 0) :
    wide.reduce_and_complete Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n residual twos fives exponent negative = .ok (.Err .NonTerminating) := by
  obtain ⟨q, r, divided, bound, relation⟩ := fixed_scaled_div_rem_correct c n residual positive
  have rv : coefficientValue n % coefficientValue residual = coefficientValue r := by
    rw [relation, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt bound]
  apply reduce_nonterminating_of_remainder _ _ _ q r _ _ _ _
  · change Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.div_rem n residual = _
    have nonzero : coefficientValue residual ≠ 0 := Nat.ne_of_gt positive
    simp only [Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.div_rem,
      wide.checked_divisor, NonzeroDivisor.new, is_zero_correct, nonzero, decide_false,
      Bool.false_eq_true, ite_false, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, divided]
  · change Uint256.is_zero r = _
    rw [is_zero_correct, ← rv, decide_eq_false remainder]

open Feelite.DivisionCorePremises
open feelite_decnum.fixed_exact.normalized

private theorem successful_bind {α β : Type} {m : Result α} {k : α → Result β} {b : β}
    (run : Std.bind m k = .ok b) : ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using run⟩
  | vis _ _ => rw [Std.bind_vis] at run; exact False.elim (vis_not_ok run)
  | div => rw [Std.bind_div] at run; exact False.elim (div_not_ok run)

set_option linter.unusedTactic false in
private theorem from_wide_width (c out : Uint256)
    (run : StoredCoefficient.from_wide c = .ok (.Wide out)) :
    2 ^ 128 ≤ coefficientValue out := by
  obtain ⟨low, high, a, b, shape⟩ := List.length_eq_four.mp c.property
  unfold StoredCoefficient.from_wide at run
  try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.from_wide at run
  simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok] at run
  have large (h : a ≠ 0#u64 ∨ b ≠ 0#u64) : 2 ^ 128 ≤ coefficientValue c := by
    have pos (x : U64) (hx : x ≠ 0#u64) : 0 < x.val := by
      apply Nat.pos_of_ne_zero
      exact fun h => hx (UScalar.eq_of_val_eq h)
    unfold coefficientValue
    rw [shape]
    change 2 ^ 128 ≤ low.val + 2 ^ 64 * (high.val + 2 ^ 64 * (a.val + 2 ^ 64 * (b.val + 2 ^ 64 * 0)))
    rcases h with h | h
    · have := pos a h
      omega
    · have := pos b h
      omega
  split at run
  · split at run
    · obtain ⟨_, _, bad⟩ := successful_bind run
      have := Result.ok_injective bad
      contradiction
    · injection Result.ok_injective run with eq
      subst out
      exact large (Or.inr (by assumption))
  · injection Result.ok_injective run with eq
    subst out
    exact large (Or.inl (by assumption))

set_option linter.unusedTactic false in
private theorem into_decimal_width {W : Type} (inst : Coefficient W) (n : W)
    (e : I64) (negative : Bool) (d : ExactDecimal)
    (storedWidth : ∀ c, inst.stored n = .ok (.Wide c) → 2 ^ 128 ≤ coefficientValue c)
    (run : Coefficient.into_decimal.default inst n e negative = .ok d) :
    WidthCanonical (.Ok d) := by
  unfold Coefficient.into_decimal.default at run
  obtain ⟨stored, hs, hd⟩ := successful_bind run
  cases stored with
  | Narrow c =>
    unfold StoredCoefficient.decimal at hd
    try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal at hd
    dsimp only at hd
    split at hd <;> (cases Result.ok_injective hd; with_unfolding_all exact True.intro)
  | Wide c =>
    cases Result.ok_injective hd
    exact storedWidth c hs

private theorem reduced_width {W : Type} (inst : wide.DivisionCoefficient W)
    (n : W) (e : I128) (negative : Bool)
    (direct : ∀ e d,
      inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.into_decimal
        n e negative = .ok d → WidthCanonical (.Ok d))
    (normalized : ∀ d, wide.result inst n e negative = .ok (.Ok d) → WidthCanonical (.Ok d))
    {d : ExactDecimal} (run : wide.reduced_quotient_result inst n e negative = .ok (.Ok d)) :
    WidthCanonical (.Ok d) := by
  unfold wide.reduced_quotient_result at run
  obtain ⟨rounded, _, run⟩ := successful_bind run
  cases rounded with
  | Ok exponent =>
    obtain ⟨out, outRun, eq⟩ := successful_bind run
    have same := core.result.Result.Ok.inj (Result.ok_injective eq)
    simpa only [same] using direct exponent out outRun
  | Err err =>
    simp only [Std.lift, Std.bind_ok] at run
    split at run
    · exact normalized d run
    · cases Result.ok_injective run

private theorem result_width {W : Type} (inst : wide.DivisionCoefficient W)
    (normalizes : ∀ n e negative (d : ExactDecimal),
      fixed_exact.normalized.normalize
        inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst
        n e negative = .ok (.Ok d) → WidthCanonical (.Ok d))
    (n : W) (e : I128) (negative : Bool) {d : ExactDecimal}
    (run : wide.result inst n e negative = .ok (.Ok d)) : WidthCanonical (.Ok d) := by
  unfold wide.result at run
  obtain ⟨r, hr, run⟩ := successful_bind run
  cases r with
  | Ok out =>
    have same := core.result.Result.Ok.inj (Result.ok_injective run)
    simpa only [same] using normalizes n e negative out hr
  | Err err =>
    cases err
    simp only [core.result.Result.map_err,
      wide.result.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorCompactDivisionError.call_once,
      Std.bind_tc_ok] at run
    cases Result.ok_injective run

private abbrev WidthPreserved (m : Result RawDivisionResult) : Prop :=
  ∀ d : ExactDecimal, m = .ok (.Ok d) → WidthCanonical (.Ok d)

private theorem width_bind {α : Type} (m : Result α) (k : α → Result RawDivisionResult)
    (h : ∀ a, WidthPreserved (k a)) : WidthPreserved (Std.bind m k) := by
  intro d run
  obtain ⟨a, _, right⟩ := successful_bind run
  exact h a d right

private theorem width_error (e : CompactDivisionError) :
    WidthPreserved (.ok (.Err e)) := by
  intro d h
  cases Result.ok_injective h

private theorem reduced_word_width
    (h : ∀ (n : U64) (e : I128) (negative : Bool) (d : ExactDecimal),
      normalize U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative =
        .ok (.Ok d) → WidthCanonical (.Ok d))
    (n : U64) (e : I128) (negative : Bool) :
    WidthPreserved (wide.reduced_quotient_result
      U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n e negative) := by
  intro d run
  refine reduced_width _ _ _ _ ?_ (fun _ => result_width _ h n e negative) run
  intro exponent out direct
  refine into_decimal_width U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient
    n exponent negative out ?_ direct
  intro c eq
  simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
    Std.lift, Std.bind_ok] at eq
  cases Result.ok_injective eq

private theorem reduced_double_width
    (h : ∀ (n : U128) (e : I128) (negative : Bool) (d : ExactDecimal),
      normalize U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative =
        .ok (.Ok d) → WidthCanonical (.Ok d))
    (n : U128) (e : I128) (negative : Bool) :
    WidthPreserved (wide.reduced_quotient_result
      U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n e negative) := by
  intro d run
  refine reduced_width _ _ _ _ ?_ (fun _ => result_width _ h n e negative) run
  intro exponent out direct
  refine into_decimal_width U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient
    n exponent negative out ?_ direct
  intro c eq
  simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
    Std.lift, Std.bind_ok] at eq
  cases Result.ok_injective eq

private theorem reduced_wide_width
    (h : ∀ (n : Uint256) (e : I128) (negative : Bool) (d : ExactDecimal),
      normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative =
        .ok (.Ok d) → WidthCanonical (.Ok d))
    (n : Uint256) (e : I128) (negative : Bool) :
    WidthPreserved (wide.reduced_quotient_result
      Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n e negative) := by
  intro d run
  refine reduced_width _ _ _ _ ?_ (fun _ => result_width _ h n e negative) run
  intro exponent out direct
  refine into_decimal_width Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient
    n exponent negative out ?_ direct
  intro c eq
  exact from_wide_width n c eq

private theorem finish_width {W : Type} (inst : wide.DivisionCoefficient W)
    (n : W) (factor : decimal_factors.DecimalFactor) (count : U32) (e : I128) (negative : Bool)
    (reduced : ∀ x, WidthPreserved (wide.reduced_quotient_result inst x e negative)) :
    WidthPreserved (wide.finish_exact inst n factor count e negative) := by
  unfold wide.finish_exact
  apply width_bind
  intro out
  cases out with
  | none =>
    simpa only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.bind_ok, Std.bind_tc_ok]
      using width_error (core.convert.FromSame.from CompactDivisionError.Unrepresentable)
  | some x =>
    simpa only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      using reduced x

private theorem reduce_width {W : Type} (inst : wide.DivisionCoefficient W)
    (n residual : W) (twos fives : U32) (e : I128) (negative : Bool)
    (reduced : ∀ x exponent, WidthPreserved (wide.reduced_quotient_result inst x exponent negative))
    (word : ∀ x exponent, WidthPreserved
      (wide.reduced_quotient_result U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient x exponent negative))
    (double : ∀ x exponent, WidthPreserved
      (wide.reduced_quotient_result U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient x exponent negative))
    (large : ∀ x exponent, WidthPreserved
      (wide.reduced_quotient_result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient x exponent negative)) :
    WidthPreserved (wide.reduce_and_complete inst n residual twos fives e negative) := by
  unfold wide.reduce_and_complete
  apply width_bind
  intro qr
  cases qr with
  | Err error =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.bind_ok, Std.bind_tc_ok]
      using width_error (core.convert.FromSame.from error)
  | Ok qr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    rcases qr with ⟨q, r⟩
    apply width_bind
    intro zero
    split
    · apply width_bind
      rintro ⟨reducedTwos, cancelledTwos⟩
      apply width_bind
      rintro ⟨reducedFives, cancelledFives⟩
      apply width_bind
      intro leftTwos
      apply width_bind
      intro leftFives
      simp only [Std.lift, Std.bind_ok]
      apply width_bind
      intro places
      apply width_bind
      intro exponent
      split
      · exact reduced reducedFives exponent
      · apply width_bind
        rintro ⟨factor, count, growth⟩
        apply width_bind
        intro bits
        apply width_bind
        intro bound
        apply width_bind
        intro width
        cases width
        · exact width_bind _ _ (fun x => finish_width _ x factor count exponent negative
            (fun y => word y exponent))
        · exact width_bind _ _ (fun x => finish_width _ x factor count exponent negative
            (fun y => double y exponent))
        · exact width_bind _ _ (fun x => finish_width _ x factor count exponent negative
            (fun y => large y exponent))
    · exact width_error _

theorem exact_quotient_widthCanonical {W : Type} (inst : wide.DivisionCoefficient W)
    (n d : W) (delta : I128) (negative : Bool)
    (h64 : ∀ (n : U64) (e : I128) (negative : Bool) (d : ExactDecimal),
      normalize U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative =
        .ok (.Ok d) → WidthCanonical (.Ok d))
    (h128 : ∀ (n : U128) (e : I128) (negative : Bool) (d : ExactDecimal),
      normalize U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative =
        .ok (.Ok d) → WidthCanonical (.Ok d))
    (h256 : ∀ (n : Uint256) (e : I128) (negative : Bool) (d : ExactDecimal),
      normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative =
        .ok (.Ok d) → WidthCanonical (.Ok d))
    {r : ExactDecimal} :
    wide.exact_quotient inst n d delta negative = .ok (.Ok r) → WidthCanonical (.Ok r) := by
  have word (x : U64) (e : I128) := reduced_word_width h64 x e negative
  have double (x : U128) (e : I128) := reduced_double_width h128 x e negative
  have large (x : Uint256) (e : I128) := reduced_wide_width h256 x e negative
  suffices WidthPreserved (wide.exact_quotient inst n d delta negative) from this r
  unfold wide.exact_quotient
  apply width_bind
  rintro ⟨n, nt⟩
  apply width_bind
  rintro ⟨d, dt⟩
  apply width_bind
  rintro ⟨d1, twos⟩
  apply width_bind
  rintro ⟨residual, fives⟩
  apply width_bind
  intro nt128
  apply width_bind
  intro advanced
  apply width_bind
  intro dt128
  apply width_bind
  intro exponent
  apply width_bind
  intro bits
  apply width_bind
  intro width
  cases width
  · apply width_bind
    intro a
    apply width_bind
    intro b
    exact reduce_width _ a b twos fives exponent negative word word double large
  · apply width_bind
    intro a
    apply width_bind
    intro b
    exact reduce_width _ a b twos fives exponent negative double word double large
  · apply width_bind
    intro a
    apply width_bind
    intro b
    exact reduce_width _ a b twos fives exponent negative large word double large

theorem five_power_growth_bound (count : Nat) :
    5 ^ count < 2 ^ (1 + count * 137 / 59) := by
  by_contra! h
  have enlarged := Nat.pow_le_pow_left h 59
  rw [← pow_mul, ← pow_mul] at enlarged
  have exponents : count * 137 < (1 + count * 137 / 59) * 59 := by omega
  have upper := Nat.pow_lt_pow_right (by decide : 1 < 2) exponents
  have base : (5 : Nat) ^ 59 ≤ 2 ^ 137 := by decide
  have powered := Nat.pow_le_pow_left base count
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 59 count, Nat.mul_comm 137 count] at powered
  exact (Nat.not_lt_of_ge (enlarged.trans powered)) upper

theorem too_small_without_trailing_zero {c e : Int}
    (below : e < -(2 ^ 63 : Int)) (normalized : ¬ (10 : Int) ∣ c) :
    ¬ FitsStorage (decimalValue c e) := by
  rintro ⟨d, f, _, bound, equal⟩
  have hf : e < f := lt_of_lt_of_le below bound.1
  have shifted := coefficient_at_finer_exponent (le_of_lt hf) equal.symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (f - e).toNat ≠ 0 by omega)
  rw [hk, pow_succ, ← mul_assoc, mul_comm _ (10 : Int)] at shifted
  exact normalized ⟨d * 10 ^ k, shifted⟩

theorem exponentCastHolds :
    ExponentCast I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from := by
  intro e
  by_cases low : e < (-9223372036854775808)#i128
  · have below : e.val < -(2 ^ 63 : Int) := low
    exact ⟨fun fits => False.elim (not_lt_of_ge fits.1 below), fun _ => ⟨(), by
      simp only [I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from, low, ite_true]⟩⟩
  · by_cases high : e > 9223372036854775807#i128
    · have above : (2 ^ 63 - 1 : Int) < e.val := high
      exact ⟨fun fits => False.elim (by have := fits.2; omega), fun _ => ⟨(), by
        simp only [I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from,
          low, high, ite_false, ite_true]⟩⟩
    · have lo : ¬ e.val < -(2 ^ 63 : Int) := low
      have hi : ¬ (2 ^ 63 - 1 : Int) < e.val := high
      refine ⟨fun _ => ⟨IScalar.cast .I64 e, ?_, ?_⟩, fun outside =>
        False.elim (outside ⟨by omega, by omega⟩)⟩
      · simp only [I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from,
          low, high, ite_false, Std.lift, Std.bind_ok]
      · rw [IScalar.cast_val_eq]
        apply Int.bmod_eq_of_le
        · change -(2 ^ 63 : Int) ≤ e.val
          omega
        · change e.val < (2 ^ 63 : Int)
          omega

theorem reduced_quotient_below_min {W : Type} (inst : wide.DivisionCoefficient W)
    (coefficient : W) (exponent : I128) (negative : Bool)
    (below : exponent.val < -(2 ^ 63 : Int)) :
    wide.reduced_quotient_result inst coefficient exponent negative = .ok (.Err .Unrepresentable) := by
  have notHigh : ¬ exponent > core.convert.num.FromI128I64.from core.num.I64.MAX := by
    change ¬ (9223372036854775807 : Int) < exponent.val
    omega
  obtain ⟨_, refusal⟩ := (exponentCastHolds exponent).2 (fun fits => not_lt_of_ge fits.1 below)
  simp only [wide.reduced_quotient_result, refusal, Std.lift, Std.bind_ok, notHigh, ite_false]

theorem coefficient_width_correct (c : Contracts) (w : Uint256) :
    ∃ b, payload.coefficient_width w.to_slice = .ok b ∧ b.val ≤ 256 ∧
      (b.val = 0 ↔ coefficientValue w = 0) ∧
      (0 < b.val → 2 ^ (b.val - 1) ≤ coefficientValue w ∧ coefficientValue w < 2 ^ b.val) := by
  let s := w.to_slice
  have len : s.val.length = 4 := DivisionProof.uint256_slice_length w
  have value : wordsValue s.val = coefficientValue w := by simp [s, DivisionProof.coefficient_words]
  obtain ⟨count, used, trim⟩ := integer_words_correct c s (Or.inl len)
  unfold payload.coefficient_width
  rw [used, Std.bind_ok]
  by_cases zero : count = 0#usize
  · rw [ite_eq_left zero]
    have hv := trim.value
    rw [value] at hv
    simp [zero] at hv
    exact ⟨0#u128, rfl, by decide, by simp [← hv], by simp⟩
  · rw [ite_eq_right zero]
    have countPos : 0 < count.val := by scalar_tac
    have countBound : count.val ≤ 4 := len ▸ trim.1
    obtain ⟨j, decrement, vj, _⟩ := checked (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
    change j.val = count.val - 1 at vj
    have hj : j.val < s.val.length := by omega
    obtain ⟨word, read, vw⟩ := checked (Slice.index_usize_spec s j hj)
    have last : (s.val.take count.val).getLast? = some word := by
      rw [List.getLast?_take, ite_eq_right (by omega), ← vj, List.getElem?_eq_getElem hj, ← vw]
      rfl
    obtain ⟨bits, hbits, vbits⟩ := c.1.bitWidth64 word
    change feelite_decnum.core.num.U64.bit_width word = .ok bits at hbits
    have nz := trim.2.2 word last
    rw [ite_eq_right nz] at vbits
    have lo : 2 ^ (bits.val - 1) ≤ word.val := by
      rw [vbits, Nat.add_sub_cancel]
      exact Nat.pow_log_le_self 2 nz
    have hi : word.val < 2 ^ bits.val := by
      rw [vbits]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have wordBound := U64.lt_succ_max word
    have bitBound : bits.val ≤ 64 := by
      rw [vbits]
      exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow nz wordBound)
    have bitPos : 0 < bits.val := by omega
    let count128 := UScalar.cast .U128 count
    let bits128 := UScalar.cast .U128 bits
    have vc : count128.val = count.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U128 _ (by scalar_tac)
    have vbits128 : bits128.val = bits.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U128 _ (by scalar_tac)
    obtain ⟨whole, hwhole, vwhole, _⟩ := checked (U128.sub_spec (x := count128) (y := 1#u128) (by scalar_tac))
    change whole.val = count128.val - 1 at vwhole
    obtain ⟨shift, hshift, vshift⟩ := checked (U128.mul_spec (x := whole) (y := 64#u128) (by scalar_tac))
    change shift.val = whole.val * 64 at vshift
    obtain ⟨b, hb, vb⟩ := checked (U128.add_spec (x := shift) (y := bits128) (by scalar_tac))
    change b.val = shift.val + bits128.val at vb
    have bWidth : b.val = 64 * j.val + bits.val := by omega
    have bPos : 0 < b.val := by omega
    have bBound : b.val ≤ 256 := by omega
    have countEq : count.val = j.val + 1 := by omega
    have place : radix ^ j.val = 2 ^ (64 * j.val) := by rw [radix, ← pow_mul]
    have lowerLen : (s.val.take j.val).length = j.val := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
    have lowerBound := DivisionCorePremises.wordsValue_lt (s.val.take j.val)
    rw [lowerLen] at lowerBound
    have represented : coefficientValue w =
        wordsValue (s.val.take j.val) + radix ^ j.val * word.val := by
      rw [← value, ← trim.value, countEq, List.take_succ_eq_append_getElem hj, ← vw,
        DivisionProof.words_append, lowerLen, DivisionProof.words_cons, DivisionProof.words_nil,
        Nat.mul_zero, Nat.add_zero]
    have interval : 2 ^ (b.val - 1) ≤ coefficientValue w ∧ coefficientValue w < 2 ^ b.val := by
      constructor
      · rw [show b.val - 1 = 64 * j.val + (bits.val - 1) by omega,
          pow_add, ← place, represented]
        exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_left _ _)
      · rw [bWidth, pow_add, ← place, represented]
        calc
          _ < radix ^ j.val + radix ^ j.val * word.val := Nat.add_lt_add_right lowerBound _
          _ = radix ^ j.val * (word.val + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    have nonzero : coefficientValue w ≠ 0 :=
      Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le interval.1)
    refine ⟨b, ?_, bBound, by simp [bPos.ne', nonzero], fun _ => interval⟩
    simp only [decrement, Std.bind_ok]
    change Std.bind (s.index_usize j) _ = _
    simp only [read, hbits, Std.bind_ok, Std.lift]
    change Std.bind (count128 - 1#u128) _ = _
    simp only [hwhole, hshift, Std.bind_ok]
    exact hb

theorem wide_bit_len_correct (c : Contracts) (n : Uint256) :
    ∃ bits, Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len n = .ok bits ∧
      bits.val ≤ 256 ∧ (bits.val = 0 ↔ coefficientValue n = 0) ∧
      (0 < bits.val → 2 ^ (bits.val - 1) ≤ coefficientValue n ∧ coefficientValue n < 2 ^ bits.val) := by
  obtain ⟨b, run, bound, zero, interval⟩ := coefficient_width_correct c n
  have cast : (UScalar.cast .U32 b).val = b.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by scalar_tac)
  refine ⟨UScalar.cast .U32 b, ?_, by rwa [cast], by rwa [cast], by rwa [cast]⟩
  unfold Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len
  simp only [Std.lift, Std.bind_ok, run]

theorem width_for_bits_correct (bits : U32) :
    fixed_exact.normalized.Width.for_bits bits =
      .ok (if bits.val ≤ 64 then .Word else if bits.val ≤ 128 then .DoubleWord else .EightWords) := by
  unfold fixed_exact.normalized.Width.for_bits
  have nonnegative : 0#u32 ≤ bits := Nat.zero_le _
  rw [ite_eq_left nonnegative]
  by_cases small : bits.val ≤ 64
  · rw [ite_eq_left small, ite_eq_left (show bits ≤ 64#u32 from small)]
  · have large : 65#u32 ≤ bits := by change 65 ≤ bits.val; omega
    rw [ite_eq_right small, ite_eq_right (show ¬ bits ≤ 64#u32 from small), ite_eq_left large]
    by_cases medium : bits.val ≤ 128
    · rw [ite_eq_left medium, ite_eq_left (show bits ≤ 128#u32 from medium)]
    · rw [ite_eq_right medium, ite_eq_right (show ¬ bits ≤ 128#u32 from medium)]

theorem wide_low_word_correct (n : Uint256) (fits : coefficientValue n < 2 ^ 64) :
    ∃ low, Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.low_word n = .ok low ∧
      low.val = coefficientValue n := by
  obtain ⟨w0, w1, w2, w3, shape⟩ := four_words n.val n.property
  have value : coefficientValue n = w0.val + radix * wordsValue [w1, w2, w3] := by
    rw [coefficient_words, shape, words_cons]
  have zero : wordsValue [w1, w2, w3] = 0 := by
    by_contra! nonzero
    have large := Nat.mul_le_mul_left radix (Nat.one_le_iff_ne_zero.mpr nonzero)
    rw [value] at fits
    unfold radix at large fits
    omega
  refine ⟨w0, ?_, by simp only [value, zero, Nat.mul_zero, Nat.add_zero]⟩
  unfold Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.low_word payload.read_u64
  simp only [Std.lift, Std.bind_ok, Slice.index_usize, Slice.getElem?_Usize_eq,
    slice_array_val, shape, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]

theorem wide_low_double_correct (n : Uint256) (fits : coefficientValue n < 2 ^ 128) :
    ∃ low, Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.low_double_word n = .ok low ∧
      low.val = coefficientValue n := by
  obtain ⟨w0, w1, w2, w3, shape⟩ := four_words n.val n.property
  obtain ⟨low, run, value⟩ := low_word_pair n w0 w1 w2 w3 shape
  have expanded : coefficientValue n = low.val + 2 ^ 128 * wordsValue [w2, w3] := by
    rw [coefficient_words, shape, value, words_cons, words_cons w1]
    change w0.val + (2 ^ 64 : Nat) * (w1.val + (2 ^ 64 : Nat) * _) =
      (w0.val + (2 ^ 64 : Nat) * w1.val) + (2 ^ 128 : Nat) * _
    ring
  have zero : wordsValue [w2, w3] = 0 := by
    by_contra! nonzero
    have large := Nat.mul_le_mul_left (2 ^ 128) (Nat.one_le_iff_ne_zero.mpr nonzero)
    omega
  exact ⟨low, run, by simp only [expanded, zero, Nat.mul_zero, Nat.add_zero]⟩

private theorem one_word {xs : List U64} (h : xs.length = 1) : ∃ word, xs = [word] := by
  cases xs with
  | nil => cases h
  | cons head tail =>
    cases tail with
    | nil => exact ⟨head, rfl⟩
    | cons next rest => simp at h

theorem division_read_word_correct (words : Slice U64) (width : words.val.length = 1) :
    ∃ c, payload.read_u64 words = .ok c ∧ c.val = wordsValue words.val := by
  obtain ⟨word, shape⟩ := one_word width
  refine ⟨word, ?_, by simp [shape]⟩
  simp only [payload.read_u64, Slice.index_usize, Slice.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]

theorem division_read_double_correct (words : Slice U64)
    (positive : 0 < words.val.length) (width : words.val.length ≤ 2) :
    ∃ c, payload.read_u128 words = .ok c ∧ c.val = wordsValue words.val := by
  by_cases one : words.val.length = 1
  · obtain ⟨word, shape⟩ := one_word one
    have size : words.len = 1#usize := UScalar.eq_of_val_eq one
    refine ⟨core.convert.num.FromU128U64.from word, ?_, ?_⟩
    · simp only [payload.read_u128, ite_eq_left size, Slice.index_usize,
        Slice.getElem?_Usize_eq, shape, show (0#usize).val = 0 from rfl,
        List.getElem?_cons_zero, Std.bind_ok]
    · simp [shape, core.convert.num.FromU128U64.from_val_eq]
  · obtain ⟨low, high, shape⟩ := List.length_eq_two.mp (show words.val.length = 2 by omega)
    have size : ¬words.len = 1#usize := fun h => one (congrArg UScalar.val h)
    obtain ⟨packed, run, value⟩ := pack_words_correct low high
    refine ⟨packed, ?_, by simpa [shape] using value⟩
    simp only [payload.read_u128, ite_eq_right size, Slice.index_usize, Slice.getElem?_Usize_eq,
      shape, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, run]

theorem division_read_wide_correct (words : Slice U64) (width : words.val.length ≤ 4) :
    ∃ c, payload.read_uint256 words = .ok c ∧ wordsValue c.val = wordsValue words.val := by
  let zero := Array.repeat 4#usize 0#u64
  let n := Slice.len words
  have within : n ≤ zero.to_slice.length := by
    change words.val.length ≤ zero.to_slice.val.length
    simpa [zero, Array.to_slice, Array.repeat_val] using width
  obtain ⟨⟨front, back⟩, cut, _, frontLen, update⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨n⟩ zero.to_slice within)
  obtain ⟨copied, copy, contents⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 front words (by
      rw [frontLen]
      rfl))
  subst copied
  let c := Array.from_slice zero (back words)
  have restored := update words
  have length : (back words).val.length = 4 := by
    rw [restored, List.length_setSlice!]
    simp [zero, Array.to_slice]
  have shape : c.val = words.val ++ List.replicate (4 - words.val.length) 0#u64 := by
    rw [Array.from_slice_val _ _ length, restored, List.setSlice!, List.take_zero, List.nil_append,
      Nat.sub_zero, Nat.zero_add]
    change words.val.take (min words.val.length (zero.val.length)) ++
      zero.val.drop (min words.val.length (zero.val.length)) = _
    simp only [zero, Array.repeat_val, List.length_replicate, show (4#usize).val = 4 from rfl]
    rw [min_eq_left width, List.take_length, List.drop_replicate]
  have zeroValue (k : Nat) : wordsValue (List.replicate k 0#u64) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change (0#u64).val + radix * wordsValue (List.replicate k 0#u64) = 0
      simp [ih]
  have cutArray : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨n⟩ =
      .ok (front, Array.from_slice zero ∘ back) := by
    unfold core.array.Array.index_mut
    change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨n⟩ zero.to_slice) _ = _
    rw [cut, Std.bind_ok]
    rfl
  refine ⟨c, ?_, by rw [shape, words_append, zeroValue, Nat.mul_zero, Nat.add_zero]⟩
  unfold payload.read_uint256
  change Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨n⟩) _ = _
  rw [cutArray]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, copy]
  rfl

open private narrow_magnitude canonical_unique toFixed_injective_canonical from DivisionCorePremises

private theorem direct_observation {d : ExactDecimal} {m : Nat} {e : I64} {negative : Bool}
    (hm : coefficientValue (toFixed d).coefficient = m) (he : (toFixed d).exponent = e)
    (hn : (toFixed d).negative = negative) (nonzero : m ≠ 0) (reduced : ¬ 10 ∣ m) :
    exactValue (toFixed d) = decimalValue (signedCoefficient m negative) e.val ∧
      Canonical (toFixed d) := by
  constructor
  · unfold exactValue signedCoefficient
    rw [hm, he, hn]
  · constructor
    · rw [hm]
      exact fun h => (nonzero h).elim
    · rw [hm]
      exact fun _ _ => reduced

private theorem stored_narrow_observation (coeff : U128) (e : I64) (negative : Bool)
    (nonzero : coeff.val ≠ 0) (reduced : ¬ 10 ∣ coeff.val) :
    ∃ d, StoredCoefficient.decimal (.Narrow coeff) e negative = .ok d ∧
      exactValue (toFixed d) = decimalValue (signedCoefficient coeff.val negative) e.val ∧
      Canonical (toFixed d) ∧ WidthCanonical (.Ok d) := by
  refine ⟨.Narrow ⟨coeff, e, negative⟩, ?_, ?_⟩
  · with_unfolding_all change (match coeff with
      | 0#uscalar => ok ExactDecimal.ZERO
      | _ => ok (.Narrow ⟨coeff, e, negative⟩)) = _
    split
    · exact False.elim (nonzero rfl)
    · rfl
  · obtain ⟨value, canonical⟩ := direct_observation
      (d := .Narrow ⟨coeff, e, negative⟩) (narrow_magnitude _) rfl rfl nonzero reduced
    exact ⟨value, canonical, trivial⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem direct_storage_wide (coeff : Uint256) (e : I64) (negative : Bool)
    (nonzero : coefficientValue coeff ≠ 0) (reduced : ¬ 10 ∣ coefficientValue coeff) :
    ∃ d, Coefficient.into_decimal.default Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient
        coeff e negative = .ok d ∧
      exactValue (toFixed d) = decimalValue (signedCoefficient (coefficientValue coeff) negative) e.val ∧
      Canonical (toFixed d) ∧ WidthCanonical (.Ok d) := by
  change ∃ d, Std.bind (StoredCoefficient.from_wide coeff)
    (fun sc => StoredCoefficient.decimal sc e negative) = .ok d ∧ _
  obtain ⟨a,b,c,f,shape⟩ := four_words coeff.val coeff.property
  unfold StoredCoefficient.from_wide
  try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.from_wide
  simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  have large : ∀ h : StoredCoefficient.from_wide coeff = .ok (.Wide coeff),
      ∃ d, StoredCoefficient.decimal (.Wide coeff) e negative = .ok d ∧
        exactValue (toFixed d) = decimalValue (signedCoefficient (coefficientValue coeff) negative) e.val ∧
        Canonical (toFixed d) ∧ WidthCanonical (.Ok d) := by
    intro h
    obtain ⟨value, canonical⟩ := direct_observation
      (d := .Wide ⟨coeff, e, negative⟩) rfl rfl rfl nonzero reduced
    exact ⟨_, rfl, value, canonical, from_wide_width coeff coeff h⟩
  split
  · split
    · obtain ⟨packed, run, hval⟩ := pack_words_correct a b
      have hv : coefficientValue coeff = packed.val := by
        rw [coefficient_words, shape, hval]
        change a.val + radix * (b.val + radix * (0 + radix * (0 + radix * 0))) = _
        simp only [Nat.mul_zero, Nat.add_zero]

      first
      | rw [run]
      | have packedRun : _root_.feelite_decnum.decimal_limb.coefficient_u128 a b = .ok packed := by
          with_unfolding_all exact run
        rw [packedRun]
      simp only [Std.bind_ok, hv]
      exact stored_narrow_observation packed e negative (by rwa [← hv]) (by rwa [← hv])
    · simp only [Std.bind_ok]
      apply large
      unfold StoredCoefficient.from_wide
      try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.from_wide
      simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
        show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  · simp only [Std.bind_ok]
    apply large
    unfold StoredCoefficient.from_wide
    try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.from_wide
    simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
      show (2#usize).val = 2 from rfl, List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]

theorem direct_storage_word (coeff : U64) (e : I64) (negative : Bool)
    (nonzero : coeff.val ≠ 0) (reduced : ¬ 10 ∣ coeff.val) :
    ∃ d, Coefficient.into_decimal.default U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient
        coeff e negative = .ok d ∧
      exactValue (toFixed d) = decimalValue (signedCoefficient coeff.val negative) e.val ∧
      Canonical (toFixed d) ∧ WidthCanonical (.Ok d) := by
  let coeff128 := core.convert.num.FromU128U64.from coeff
  have hv : coeff128.val = coeff.val := U64.cast_U128_val_eq coeff
  obtain ⟨d, run, value, canonical, width⟩ :=
    stored_narrow_observation coeff128 e negative (by rwa [hv]) (by rwa [hv])
  exact ⟨d, by simpa only [fixed_exact.normalized.Coefficient.into_decimal.default,
    U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, Std.bind_ok] using run,
    by rwa [hv] at value, canonical, width⟩

theorem direct_storage_double (coeff : U128) (e : I64) (negative : Bool)
    (nonzero : coeff.val ≠ 0) (reduced : ¬ 10 ∣ coeff.val) :
    ∃ d, Coefficient.into_decimal.default U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient
        coeff e negative = .ok d ∧
      exactValue (toFixed d) = decimalValue (signedCoefficient coeff.val negative) e.val ∧
      Canonical (toFixed d) ∧ WidthCanonical (.Ok d) := by
  obtain ⟨d, run, facts⟩ := stored_narrow_observation coeff e negative nonzero reduced
  exact ⟨d, by simpa only [Coefficient.into_decimal.default,
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, Std.bind_ok,
    show core.convert.FromSame.from coeff = coeff from rfl] using run, facts⟩

theorem direct_matches_normalization (c : Contracts) (n : Uint256) (e : I128)
    (negative : Bool) (domain : ExponentInNormalizeDomain e.val)
    (d : ExactDecimal) (value : exactValue (toFixed d) = normalizationValue n e negative)
    (canonical : Canonical (toFixed d)) (width : WidthCanonical (.Ok d)) :
    wide.result Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n e negative =
      .ok (.Ok d) := by
  obtain ⟨r, run, obs⟩ := c.2.normalize.valueOrUnrepresentable n e negative domain
  have run' : fixed_exact.normalized.normalize
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization n e negative = .ok r := run
  unfold wide.result
  rw [run', Std.bind_ok]
  cases r with
  | Ok out =>
    have width' := c.2.normalize.widthCanonical n e negative (.Ok out) domain run
    have same := toFixed_injective_canonical width' width
      (canonical_unique obs.2 canonical (obs.1.trans value.symm))
    subst out
    rfl
  | Err err =>
    cases err
    exact False.elim (obs ⟨toFixed d, value⟩)

theorem scalar_div_rem_value {ty : UScalarTy} (n d : UScalar ty) (positive : 0 < d.val) :
    ∃ q r, (do
      let q ← n / d
      let product ← q * d
      let r ← n - product
      ok (.Ok (q, r))) = (ok (.Ok (q, r)) :
        Result (core.result.Result (UScalar ty × UScalar ty) CompactDivisionError)) ∧
      r.val < d.val ∧ n.val = q.val * d.val + r.val := by
  obtain ⟨q, qRun, qv⟩ := UScalar.div_spec n (Nat.ne_of_gt positive)
  have leN : q.val * d.val ≤ n.val := by rw [qv]; exact Nat.div_mul_le_self _ _
  have bound : n.val ≤ UScalar.max ty := by
    rw [UScalar.max_def]
    have := n.hBounds
    omega
  obtain ⟨p, pRun, pv⟩ := checked (UScalar.mul_spec (x := q) (y := d) (leN.trans bound))
  obtain ⟨r, rRun, rv, _⟩ := checked (UScalar.sub_spec (x := n) (y := p) (pv ▸ leN))
  have value : r.val = n.val % d.val := by
    have eq := Nat.mod_add_div n.val d.val
    rw [rv, pv, qv, Nat.mul_comm (_ / _)]
    omega
  refine ⟨q, r, by simp only [qRun, pRun, rRun, Std.bind_ok], ?_, ?_⟩
  · rw [value]
    exact Nat.mod_lt _ positive
  · rw [rv, pv]
    omega

theorem scalar_bit_len_value {ty : UScalarTy} (n : UScalar ty) (width : U32)
    (hwidth : width.val = ty.numBits) :
    ∃ bits, (width - (⟨(n.bv.leadingZeros : BitVec 32)⟩ : U32) : Result U32) = .ok bits ∧
      bits.val ≤ ty.numBits ∧ (bits.val = 0 ↔ n.val = 0) ∧
      (0 < bits.val → 2 ^ (bits.val - 1) ≤ n.val ∧ n.val < 2 ^ bits.val) := by
  let zeros : U32 := ⟨(n.bv.leadingZeros : BitVec 32)⟩
  have hzero : n.bv = 0 ↔ n.val = 0 := BitVec.toNat_inj.symm
  have zerosNat : n.bv.leadingZeros = if n.val = 0 then ty.numBits else
      ty.numBits - Nat.log 2 n.val - 1 := by
    unfold BitVec.leadingZeros
    by_cases zero : n.val = 0
    · rw [ite_eq_left zero, ite_eq_left (hzero.mpr zero)]
    · rw [ite_eq_right zero, ite_eq_right (mt hzero.mp zero)]
      rfl
  have zerosBound : n.bv.leadingZeros ≤ width.val := by
    rw [zerosNat, hwidth]
    split <;> omega
  have zv : zeros.val = n.bv.leadingZeros := by
    change (BitVec.ofNat 32 n.bv.leadingZeros).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (zerosBound.trans_lt (U32.lt_succ_max width))]
  obtain ⟨bits, run, hv, _⟩ := checked (U32.sub_spec (x := width) (y := zeros) (by omega))
  rw [zv, zerosNat, hwidth] at hv
  have bv : bits.val = if n.val = 0 then 0 else Nat.log 2 n.val + 1 := by
    by_cases zero : n.val = 0
    · simp only [ite_eq_left zero] at hv ⊢
      omega
    · simp only [ite_eq_right zero] at hv ⊢
      have hlog := Nat.log_lt_of_lt_pow zero n.hBounds
      omega
  refine ⟨bits, run, ?_, ?_, ?_⟩
  · rw [bv]
    split
    · omega
    · exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by assumption) n.hBounds)
  · rw [bv]
    by_cases zero : n.val = 0 <;> simp [zero]
  · intro positive
    have nz : n.val ≠ 0 := by intro zero; simp [zero] at bv; omega
    rw [ite_eq_right nz] at bv
    rw [bv, Nat.add_sub_cancel]
    exact ⟨Nat.pow_log_le_self 2 nz, Nat.lt_pow_succ_log_self (by decide) _⟩

end Feelite.DivisionProof
