import DecimalRoot
import SampleVarianceMomentProof
import SumGroupsJoin
import SumGroupsArrange

namespace Feelite.DecimalVariance

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionCorePremises (wordsValue)
open SampleRatioCompose (Divisor divisorWord)
open SampleVarianceMomentSpec (variance nonzero Basis Profile slot outputExp)
open SumGroupsSpec (Converted)
open DecimalStorage (Fits)
open feelite_decnum
open private converted_terms from SumGroupsArrange
open private reduced_bounds converted_fits from DecimalSumSpan

private theorem logical {xs ys : List FixedExactDecimal} (converted : Converted xs ys) :
    ys.length = xs.length ∧ variance ys = variance xs := by
  have same : ys.length = xs.length ∧ ys.map exactValue = xs.map exactValue := by
    induction converted with
    | nil => exact ⟨rfl, rfl⟩
    | cons head _ ih => simp only [List.length_cons, List.map_cons, ih.1, ih.2, head.exact, and_self]
  have squares (zs : List FixedExactDecimal) :
      SampleVarianceMomentSpec.squares zs = ((zs.map exactValue).map fun v => v ^ 2).sum := by
    simp [SampleVarianceMomentSpec.squares, Function.comp_def]
  refine ⟨same.1, ?_⟩
  unfold variance SampleVarianceMomentSpec.total
  rw [squares, squares xs, same.1, same.2]

private theorem measured {xs ys : List FixedExactDecimal} (converted : Converted xs ys)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) {b : I64} {w : ℕ}
    (basis : Basis ys b) (profile : Profile ys b w) : w ≤ 12 ∧ b.val < 76 := by
  have bounds : ∀ x ∈ nonzero ys, -76 ≤ x.exponent.val ∧ x.exponent.val < 76 := by
    intro x hx
    obtain ⟨mem, nz⟩ := List.mem_filter.mp hx
    apply reduced_bounds x _ (converted_fits converted valid x mem)
    apply (converted_terms converted).2
    exact List.mem_filter.mpr ⟨mem, decide_eq_true (by simpa [SumGroupsSpec.magnitude] using nz)⟩
  have base : -76 ≤ b.val ∧ b.val < 76 := by
    rcases basis.2 with ⟨_, eq⟩ | ⟨x, hx, rfl⟩
    · omega
    · exact bounds x hx
  refine ⟨?_, base.2⟩
  rcases profile.2 with ⟨_, eq⟩ | ⟨x, hx, row⟩
  · omega
  have upper := (bounds x hx).2
  obtain ⟨u, _, v, _, trimmed, _, _, _, cnt, eq⟩ := row.width
  have short := trimmed.1
  have four : x.coefficient.val.length = 4 := x.coefficient.property
  unfold SumDecimalAlignmentSpec.count SampleVarianceMomentSpec.shift at cnt
  omega

private theorem alignment (a : SampleRatioLeaves.Arithmetic) :
    SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted := by
  exact MeanGrouping.alignment a.shared

structure Encoded (xs : List FixedExactDecimal) (words : Slice U64)
    (n : Divisor) (d : U128) (e : I128) : Prop where
  positive : 0 < d.val
  count : d.val = xs.length * (xs.length - 1)
  wrap : core.num.nonzero.NonZero.new divisorWord d = .ok (some n)
  get : core.num.nonzero.NonZero.get divisorWord n = .ok d
  lower : -(2 ^ 64 : ℤ) ≤ e.val
  upper : wordsValue words.val ≠ 0 → e.val ≤ 152
  length : words.val.length * 128 ≤ Usize.max
  exact : decimalValue (wordsValue words.val) e.val = variance xs * d.val

theorem encode (a : SampleRatioLeaves.Arithmetic)
    (xs : List FixedExactDecimal) (two : 2 ≤ xs.length) (size : xs.length ≤ Usize.max)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) :
    ∃ words n d e, Encoded xs words n d e := by
  have p := SampleRatioLeaves.premises a
  obtain ⟨ys, converted⟩ := SumGroups.convert SumGroups.padding (MeanGrouping.padding a.shared) xs
  obtain ⟨len, same⟩ := logical converted
  have max : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq, U64.max_eq]; decide
    · rw [h]
  have smallCount : ys.length < DivisionCorePremises.radix := by
    have bound := size.trans max
    rw [U64.max_eq] at bound
    rw [DivisionCorePremises.radix]
    omega
  obtain ⟨b, basis⟩ := SampleVarianceMoment.basis ys
  let contracts : SampleVarianceMomentSpec.Contracts := ⟨alignment a, p.prepare⟩
  obtain ⟨w, profile⟩ := SampleVarianceMoment.profile contracts ys b basis
  obtain ⟨exact, _, enc⟩ :=
    SampleVarianceMoment.exact_encoding SampleVarianceMoment.pair_identity SampleVarianceMoment.fold_correct
      SampleVarianceMoment.exact_moments SampleVarianceMoment.bounds SampleVarianceMoment.encoding
      contracts ys b w profile smallCount
  obtain ⟨d, hd, count⟩ := SampleVarianceMoment.denominator_wide ys.length (by omega) smallCount
  obtain ⟨small, high⟩ := measured converted valid basis profile
  have usize : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]
    · rw [h, U64.max_eq]; decide
  obtain ⟨words, value, short, _⟩ := enc (by unfold slot; omega)
  obtain ⟨n, wrap, get⟩ := p.nonzero.wrap d hd.ne'
  let z := outputExp (wordsValue words.val) b
  have bound : -(2 ^ 64 : ℤ) ≤ z ∧ z ≤ 152 := by
    unfold z outputExp
    split <;> scalar_tac
  let e := I128.ofIntCore z (by scalar_tac)
  have exponent : e.val = z := I128.ofInt_val_eq _
  refine ⟨words, n, d, e, hd, by rw [count, len], wrap, get, by rw [exponent]; exact bound.1,
    fun _ => by rw [exponent]; exact bound.2,
    by unfold slot at short; omega, ?_⟩
  rw [exponent]
  unfold z
  rw [value, exact.numerator, ← same, variance, ← count,
    div_mul_cancel₀ _ (by exact_mod_cast hd.ne'), exact.pairwise]

open SampleRatioScalingSpec (numerator denominator shift)
theorem sample (arithmetic : SampleRatioLeaves.Arithmetic)
    {xs words n d e} (encoded : Encoded xs words n d e) (scale : DecimalScale)
    (hs : scale.val ≤ 38) :
    let a := numerator (wordsValue words.val) (shift e scale)
    let b := denominator d.val (shift e scale)
    0 < b ∧ (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = variance xs ∧
      ∃ out, fixed_sqrt.sample_ratio.sample_ratio words n e scale = .ok out ∧
        SampleRatioCompose.rangeCorrect a b (-(scale.val : ℤ)) out := by
  have p := SampleRatioLeaves.premises arithmetic
  obtain ⟨out, run, traced⟩ := SampleRatio.traced p words n d e scale encoded.get
    ⟨hs, encoded.lower, encoded.upper, encoded.length⟩
  have pos := encoded.positive
  have positive : 0 < denominator d.val (shift e scale) := by unfold denominator; positivity
  refine ⟨positive, ?_, out, run, SampleRatioCompose.correctAtScale traced⟩
  have identity := DecimalSqrt.radicand (wordsValue words.val) e.val scale.val
  have eq := encoded.exact
  rw [DivisionProof.decimalValue_eq, Int.cast_natCast] at eq
  have den : denominator d.val (shift e scale) = denominator 1 (shift e scale) * d.val := by
    simp [denominator, mul_comm]
  rw [den, Nat.cast_mul, div_mul_eq_div_div, div_mul_eq_mul_div, shift, identity, eq,
    mul_div_cancel_right₀ _ (by positivity)]

private theorem large_pair_off_grid (k : ℕ) : 2 * (9 * 10 ^ 75) ^ 2 ≠ k ^ 2 := by
  intro h
  have bad := congrArg (· % 11) h
  rw [Nat.pow_mod k] at bad
  have impossible : ∀ i : Fin 11, 2 * (9 * 10 ^ 75) ^ 2 % 11 ≠ i.val ^ 2 % 11 := by decide
  exact impossible ⟨k % 11, Nat.mod_lt _ (by decide)⟩ bad

theorem overflow_pair (arithmetic : SampleRatioLeaves.Arithmetic) :
    ∃ x y : FixedExactDecimal,
      exactValue x = 9 * 10 ^ 75 ∧ exactValue y = -(9 * 10 ^ 75) ∧
      (∀ z ∈ [x, y], Fits 76 (exactValue z)) ∧
      (∃ words n d e, Encoded [x, y] words n d e) ∧
      ∀ words n d e, Encoded [x, y] words n d e →
        fixed_sqrt.sample_ratio.sample_ratio words n e 0#u8 = .ok (.Err .CoefficientOverflow) := by
  have positive : Fits 76 ((9 : ℚ) * 10 ^ 75) :=
    ⟨9 * 10 ^ 75, 0, by decide, by decide, by norm_num⟩
  have negative := DecimalStorage.neg positive
  obtain ⟨x, hx⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits positive)
  obtain ⟨y, hy⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits negative)
  have good : ∀ z ∈ [x, y], Fits 76 (exactValue z) := by
    simp only [List.forall_mem_cons, hx, hy]
    exact ⟨positive, negative, by simp⟩
  refine ⟨x, y, hx, hy, good, encode arithmetic [x, y] (by simp)
    (by have := Usize.cMax_bound_concrete.1; simp; omega) good, ?_⟩
  intro words n d e encoded
  obtain ⟨hb, ratio, out, run, correct⟩ := sample arithmetic encoded 0#u8 (by decide)
  let a := numerator (wordsValue words.val) (shift e 0#u8)
  let b := denominator d.val (shift e 0#u8)
  have div : (a : ℚ) / b = ((2 * (9 * 10 ^ 75) ^ 2 : ℕ) : ℚ) := by
    have h : (a : ℚ) / b * ((10 : ℚ) ^ (-(0 : ℤ))) ^ 2 = variance [x, y] := ratio
    rw [neg_zero, zpow_zero, one_pow, mul_one] at h
    rw [h]
    norm_num [variance, SampleVarianceMomentSpec.total, SampleVarianceMomentSpec.squares, hx, hy]
  have eq : a = b * (2 * (9 * 10 ^ 75) ^ 2) := by
    have h := (div_eq_iff (show (b : ℚ) ≠ 0 by exact_mod_cast hb.ne')).mp div
    rw [mul_comm] at h
    exact_mod_cast h
  have outside : SampleRatioCompose.outsideRange a b := by
    constructor
    · rintro ⟨k, onGrid⟩
      exact large_pair_off_grid k (Nat.eq_of_mul_eq_mul_left hb (eq.symm.trans onGrid))
    · rw [eq, ← mul_assoc, mul_comm 4 b, mul_assoc]
      exact Nat.mul_le_mul_left b (by decide)
  exact run.trans (congrArg Result.ok (correct.1 outside))

#print axioms encode
#print axioms sample
#print axioms overflow_pair

end Feelite.DecimalVariance
