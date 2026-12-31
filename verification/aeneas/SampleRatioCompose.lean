import SampleRatioSpec
import SquareRootScaleGridProof

namespace Feelite.SampleRatioCompose

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue wordsValue_lt)
open DivisionSpec (exactValue decimalValue FitsStorage)
open RootOutcome (Outcome)
open SquareRootMidpointSpec (Nearest)
open SquareRootStorageDecisionSpec (FiniteRoot Candidates)
open SquareRootScaleGridSpec (Within)
open SampleRatioScalingSpec (shift gained lost numerator denominator Chosen)
open SampleRatioSpec (Correct Inputs)
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

abbrev Divisor := core.num.nonzero.NonZero U128 core.num.niche_types.NonZeroU128Inner
noncomputable abbrev divisorWord := U128.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU128Inner

def DivisorPositive : Prop :=
  ∀ (n : Divisor) (d : U128), core.num.nonzero.NonZero.get divisorWord n = .ok d → 0 < d.val

structure NonZeroFor {N : Type} (get : N → Result U128) (new : U128 → Result (Option N)) : Prop where
  positive : ∀ n, ∃ d, get n = .ok d ∧ 0 < d.val
  wrap : ∀ d, d.val ≠ 0 → ∃ n, new d = .ok (some n) ∧ get n = .ok d

abbrev NonZero := NonZeroFor (core.num.nonzero.NonZero.get divisorWord)
  (core.num.nonzero.NonZero.new divisorWord)

theorem NonZero.divisorPositive (h : NonZero) : DivisorPositive := by
  intro n d run
  obtain ⟨x, get, positive⟩ := h.positive n
  have equal : x = d := by simpa only [Result.ok.injEq] using get.symm.trans run
  exact equal ▸ positive

def onGrid (a b : ℕ) : Prop := ∃ k : ℕ, a = b * k ^ 2

def outsideRange (a b : ℕ) : Prop :=
  ¬ onGrid a b ∧ b * (2 * 10 ^ 76 - 1) ^ 2 ≤ 4 * a

def rangeCorrect (a b : ℕ) (e : ℤ) (out : Outcome) : Prop :=
  (outsideRange a b → out = .Err .CoefficientOverflow) ∧
  (¬ outsideRange a b → Correct a b e out)

theorem below_range {a b : ℕ} (h : a ≤ b * (10 ^ 76 - 1) ^ 2) (pos : 0 < b) :
    ¬ outsideRange a b := by
  rintro ⟨_, huge⟩
  have lt := Nat.mul_lt_mul_of_pos_left
    (show 4 * (10 ^ 76 - 1 : ℕ) ^ 2 < (2 * 10 ^ 76 - 1) ^ 2 by decide) pos
  rw [← mul_assoc, mul_comm b, mul_assoc] at lt
  exact (not_le_of_gt lt) (huge.trans (Nat.mul_le_mul_left 4 h))

theorem range_iff {a b k : ℕ} (positive : 0 < b) (near : Nearest a b k) :
    outsideRange a b ↔ ¬ onGrid a b ∧ 10 ^ 76 ≤ k := by
  unfold outsideRange
  apply and_congr_right
  intro _
  constructor
  · intro large
    by_contra! small
    have le : 2 * k + 1 ≤ 2 * 10 ^ 76 - 1 := by omega
    have eq := le_antisymm (near.1.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left le 2))) large
    have edge : 2 * k + 1 = 2 * 10 ^ 76 - 1 := by
      by_contra h
      have lt := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (lt_of_le_of_ne le h) (by decide : (2 : ℕ) ≠ 0)) positive
      exact lt.not_ge (large.trans near.1)
    rw [← edge] at eq
    have := near.2.2 (Or.inl eq)
    omega
  · intro big
    exact (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) 2)).trans
      (near.2.1 (by omega))

theorem range_ok {a b : ℕ} {e : ℤ} {y : DivisionSpec.FixedExactDecimal}
    (h : rangeCorrect a b e (.Ok y)) : Correct a b e (.Ok y) :=
  h.2 (fun outside => by cases h.1 outside)

def targetAtScale
    (kernel : Slice U64 → Divisor → I128 → DecimalScale → Result Outcome) : Prop :=
  ∀ (words : Slice U64) (n : Divisor) (d : U128) (e : I128) (scale : DecimalScale),
    core.num.nonzero.NonZero.get divisorWord n = .ok d → Inputs words e scale →
    ∃ out, kernel words n e scale = .ok out ∧
      rangeCorrect (numerator (wordsValue words.val) (shift e scale))
        (denominator d.val (shift e scale)) (-(scale.val : Int)) out

def WithNearest (a b : ℕ) (e : ℤ) (out : Outcome) : Prop :=
  Correct a b e out ∧
    (¬ FiniteRoot a b → ∃ (k : ℕ) (y : DivisionSpec.FixedExactDecimal),
      out = .Ok y ∧ Nearest a b k ∧ exactValue y = decimalValue k e)

def nearestAtScale (a b : ℕ) (e : ℤ) (out : Outcome) : Prop :=
  (outsideRange a b → out = .Err .CoefficientOverflow) ∧
  (¬ outsideRange a b → WithNearest a b e out)

theorem correctAtScale {a b : ℕ} {e : ℤ} {out : Outcome} (h : nearestAtScale a b e out) :
    rangeCorrect a b e out :=
  ⟨h.1, fun inside => (h.2 inside).1⟩

def tracedAtScale : Prop :=
  ∀ (words : Slice U64) (n : Divisor) (d : U128) (e : I128) (scale : DecimalScale),
    core.num.nonzero.NonZero.get divisorWord n = .ok d → Inputs words e scale →
    ∃ out, sample_ratio words n e scale = .ok out ∧
      nearestAtScale (numerator (wordsValue words.val) (shift e scale))
        (denominator d.val (shift e scale)) (-(scale.val : Int)) out

/-- A stored zero is the result for every ratio below a quarter of a squared quantum. -/
theorem zero_rounded {a b : ℕ} {e : ℤ} {y : DivisionSpec.FixedExactDecimal}
    (coefficient : y.coefficient.val = List.replicate 4 0#u64) (small : 4 * a < b) :
    nearestAtScale a b e (.Ok y) := by
  have bound : b ≤ b * (2 * 10 ^ 76 - 1) ^ 2 := Nat.le_mul_of_pos_right _ (by decide)
  refine ⟨fun large => False.elim ((small.trans_le bound).not_ge large.2), fun _ => ?_⟩
  have value : exactValue y = decimalValue 0 e := by
    unfold exactValue DivisionSpec.coefficientValue
    rw [coefficient]
    simp [decimalValue, List.replicate]
  have nearest : Nearest a b 0 :=
    ⟨by simp; omega, fun h => absurd h (lt_irrefl 0), fun _ => rfl⟩
  exact ⟨⟨fun _ => ⟨0, nearest, value⟩, fun _ => ⟨0, ⟨by simp, by simp; omega⟩, value⟩⟩,
    fun _ => ⟨0, y, rfl, nearest, value⟩⟩

alias zero_correct := zero_rounded

theorem bounded {words : Slice U64} {e : I128} {used : Usize}
    (upper : wordsValue words.val ≠ 0 → e.val ≤ 152)
    (zero : wordsValue words.val = 0 → used = 0#usize) :
    massert (used = 0#usize || e ≤ 152#i128) = ok () := by
  apply (massert_ok _).2
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact or_iff_not_imp_left.mpr fun nonzero =>
    (IScalar.le_equiv _ _).mpr (upper (mt zero nonzero))

/-- The result of `sample_ratio` on a grid chosen by `ratio_scaling`. -/
def ScaledCase : Prop :=
  ∀ (words : Slice U64) (n : Divisor) (d : U128) (e : I128) (scale : DecimalScale)
    (grid : ScaleDirection),
    core.num.nonzero.NonZero.get divisorWord n = .ok d → Inputs words e scale →
    wordsValue words.val ≠ 0 →
    ratio_scaling words e scale = .ok (.Scaled grid) →
    Chosen words (shift e scale) (.Scaled grid) →
    ∃ out, sample_ratio words n e scale = .ok out ∧
      nearestAtScale (numerator (wordsValue words.val) (shift e scale))
        (denominator d.val (shift e scale)) (-(scale.val : Int)) out

theorem composed (positive : DivisorPositive) (drop : AggregateDecimalDownshiftSpec.Contracts)
    (scaling : SampleRatioScalingSpec.Target ratio_scaling) (scaled : ScaledCase) :
    tracedAtScale := by
  intro words n d e scale get inputs
  have grid : SquareRootScaleGridSpec.Contracts := ⟨drop.searchLast, drop.usedLength⟩
  obtain ⟨u, used, zeroIff⟩ := SquareRootScaleGrid.count grid words
  have dpos := positive n d get
  obtain ⟨fed, fedRun, coefficient, _, _⟩ := SquareRootScaleGrid.zero
  by_cases hu : u = 0#usize
  · have value0 : wordsValue words.val = 0 := zeroIff.mp (by rw [hu]; rfl)
    refine ⟨.Ok fed, ?_, ?_⟩
    · unfold sample_ratio
      simp only [used, Std.bind_ok, bounded inputs.upper fun _ => hu]
      simp only [hu, ite_true, fedRun, Std.bind_ok]
    · unfold numerator
      rw [value0, Nat.zero_mul]
      exact zero_rounded coefficient (by
        unfold denominator
        have := Nat.mul_pos dpos (Nat.pow_pos (n := lost (shift e scale)) (by decide : 0 < 10))
        omega)
  · have valueNe : wordsValue words.val ≠ 0 := fun h => hu ((UScalar.eq_equiv _ _).mpr (zeroIff.mpr h))
    obtain ⟨rs, scalingRun, chosen⟩ := scaling words e scale inputs.scale
      (abs_le.mpr ⟨inputs.lower, (inputs.upper valueNe).trans (by norm_num)⟩)
    cases rs with
    | RoundedZero =>
      have lt : shift e scale < -(20 * (words.val.length : Int) + 2) := chosen
      refine ⟨.Ok fed, ?_, ?_⟩
      · unfold sample_ratio
        simp only [used, Std.bind_ok, bounded inputs.upper fun h => (valueNe h).elim]
        simp only [hu, ite_false, scalingRun, fedRun, Std.bind_ok]
      · have g0 : gained (shift e scale) = 0 := by unfold gained; omega
        unfold numerator denominator
        rw [g0, pow_zero, Nat.mul_one]
        exact zero_rounded coefficient
          (SquareRootScaleGrid.tiny _ _ _ _ (wordsValue_lt _) dpos (by unfold lost; omega))
    | Scaled g => exact scaled words n d e scale g get inputs valueNe scalingRun chosen

#print axioms composed

end Feelite.SampleRatioCompose
