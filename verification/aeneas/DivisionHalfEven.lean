import DivisionDirected

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum feelite_decnum.fixed_division
private theorem decimal_scale_coefficient (coefficient places : Nat) (e : Int) (negative : Bool) :
    decimalValue (signedCoefficient (coefficient * 10 ^ places) negative) e =
      decimalValue (signedCoefficient coefficient negative) (e + (places : Int)) := by
  simp only [decimalValue_eq, zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast]
  cases negative <;> simp [signedCoefficient, Nat.cast_mul, Nat.cast_pow] <;> ring

theorem half_even_intCast (i : Int) : roundHalfEven (i : ℚ) = i := by
  simp [roundHalfEven, rat_floor_as_int]

theorem half_even_neg (x : ℚ) : roundHalfEven (-x) = -roundHalfEven x := by
  let p := x.floor
  let f := x - (p : ℚ)
  have hfloor : x.floor = p := rfl
  have hi : (p : ℚ) ≤ x ∧ x < (p : ℚ) + 1 := by
    exact Int.floor_eq_iff.mp (rat_floor_as_int x).symm
  have hflo : 0 ≤ f := sub_nonneg.mpr hi.1
  have hfhi : f < 1 := by dsimp [f]; linarith [hi.2]
  by_cases hexact : f = 0
  · have hx : x = (p : ℚ) := sub_eq_zero.mp hexact
    rw [hx, ← Int.cast_neg, half_even_intCast, half_even_intCast]
  · have hfpos : 0 < f := lt_of_le_of_ne hflo (Ne.symm hexact)
    have negfloor : (-x).floor = -p - 1 := by
      rw [rat_floor_as_int, Int.floor_eq_iff]
      push_cast
      dsimp [f] at hfpos hfhi
      constructor <;> linarith
    have negfraction : -x - ((-p - 1 : Int) : ℚ) = 1 - f := by
      push_cast
      dsimp [f]
      ring
    unfold roundHalfEven
    dsimp only
    rw [negfloor, hfloor, negfraction]
    change (if (1 - f < 1 / 2 ∨ (1 - f = 1 / 2 ∧ (-p - 1) % 2 = 0))
        then -p - 1 else -p - 1 + 1) =
      -(if (f < 1 / 2 ∨ (f = 1 / 2 ∧ p % 2 = 0)) then p else p + 1)
    rcases lt_trichotomy f (1 / 2 : ℚ) with hlow | htie | hhigh
    · have hl : ¬ 1 - f < (1 / 2 : ℚ) := by linarith
      have he : 1 - f ≠ (1 / 2 : ℚ) := by linarith
      rw [ite_eq_right (fun h => h.elim hl (fun h => he h.1)), ite_eq_left (Or.inl hlow)]
      omega
    · have hn : 1 - f = (1 / 2 : ℚ) := by linarith
      have par : (-p - 1) % 2 = 0 ↔ p % 2 ≠ 0 := by omega
      by_cases hp : p % 2 = 0
      · rw [ite_eq_right (fun h => h.elim (by rw [hn]; exact lt_irrefl _)
            (fun h => (par.mp h.2) hp)), ite_eq_left (Or.inr ⟨htie, hp⟩)]
        omega
      · rw [ite_eq_left (Or.inr ⟨hn, par.mpr hp⟩),
          ite_eq_right (fun h => h.elim (by rw [htie]; exact lt_irrefl _) (fun h => hp h.2))]
        omega
    · have hl : 1 - f < (1 / 2 : ℚ) := by linarith
      have he : f ≠ (1 / 2 : ℚ) := ne_of_gt hhigh
      have hn : ¬ f < (1 / 2 : ℚ) := not_lt_of_ge hhigh.le
      rw [ite_eq_left (Or.inl hl), ite_eq_right (fun h => h.elim hn (fun h => he h.1))]
      omega

theorem half_even_of_remainder (p r d : Nat) (hd : 0 < d) (hr : r < d) :
    roundHalfEven ((p : ℚ) + (r : ℚ) / (d : ℚ)) =
      ((p + incrementUnits .HalfEven p r d : Nat) : Int) := by
  obtain ⟨hf, _⟩ := floor_and_ceil_of_remainder (p := p) hd hr
  have hdp : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hpart : (p : ℚ) + (r : ℚ) / (d : ℚ) - ((p : Int) : ℚ) = (r : ℚ) / (d : ℚ) := by
    push_cast
    ring
  have below : (r : ℚ) / (d : ℚ) < 1 / 2 ↔ 2 * r < d := by
    rw [div_lt_iff₀ hdp]
    constructor
    · intro h
      exact_mod_cast (show (2 : ℚ) * (r : ℚ) < (d : ℚ) by linarith)
    · intro h
      have h' : (2 : ℚ) * (r : ℚ) < (d : ℚ) := by exact_mod_cast h
      linarith
  have exactHalf : (r : ℚ) / (d : ℚ) = 1 / 2 ↔ 2 * r = d := by
    rw [div_eq_iff hdp.ne']
    constructor
    · intro h
      exact_mod_cast (show (2 : ℚ) * (r : ℚ) = (d : ℚ) by linarith)
    · intro h
      have h' : (2 : ℚ) * (r : ℚ) = (d : ℚ) := by exact_mod_cast h
      linarith
  have parity : (p : Int) % 2 = 0 ↔ p % 2 = 0 := by omega
  unfold roundHalfEven
  dsimp only
  rw [hf, hpart]
  simp only [below, exactHalf, parity]
  rcases lt_trichotomy (2 * r) d with h | h | h
  · have cmp := Nat.compare_eq_lt.mpr h
    simp [h, cmp, incrementUnits, roundingIncrement]
  · have hn : (r != 0) = true := bne_iff_ne.mpr (by omega)
    by_cases even : p % 2 = 0
    · simp [h, even, hn, incrementUnits, roundingIncrement]
    · have hb : (p % 2 != 0) = true := bne_iff_ne.mpr even
      simp [h, even, hb, hn, incrementUnits, roundingIncrement]
  · have cmp := Nat.compare_eq_gt.mpr h
    have hn : (r != 0) = true := bne_iff_ne.mpr (by omega)
    simp [not_lt_of_ge h.le, ne_of_gt h, cmp, hn, incrementUnits, roundingIncrement]

def halfEvenMagnitude (quantum : Int) (negative : Bool) (x : ℚ) : ℚ :=
  let units := roundHalfEven (x / (10 : ℚ) ^ quantum)
  decimalValue (if negative then -units else units) quantum

theorem half_even_roundAt (quantum : Int) (negative : Bool) (x : ℚ) :
    RoundAt .HalfEven quantum negative x (halfEvenMagnitude quantum negative x) := by
  intro p r d exponent hd hr hle hand xeq
  have h10 : (10 : ℚ) ≠ 0 := by decide
  rcases hand with he | hrz
  · subst exponent
    have eq : x / (10 : ℚ) ^ quantum = (p : ℚ) + (r : ℚ) / (d : ℚ) := by
      rw [xeq, mul_div_cancel_right₀ _ (zpow_ne_zero _ h10)]
    unfold halfEvenMagnitude
    rw [eq, half_even_of_remainder _ _ _ hd hr]
    rfl
  · subst r
    let gap := (exponent - quantum).toNat
    have hgap : (gap : Int) = exponent - quantum := Int.toNat_of_nonneg (by omega)
    have he : exponent = quantum + (gap : Int) := by omega
    have eq : x / (10 : ℚ) ^ quantum = ((p * 10 ^ gap : Nat) : ℚ) := by
      rw [xeq]
      simp only [Nat.cast_zero, zero_div, add_zero, mul_div_assoc, ← zpow_sub₀ h10]
      rw [← hgap, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold halfEvenMagnitude
    rw [eq]
    rw [show ((p * 10 ^ gap : Nat) : ℚ) = (((p * 10 ^ gap : Nat) : Int) : ℚ) by norm_cast,
      half_even_intCast, incrementUnits_exact, Nat.add_zero]
    change decimalValue (signedCoefficient (p * 10 ^ gap) negative) quantum =
      decimalValue (signedCoefficient p negative) exponent
    rw [decimal_scale_coefficient, ← he]

theorem half_even_matches_required (scale : DecimalScale) (negative : Bool) (x : ℚ) :
    halfEvenMagnitude (-(scale.val : Int)) negative x =
      requiredValue (.HalfEven scale) (if negative then -x else x) := by
  cases negative <;> simp [halfEvenMagnitude, requiredValue, decimalValue_eq, half_even_neg]

private theorem checked_quantum_exponent (c : Contracts) (scale : DecimalScale)
    (dom : InDomain (.HalfEven scale)) :
    ∃ s : I32, ∃ q : I128, DecimalScale.get scale = .ok s ∧
      (-. (core.convert.num.FromI128I32.from s) : Result I128) = .ok q ∧
      q.val = -(scale.val : Int) ∧ -38 ≤ q.val ∧ q.val ≤ 0 := by
  obtain ⟨s, hs, hval⟩ := c.1.fromU8 scale
  let i := core.convert.num.FromI128I32.from s
  have hi : i.val = s.val := by scalar_tac
  have hmin : i ≠ IScalar.min .I128 := by
    intro he
    change i.val = IScalar.min .I128 at he
    scalar_tac
  obtain ⟨q, hq, hqval⟩ := checked (HNeg.hNeg.step i hmin)
  have qval : q.val = -(scale.val : Int) := by rw [hqval, hi, hval]
  change scale.val ≤ 38 at dom
  refine ⟨s, q, hs, hq, qval, ?_, ?_⟩
  · rw [qval]; omega
  · rw [qval]; omega

theorem divide_fixed_half_even_nonzero (c : Contracts) (a b : FixedExactDecimal)
    (scale : DecimalScale) (dom : InDomain (.HalfEven scale))
    (ha : exactValue a ≠ 0) (hb : exactValue b ≠ 0) :
    ∃ r, run a b (.HalfEven scale) = .ok r ∧
      roundedQuotient (.HalfEven scale) (exactValue a / exactValue b) r := by
  obtain ⟨d, hd, de, dl, dh⟩ := delta_checked a.exponent b.exponent
  obtain ⟨s, q, hs, hq, qe, ql, qh⟩ := checked_quantum_exponent c scale dom
  let neg := a.negative != b.negative
  let target := requiredValue (.HalfEven scale) (exactValue a / exactValue b)
  let absValue := scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) d.val false
  have ht : target = halfEvenMagnitude q.val neg absValue := by
    change requiredValue (.HalfEven scale) (exactValue a / exactValue b) = _
    rw [qe, half_even_matches_required, unsigned_ratio_relation a b d de]
  have round : RoundAt .HalfEven q.val neg absValue target := by
    rw [ht]
    exact half_even_roundAt q.val neg absValue
  obtain ⟨x, y, r, xRun, yRun, xZero, yZero, xPart, yPart, hrun, hpost⟩ :=
    rounded_dispatch c a b ha hb d q .HalfEven neg dl dh ql qh target round
  have rel := unsigned_ratio_relation a b d de
  rw [← rel, qe] at hpost
  refine ⟨r, ?_, hpost⟩
  simp only [run, withOperands, xRun, yRun, Std.bind_ok, wide.divide_fixed,
    xZero, yZero, xPart, yPart, Bool.false_eq_true, ite_false, Std.lift]
  simp only [Std.uncurry_apply_pair, hd, hs, hq, Std.bind_ok]
  simp only [roundedDispatch, Feelite.DivisionQuantumScalarWidth.selectWidth,
    Std.bind_assoc, neg,
    U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read,
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read,
    Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read] at hrun ⊢
  convert hrun using 1

end Feelite.DivisionProof
