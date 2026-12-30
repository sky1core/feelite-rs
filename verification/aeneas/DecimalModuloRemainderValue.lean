import DecimalModuloFinalStatementTypes

namespace Feelite.DecimalModuloProof
open DecimalModuloSpec

def signedCoefficient (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

def floorMagnitude (x y : Nat) (opposite : Bool) : Nat :=
  if opposite && x % y != 0 then y - x % y else x % y

theorem signed_emod (x y : Nat) (opposite : Bool) (hy : 0 < y) :
    signedCoefficient opposite x % (y : Int) = (floorMagnitude x y opposite : Int) := by
  cases opposite
  · simp [signedCoefficient, floorMagnitude]
  · have hm := Nat.mod_lt x hy
    rw [show signedCoefficient true x = -(x : Int) by rfl]
    change -(x : Int) % (y : Int) =
      ((if (true && x % y != 0) then y - x % y else x % y : Nat) : Int)
    have hmod : (x : Int) % (y : Int) = (x % y : Nat) := by omega
    have hd : ((y : Int) ∣ (x : Int)) ↔ x % y = 0 := by
      rw [Int.dvd_iff_emod_eq_zero, hmod]
      omega
    rw [Int.neg_emod, hmod]
    by_cases hz : x % y = 0
    · have hd' := hd.mpr hz
      simp [hd', hz]
    · have hd' : ¬(y : Int) ∣ (x : Int) := fun h => hz (hd.mp h)
      have hb : (x % y != 0) = true := by simpa only [bne_iff_ne] using hz
      simp only [hd', ↓reduceIte, hb, Bool.and_true, Int.natAbs_natCast]
      omega

theorem remainder_aligned (x y : Nat) (e : Int) (sa sb : Bool) (hy : 0 < y) :
    requiredRemainder (decimalValue (signedCoefficient sa x) e)
      (decimalValue (signedCoefficient sb y) e) =
      decimalValue (signedCoefficient sb (floorMagnitude x y (sa != sb))) e := by
  let t := (10 : ℚ) ^ e
  have ht : t ≠ 0 := zpow_ne_zero _ (by norm_num)
  let s : ℚ := if sb then -t else t
  have hs : s ≠ 0 := by dsimp [s]; split <;> simpa
  let n := signedCoefficient (sa != sb) x
  have ha : decimalValue (signedCoefficient sa x) e = (n : ℚ) * s := by
    cases sa <;> cases sb <;> simp [n, s, t, decimalValue, signedCoefficient]
  have hb : decimalValue (signedCoefficient sb y) e = (y : ℚ) * s := by
    cases sb <;> simp [s, t, decimalValue, signedCoefficient, mul_neg]
  have hc (z : Nat) : decimalValue (signedCoefficient sb z) e = (z : ℚ) * s := by
    cases sb <;> simp [s, t, decimalValue, signedCoefficient, mul_neg]
  rw [ha, hb, hc]
  unfold requiredRemainder quotientProduct floorQuotient
  rw [mul_div_mul_right _ _ hs]
  change (n : ℚ) * s - (y : ℚ) * s * (⌊(n : ℚ) / (y : ℚ)⌋ : ℚ) = _
  rw [Rat.floor_intCast_div_natCast]
  have hm := signed_emod x y (sa != sb) hy
  change n % (y : Int) = _ at hm
  rw [Int.emod_def] at hm
  have hmq := congrArg ((↑) : Int → ℚ) hm
  push_cast at hmq
  rw [← hmq]
  ring

theorem decimalValue_scale (x k : Nat) (e : Int) (neg : Bool) :
    decimalValue (signedCoefficient neg (x * 10 ^ k)) e =
      decimalValue (signedCoefficient neg x) (e + k) := by
  unfold decimalValue signedCoefficient
  rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
  cases neg <;> simp <;> ring

theorem decimalValue_signed_nonzero (x : Nat) (e : Int) (neg : Bool) (hx : x ≠ 0) :
    decimalValue (signedCoefficient neg x) e ≠ 0 := by
  unfold decimalValue
  refine mul_ne_zero ?_ (zpow_ne_zero _ (by norm_num))
  cases neg <;> simpa [signedCoefficient] using hx

theorem abs_decimalValue (c e : Int) :
    |decimalValue c e| = (c.natAbs : ℚ) * (10 : ℚ) ^ e := by
  rw [decimalValue, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) e)]
  norm_cast
  exact congrArg (fun z : Int => (z : ℚ) * (10 : ℚ) ^ e) (Int.natCast_natAbs c).symm

theorem wide_no_decimal_fit (x : Nat) (e : Int) (negative : Bool)
    (hwide : 2 ^ 256 ≤ x) (hn : x % 10 ≠ 0) :
    ¬ FitsCoefficient (decimalValue (signedCoefficient negative x) e) := by
  rintro ⟨c, f, hc, h⟩
  have heq := congrArg abs h
  rw [abs_decimalValue, abs_decimalValue] at heq
  have hx : (signedCoefficient negative x).natAbs = x := by cases negative <;> simp [signedCoefficient]
  rw [hx] at heq
  by_cases hf : f ≤ e
  · let k := (e - f).toNat
    have hk : e = f + k := by omega
    rw [show (10 : ℚ) ^ e = (10 : ℚ) ^ f * (10 : ℚ) ^ k by
      rw [hk, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast],
      ← mul_left_comm, mul_comm ((10 : ℚ) ^ f)] at heq
    have hm := mul_right_cancel₀ (zpow_ne_zero f (by norm_num : (10 : ℚ) ≠ 0)) heq
    have hi : c.natAbs = x * 10 ^ k := by exact_mod_cast hm
    have hle : x ≤ x * 10 ^ k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  · let k := (f - e).toNat
    have hk : f = e + k := by omega
    have hkpos : 0 < k := by omega
    rw [show (10 : ℚ) ^ f = (10 : ℚ) ^ e * (10 : ℚ) ^ k by
      rw [hk, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast],
      ← mul_left_comm, mul_comm ((10 : ℚ) ^ e) ((c.natAbs : ℚ) * (10 : ℚ) ^ k)] at heq
    have hm := mul_right_cancel₀ (zpow_ne_zero e (by norm_num : (10 : ℚ) ≠ 0)) heq
    have hi : c.natAbs * 10 ^ k = x := by exact_mod_cast hm
    rw [← hi, show (10 : Nat) ^ k = 10 * 10 ^ (k - 1) by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ'], ← Nat.mul_assoc, Nat.mul_comm c.natAbs 10, Nat.mul_assoc] at hn
    exact hn (Nat.mul_mod_right ..)

end Feelite.DecimalModuloProof
