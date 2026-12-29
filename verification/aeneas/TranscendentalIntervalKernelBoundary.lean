import TranscendentalIntervalKernelFinal
import SumDecimalAlignmentStep
import SignedSumAccumulatorLex
import DivisionWordOperations
import DivisionNumberMagnitude

/-!
Separation of the stored inputs from the overflow boundary of `decimal_exp`. An input near
the boundary `ln (10^38 - 10^-s / 2)` is a multiple of `10^-75`; for each scale the grid
point below the boundary and its successor are far enough from the boundary, which is
checked with the verified enclosure of `ln 10`.
-/

namespace Feelite.TranscendentalIntervalKernelBoundary

open DivisionCorePremises (wordsValue)
open TranscendentalIntervalKernelMath (U U_pos U_posR)
open TranscendentalIntervalKernelCore (mag exp_split)
open TranscendentalIntervalKernelFinal (limit Separated)
open feelite_decnum.fixed_exp_log (LN10 GRID)

/-- Value of the stored constant `LN10`: `ln 10` in units of `10^-100`, rounded down. -/
def Lc : ℕ := 23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983

theorem ln10_bracket : (Lc : ℝ) < Real.log 10 * U ∧ Real.log 10 * U < (Lc : ℝ) + 1 := by
  obtain ⟨_, _, _, i, _, hlo, hhi, hb, ha⟩ := LogSeriesBounds.grid_correct
  have hL : wordsValue LN10.val = Lc := by unfold Lc; decide +kernel
  have hU : wordsValue GRID.val = U := by unfold U; decide +kernel
  rw [hlo, hL, hU] at hb
  rw [hhi, hL, hU] at ha
  refine ⟨hb, ?_⟩
  push_cast at ha
  exact ha

/-- Largest multiple of `10^-75` below the overflow boundary of scale `s`. -/
def grid : ℕ → ℕ
  | 0 => 87498233533773735992683675278005839888836856567893373089266460236767759167739
  | 1 => 87498233533773735992683675278005839888841356567893373089266460236767759167739
  | 2 => 87498233533773735992683675278005839888841806567893373089266460236767759167739
  | 3 => 87498233533773735992683675278005839888841851567893373089266460236767759167739
  | 4 => 87498233533773735992683675278005839888841856067893373089266460236767759167739
  | 5 => 87498233533773735992683675278005839888841856517893373089266460236767759167739
  | 6 => 87498233533773735992683675278005839888841856562893373089266460236767759167739
  | 7 => 87498233533773735992683675278005839888841856567393373089266460236767759167739
  | 8 => 87498233533773735992683675278005839888841856567843373089266460236767759167739
  | 9 => 87498233533773735992683675278005839888841856567888373089266460236767759167739
  | 10 => 87498233533773735992683675278005839888841856567892873089266460236767759167739
  | 11 => 87498233533773735992683675278005839888841856567893323089266460236767759167739
  | 12 => 87498233533773735992683675278005839888841856567893368089266460236767759167739
  | 13 => 87498233533773735992683675278005839888841856567893372589266460236767759167739
  | 14 => 87498233533773735992683675278005839888841856567893373039266460236767759167739
  | 15 => 87498233533773735992683675278005839888841856567893373084266460236767759167739
  | 16 => 87498233533773735992683675278005839888841856567893373088766460236767759167739
  | 17 => 87498233533773735992683675278005839888841856567893373089216460236767759167739
  | 18 => 87498233533773735992683675278005839888841856567893373089261460236767759167739
  | 19 => 87498233533773735992683675278005839888841856567893373089265960236767759167739
  | 20 => 87498233533773735992683675278005839888841856567893373089266410236767759167739
  | 21 => 87498233533773735992683675278005839888841856567893373089266455236767759167739
  | 22 => 87498233533773735992683675278005839888841856567893373089266459736767759167739
  | 23 => 87498233533773735992683675278005839888841856567893373089266460186767759167739
  | 24 => 87498233533773735992683675278005839888841856567893373089266460231767759167739
  | 25 => 87498233533773735992683675278005839888841856567893373089266460236267759167739
  | 26 => 87498233533773735992683675278005839888841856567893373089266460236717759167739
  | 27 => 87498233533773735992683675278005839888841856567893373089266460236762759167739
  | 28 => 87498233533773735992683675278005839888841856567893373089266460236767259167739
  | 29 => 87498233533773735992683675278005839888841856567893373089266460236767709167739
  | 30 => 87498233533773735992683675278005839888841856567893373089266460236767754167739
  | 31 => 87498233533773735992683675278005839888841856567893373089266460236767758667739
  | 32 => 87498233533773735992683675278005839888841856567893373089266460236767759117739
  | 33 => 87498233533773735992683675278005839888841856567893373089266460236767759162739
  | 34 => 87498233533773735992683675278005839888841856567893373089266460236767759167239
  | 35 => 87498233533773735992683675278005839888841856567893373089266460236767759167689
  | 36 => 87498233533773735992683675278005839888841856567893373089266460236767759167734
  | 37 => 87498233533773735992683675278005839888841856567893373089266460236767759167738
  | 38 => 87498233533773735992683675278005839888841856567893373089266460236767759167739
  | _ => 0

/-- The two rational inequalities that place the boundary strictly between `g` and `g + 1`
with the margin of the kernel's enclosure. -/
def Cert (s g : ℕ) : Prop :=
  U ≤ (38 * Lc - g * 10 ^ 25) * (2 * 10 ^ (38 + s) - 1) ∧
  2 * 10 ^ (38 + s) * (38 * (Lc + 1) + 6914) ≤ 2 * 10 ^ (38 + s) * ((g + 1) * 10 ^ 25) + U ∧
  12 * 10 ^ 75 ≤ g

instance (s g : ℕ) : Decidable (Cert s g) := by unfold Cert; infer_instance

theorem grid_cert : ∀ s, s ≤ 38 → Cert s (grid s) := by decide +kernel

theorem U_split : (U : ℝ) = 10 ^ 25 * 10 ^ 75 := by unfold U; push_cast; norm_num

theorem below {s g : ℕ} (h : U ≤ (38 * Lc - g * 10 ^ 25) * (2 * 10 ^ (38 + s) - 1)) {x : ℝ}
    (hx : x ≤ (g : ℝ) / 10 ^ 75) : Real.exp x * 10 ^ s < limit s := by
  obtain ⟨hlb, _⟩ := ln10_bracket
  have hUp := U_pos
  have hU : (0 : ℝ) < (U : ℝ) := U_posR
  have hTpos : 0 < 38 * Lc - g * 10 ^ 25 := by
    rcases Nat.eq_zero_or_pos (38 * Lc - g * 10 ^ 25) with h0 | h0
    · rw [h0, Nat.zero_mul] at h; omega
    · exact h0
  have hD : 1 ≤ 2 * 10 ^ (38 + s) := by
    have : 0 < 10 ^ (38 + s) := by positivity
    omega
  have hTcast : ((38 * Lc - g * 10 ^ 25 : ℕ) : ℝ) = 38 * (Lc : ℝ) - g * 10 ^ 25 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hDcast : ((2 * 10 ^ (38 + s) - 1 : ℕ) : ℝ) = 2 * (10 : ℝ) ^ (38 + s) - 1 := by
    rw [Nat.cast_sub hD]; push_cast; ring
  set T : ℝ := 38 * (Lc : ℝ) - g * 10 ^ 25 with hT
  have hR : (U : ℝ) ≤ T * (2 * (10 : ℝ) ^ (38 + s) - 1) := by
    rw [← hTcast, ← hDcast]; exact_mod_cast h
  have hT0 : 0 < T := by rw [← hTcast]; exact_mod_cast hTpos
  have hsplit : Real.exp x = Real.exp (x - (38 : ℕ) * Real.log 10) * 10 ^ 38 := exp_split x 38
  set y := x - (38 : ℕ) * Real.log 10 with hy
  have h1 : x * U ≤ g * 10 ^ 25 := by
    have h75 : x * 10 ^ 75 ≤ g := by rwa [le_div_iff₀ (by positivity)] at hx
    rw [U_split]
    nlinarith [mul_le_mul_of_nonneg_left h75 (by positivity : (0 : ℝ) ≤ 10 ^ 25)]
  have hyU : y * U < -T := by
    rw [hy, hT]; push_cast; nlinarith
  have hylt : y < -T / U := by rw [lt_div_iff₀ hU]; exact hyU
  have hexp : Real.exp y < Real.exp (-T / U) := Real.exp_lt_exp.mpr hylt
  have hquot : 0 < T / U := div_pos hT0 hU
  have hinv : Real.exp (-T / U) * (T / U + 1) ≤ 1 := by
    have e : Real.exp (-T / U) = (Real.exp (T / U))⁻¹ := by rw [neg_div, Real.exp_neg]
    rw [e, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (T / U)]
  have hkey : Real.exp y * (T + U) < U := by
    have hlt : Real.exp y * (T / U + 1) < 1 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hexp (by linarith)) hinv
    have e : Real.exp y * (T + U) = Real.exp y * (T / U + 1) * U := by field_simp
    rw [e]
    nlinarith
  unfold limit
  rw [hsplit]
  have hN : (10 : ℝ) ^ (38 + s) = 10 ^ 38 * 10 ^ s := pow_add _ _ _
  set N : ℝ := (10 : ℝ) ^ (38 + s) with hNdef
  have hNpos : 0 < N := by positivity
  have e2 : Real.exp y * 10 ^ 38 * 10 ^ s = Real.exp y * N := by rw [hN]; ring
  rw [e2]
  have hTU : 0 < T + U := by linarith
  have h3 : Real.exp y * N * (T + U) < (N - 1 / 2) * (T + U) := by
    nlinarith [mul_lt_mul_of_pos_left hkey hNpos]
  exact lt_of_mul_lt_mul_right h3 hTU.le

theorem above {s g : ℕ}
    (h : 2 * 10 ^ (38 + s) * (38 * (Lc + 1) + 6914) ≤ 2 * 10 ^ (38 + s) * ((g + 1) * 10 ^ 25) + U)
    (hs : s ≤ 38) {x : ℝ} (hx : ((g : ℝ) + 1) / 10 ^ 75 ≤ x) :
    limit s + 69138 / 10 ^ (63 - s) < Real.exp x * 10 ^ s := by
  obtain ⟨_, hub⟩ := ln10_bracket
  have hU : (0 : ℝ) < (U : ℝ) := U_posR
  have hsplit : Real.exp x = Real.exp (x - (38 : ℕ) * Real.log 10) * 10 ^ 38 := exp_split x 38
  set y := x - (38 : ℕ) * Real.log 10 with hy
  have hN : (10 : ℝ) ^ (38 + s) = 10 ^ 38 * 10 ^ s := pow_add _ _ _
  have hR : 2 * (10 : ℝ) ^ (38 + s) * (38 * ((Lc : ℝ) + 1) + 6914) ≤
      2 * (10 : ℝ) ^ (38 + s) * (((g : ℝ) + 1) * 10 ^ 25) + U := by exact_mod_cast h
  have hten : (10 : ℝ) ^ (38 + s) * 10 ^ (63 - s) = 10 * U := by
    rw [← pow_add, show 38 + s + (63 - s) = 101 by omega]
    unfold U; push_cast; norm_num
  set N : ℝ := (10 : ℝ) ^ (38 + s) with hNdef
  have hNpos : 0 < N := by positivity
  have hPpos : (0 : ℝ) < (10 : ℝ) ^ (63 - s) := by positivity
  have hη : (69138 : ℝ) / 10 ^ (63 - s) * (10 * U) = 69138 * N := by
    rw [← hten]; field_simp
  set η : ℝ := (69138 : ℝ) / 10 ^ (63 - s) with hηdef
  have h1 : ((g : ℝ) + 1) * 10 ^ 25 ≤ x * U := by
    have h75 : (g : ℝ) + 1 ≤ x * 10 ^ 75 := by rwa [div_le_iff₀ (by positivity)] at hx
    rw [U_split]
    nlinarith [mul_le_mul_of_nonneg_left h75 (by positivity : (0 : ℝ) ≤ 10 ^ 25)]
  have hyU : ((g : ℝ) + 1) * 10 ^ 25 - 38 * ((Lc : ℝ) + 1) < y * U := by
    rw [hy]; push_cast; nlinarith
  have hexp : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have hA : N * (((g : ℝ) + 1) * 10 ^ 25 - 38 * ((Lc : ℝ) + 1)) < N * (y * U) :=
    mul_lt_mul_of_pos_left hyU hNpos
  have hB : (y + 1) * (N * U) ≤ Real.exp y * (N * U) :=
    mul_le_mul_of_nonneg_right hexp (by positivity)
  have e2 : Real.exp x * 10 ^ s = Real.exp y * N := by rw [hsplit, hN]; ring
  rw [e2]
  unfold limit
  have hfinal : ((10 : ℝ) ^ (38 + s) - 1 / 2 + η) * U < Real.exp y * N * U := by
    rw [← hNdef]
    nlinarith
  exact lt_of_mul_lt_mul_right hfinal hU.le

theorem on_grid {c : ℕ} {e : ℤ} (g : ℕ) (hc : c < 2 ^ 256) (hg : 12 * 10 ^ 75 ≤ g) :
    mag c e ≤ (g : ℝ) / 10 ^ 75 ∨ ((g : ℝ) + 1) / 10 ^ 75 ≤ mag c e := by
  by_cases he : -75 ≤ e
  · have hn : mag c e * 10 ^ 75 = ((c * 10 ^ (75 + e).toNat : ℕ) : ℝ) := by
      have h : ((75 + e).toNat : ℤ) = 75 + e := Int.toNat_of_nonneg (by omega)
      unfold mag
      push_cast
      rw [← zpow_natCast (10 : ℝ) (75 + e).toNat, h, mul_assoc, ← zpow_natCast (10 : ℝ) 75,
        ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
      congr 2
      push_cast
      ring
    rcases Nat.lt_or_ge g (c * 10 ^ (75 + e).toNat) with h | h
    · right
      rw [div_le_iff₀ (by positivity), hn]
      exact_mod_cast h
    · left
      rw [le_div_iff₀ (by positivity), hn]
      exact_mod_cast h
  · left
    have hpow : (2 ^ 256 : ℕ) ≤ 12 * 10 ^ 76 := by decide +kernel
    have hcN : c ≤ 12 * 10 ^ 76 := (Nat.lt_of_lt_of_le hc hpow).le
    have hcR : (c : ℝ) ≤ 12 * 10 ^ 76 := by
      have := Nat.cast_le (α := ℝ).mpr hcN
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    have h1 : (10 : ℝ) ^ e ≤ 10 ^ (-76 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : mag c e ≤ 12 * 10 ^ 76 * 10 ^ (-76 : ℤ) := by
      unfold mag
      exact mul_le_mul hcR h1 (by positivity) (by positivity)
    have h3 : (12 : ℝ) * 10 ^ 76 * 10 ^ (-76 : ℤ) = 12 := by
      rw [mul_assoc, ← zpow_natCast (10 : ℝ) 76, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
      norm_num
    have hgR : (12 : ℝ) * 10 ^ 75 ≤ g := by exact_mod_cast hg
    rw [le_div_iff₀ (by positivity)]
    calc mag c e * 10 ^ 75 ≤ 12 * 10 ^ 75 :=
          mul_le_mul_of_nonneg_right (h2.trans h3.le) (by positivity)
      _ ≤ g := hgR

theorem separated : Separated := by
  intro c e s hc hs hle
  obtain ⟨ha, hb, hg⟩ := grid_cert s hs
  rcases on_grid (e := e) (grid s) hc hg with h | h
  · exact below ha h
  · exact absurd hle (not_le.mpr (above hb hs h))

#print axioms separated

end Feelite.TranscendentalIntervalKernelBoundary

namespace Feelite.TranscendentalIntervalGuard

open Aeneas Aeneas.Std Result ControlFlow
open feelite_decnum
open DivisionSpec (FixedExactDecimal coefficientValue decimalValue)
open DivisionCorePremises (wordsValue radix capacity coefficientValue_lt)
open DivisionProof (checked coefficient_words slice_array_val uint256_slice_length is_zero_correct)
open TranscendentalIntervalKernelSpec (MulAdd)
open private chunk_value small_power10_correct from SumDecimalAlignmentStep
open private extractedIterCmp extractedRPosition extractedMapOr from DivisionCorePremises
open private readWide readNarrow narrowScale from DivisionNumberMagnitude

def CompareFour (f : Slice U64 → Slice U64 → Result Ordering) : Prop :=
  ∀ a b : Slice U64, a.val.length = 4 → b.val.length = 4 →
    f a b = .ok (compare (wordsValue a.val) (wordsValue b.val))

theorem compareFour_of_comparison (comparison : SignedSumAccumulatorSpec.Comparison) :
    CompareFour (payload.compare_equal_width core.cmp.OrdU64) := by
  intro a b ha hb
  have widths : a.val.length = b.val.length := ha.trans hb.symm
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  change extractedIterCmp ⟨⟨a, 0⟩⟩ ⟨⟨b, 0⟩⟩ = _
  rw [comparison.iterCmp ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl widths, SignedSumAccumulator.lexical _ _ widths]

private def ScalePost (target : Nat) (r : Usize × U64 × Slice U64) : Prop :=
  if r.2.1 = 0#u64 then r.2.2.val.length = 4 ∧ wordsValue r.2.2.val = target
  else capacity ≤ target

private theorem scale_words_full
    (mul : MulAdd core.num.U64.carrying_mul_add)
    (first : FirstMutEmpty core.slice.Slice.first_mut)
    (words : Slice U64) (hlen : words.val.length = 4) (places : U64) :
    decimal_limb.scale_words_loop words 4#usize places
      ⦃ ScalePost (wordsValue words.val * 10 ^ places.val) ⦄ := by
  let target := wordsValue words.val * 10 ^ places.val
  let inv (st : Slice U64 × Usize × U64) : Prop :=
    st.1.val.length = 4 ∧ st.2.1 = 4#usize ∧ wordsValue st.1.val * 10 ^ st.2.2.val = target
  unfold decimal_limb.scale_words_loop
  apply loop.spec_decr_nat (fun st : Slice U64 × Usize × U64 => st.2.2.val) inv (ScalePost target)
  · rintro ⟨s, u, d⟩ ⟨hs, hu, hv⟩
    change u = 4#usize at hu
    subst u
    change s.val.length = 4 at hs
    change wordsValue s.val * 10 ^ d.val = target at hv
    by_cases hd : d = 0#u64
    · subst d
      simp only [decimal_limb.scale_words_loop.body, bne_self_eq_false, Bool.false_eq_true,
        ite_false, WP.spec_ok, ScalePost, ite_true]
      exact ⟨hs, by simpa only [show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one] using hv⟩
    let k := UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
      (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))
    have hk : k.val = min d.val 19 := chunk_value d
    have hdpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd ((UScalar.eq_equiv ..).2 h))
    have hkpos : 0 < k.val := by rw [hk]; omega
    have hkd : k.val ≤ d.val := hk.trans_le (Nat.min_le_left _ _)
    have hsplitBound : 4#usize ≤ s.length := by change 4 ≤ s.val.length; omega
    obtain ⟨⟨⟨pre, tail⟩, back⟩, hsplit, hpre, htail, htake, hdrop, hback⟩ :=
      checked (core.slice.Slice.split_at_mut.spec s 4#usize hsplitBound)
    have hpre' : pre = s := by
      apply Slice.ext
      change pre.val = s.val.take 4 at htake
      simpa only [← hs, List.take_length] using htake
    subst pre
    have hempty : tail.val = [] := by
      change tail.val = s.val.drop 4 at hdrop
      simpa only [← hs, List.drop_length] using hdrop
    obtain ⟨factor, hfactor, hfactorVal⟩ :=
      small_power10_correct k (hk.trans_le (Nat.min_le_right _ _))
    obtain ⟨carry, out, hmul, hout, hprod⟩ :=
      DivisionProof.multiply_add_correct mul s factor 0#u64
    have hproduct : wordsValue out.val + carry.val * capacity = wordsValue s.val * 10 ^ k.val := by
      simpa only [hs, hfactorVal, show radix ^ 4 = capacity by decide,
        show (0#u64).val = 0 from rfl, Nat.add_zero] using hprod
    dsimp only [k] at hfactor
    change decimal_limb.scale_words_loop.body s 4#usize d ⦃ _ ⦄
    simp only [decimal_limb.scale_words_loop.body, bne_iff_ne, ite_eq_left hd, Std.lift,
      Std.bind_ok, hsplit, hfactor]
    dsimp! only
    rw [hmul, Std.bind_ok]
    dsimp! only
    by_cases hc : carry = 0#u64
    · have hrest : (core.convert.num.FromU64U32.from k).val ≤ d.val := by
        rwa [core.convert.num.FromU64U32.from_val_eq]
      obtain ⟨r, hsub, hr, _⟩ := checked
        (U64.sub_spec (x := d) (y := core.convert.num.FromU64U32.from k) hrest)
      change r.val = d.val - (core.convert.num.FromU64U32.from k).val at hr
      rw [core.convert.num.FromU64U32.from_val_eq] at hr
      have hout4 : out.length = (4#usize).val := hout.trans hs
      obtain ⟨hjoined, _⟩ := hback out tail hout4 htail
      have hbackVal : (back (out, tail)).val = out.val := by simpa only [hempty, List.append_nil] using hjoined
      have hscaled : wordsValue out.val = wordsValue s.val * 10 ^ k.val := by
        simpa only [hc, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] using hproduct
      dsimp only [k] at hsub
      simp only [ite_eq_right (not_not_intro hc), hsub, Std.bind_ok, WP.spec_ok]
      refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
      · change (back (out, tail)).val.length = 4
        rw [hbackVal, hout, hs]
      · change wordsValue (back (out, tail)).val * 10 ^ r.val = target
        rw [hbackVal, hscaled, Nat.mul_assoc, ← Nat.pow_add, show k.val + r.val = d.val by omega, hv]
      · omega
    · obtain ⟨put, hfirst⟩ := first tail hempty
      rw [ite_eq_left hc, hfirst, Std.bind_ok]
      change (.ok (done (4#usize, carry, back (out, put none))) :
        Result (ControlFlow (Slice U64 × Usize × U64) (Usize × U64 × Slice U64))) ⦃ _ ⦄
      rw [WP.spec_ok]
      change ScalePost target (4#usize, carry, back (out, put none))
      unfold ScalePost
      rw [ite_eq_right hc]
      have hcarry : 1 ≤ carry.val :=
        Nat.pos_of_ne_zero (fun h => hc ((UScalar.eq_equiv ..).2 h))
      have hcap : capacity ≤ wordsValue s.val * 10 ^ k.val := by
        rw [← hproduct]
        have h := Nat.mul_le_mul_right capacity hcarry
        rw [Nat.one_mul] at h
        omega
      rw [← hv]
      exact hcap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hkd))
  · exact ⟨hlen, rfl, rfl⟩

private theorem scale_correct
    (mul : MulAdd core.num.U64.carrying_mul_add)
    (first : FirstMutEmpty core.slice.Slice.first_mut) (a : Uint256) (d : U64)
    (ha : coefficientValue a ≠ 0) :
    let scaled := coefficientValue a * 10 ^ d.val
    ∃ b fits, decimal_limb.Uint256.scale a d = .ok (b, fits) ∧
      (fits = true → coefficientValue b = scaled) ∧ (fits = false → capacity ≤ scaled) := by
  dsimp only
  unfold decimal_limb.Uint256.scale
  simp only [is_zero_correct, decide_eq_false ha, Std.bind_ok, Bool.false_eq_true, ite_false]
  by_cases hd : d = 0#u64
  · subst d
    exact ⟨a, true, by simp, by simp, by simp⟩
  rw [ite_eq_right hd]
  by_cases hbig : d > decimal_limb.MAX_POWER10_SHIFT
  · rw [ite_eq_left hbig]
    refine ⟨_, false, rfl, by simp, fun _ => ?_⟩
    have h78 : 78 ≤ d.val := by
      rw [decimal_limb.MAX_POWER10_SHIFT] at hbig
      change 77 < d.val at hbig
      omega
    calc
      capacity ≤ (10 : Nat) ^ 78 := by decide +kernel
      _ ≤ 10 ^ d.val := Nat.pow_le_pow_right (by decide) h78
      _ ≤ coefficientValue a * 10 ^ d.val := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (10 ^ d.val) (Nat.pos_of_ne_zero ha)
  rw [ite_eq_right hbig]
  obtain ⟨⟨used, carry, out⟩, hrun, hpost⟩ :=
    checked (scale_words_full mul first a.to_slice (uint256_slice_length a) d)
  have hscale : decimal_limb.scale_words a.to_slice 4#usize d = .ok ((used, carry), out) := by
    rw [decimal_limb.scale_words, hrun, Std.bind_ok]
    rfl
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change ∃ b fits, Std.bind (decimal_limb.scale_words a.to_slice 4#usize d) (fun p =>
    if p.1.2 = 0#u64 then .ok (Array.from_slice a p.2, true)
    else .ok (Array.repeat 4#usize 0#u64, false)) = .ok (b, fits) ∧ _
  rw [hscale, Std.bind_ok]
  dsimp only [Prod.fst, Prod.snd]
  unfold ScalePost at hpost
  dsimp only at hpost
  rw [slice_array_val, ← coefficient_words] at hpost
  by_cases hc : carry = 0#u64
  · rw [ite_eq_left hc] at hpost
    rw [ite_eq_left hc]
    refine ⟨_, true, rfl, fun _ => ?_, by simp⟩
    rw [coefficient_words, Array.from_slice_val _ _ hpost.1]
    exact hpost.2
  · rw [ite_eq_right hc] at hpost
    rw [ite_eq_right hc]
    exact ⟨_, false, rfl, by simp, fun _ => hpost⟩

private def orderCode : Ordering → I8
  | .lt => (-1)#i8
  | .eq => 0#i8
  | .gt => 1#i8

private theorem cmp_mag (cmp : CompareFour (payload.compare_equal_width core.cmp.OrdU64))
    (a b : Uint256) :
    Uint256.cmp_mag a b = .ok (orderCode (compare (coefficientValue a) (coefficientValue b))) := by
  have compareWidth : payload.compare_equal_width core.cmp.OrdU64 a.to_slice b.to_slice =
      .ok (compare (coefficientValue a) (coefficientValue b)) := by
    simpa only [slice_array_val, ← coefficient_words] using
      cmp _ _ (uint256_slice_length a) (uint256_slice_length b)
  simp only [Uint256.cmp_mag, Std.lift, Std.bind_ok, compareWidth]
  cases compare (coefficientValue a) (coefficientValue b) <;> rfl

private theorem le_decimal_nonneg (a : Nat) (e : Int) (he : 0 ≤ e) (ha : a ≠ 0) :
    (100 : ℚ) ≤ decimalValue a e ↔ 100 ≤ a * 10 ^ e.toNat := by
  have hp : (10 : ℚ) ^ e = ((10 ^ e.toNat : Nat) : ℚ) := by
    conv_lhs => rw [← Int.toNat_of_nonneg he, zpow_natCast]
    norm_cast
  have hn : (a : Int) ≠ 0 := by exact_mod_cast ha
  rw [decimalValue, ite_eq_right hn, hp, Int.cast_natCast, ← Nat.cast_mul]
  exact_mod_cast (Iff.rfl : 100 ≤ a * 10 ^ e.toNat ↔ 100 ≤ a * 10 ^ e.toNat)

private theorem le_decimal_neg (a : Nat) (e : Int) (he : e ≤ 0) (ha : a ≠ 0) :
    (100 : ℚ) ≤ decimalValue a e ↔ 100 * 10 ^ (-e).toNat ≤ a := by
  have hp : (10 : ℚ) ^ (-e) = ((10 ^ (-e).toNat : Nat) : ℚ) := by
    conv_lhs => rw [← Int.toNat_of_nonneg (neg_nonneg.mpr he), zpow_natCast]
    norm_cast
  have hn : (a : Int) ≠ 0 := by exact_mod_cast ha
  have hpos : (0 : ℚ) < ((10 ^ (-e).toNat : Nat) : ℚ) := by positivity
  have hinv : (10 : ℚ) ^ e = (((10 ^ (-e).toNat : Nat) : ℚ))⁻¹ := by
    rw [← hp, zpow_neg, inv_inv]
  rw [decimalValue, ite_eq_right hn, Int.cast_natCast, hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact_mod_cast (Iff.rfl : 100 * 10 ^ (-e).toNat ≤ a ↔ 100 * 10 ^ (-e).toNat ≤ a)

private theorem magnitude_order
    (mul : MulAdd core.num.U64.carrying_mul_add)
    (cmp : CompareFour (payload.compare_equal_width core.cmp.OrdU64))
    (first : FirstMutEmpty core.slice.Slice.first_mut)
    (a b : Slice U64) (gap : U64)
    (pa : 0 < a.val.length) (pb : 0 < b.val.length)
    (wa : a.val.length ≤ 4) (wb : b.val.length ≤ 4)
    (nz : wordsValue a.val ≠ 0) :
    ∃ r, fixed_compare.magnitude_order a gap b = .ok r ∧
      r.val = Int.sign ((wordsValue a.val * 10 ^ gap.val : Nat) - (wordsValue b.val : Int)) := by
  have wide :
      ∃ r, fixed_compare.scaled_wide_order a gap b = .ok r ∧
        r.val = Int.sign ((wordsValue a.val * 10 ^ gap.val : Nat) - (wordsValue b.val : Int)) := by
    obtain ⟨a', ra, va⟩ := readWide a wa
    change coefficientValue a' = wordsValue a.val at va
    obtain ⟨scaled, fits, rs, vs, overflow⟩ := scale_correct mul first a' gap (va ▸ nz)
    unfold fixed_compare.scaled_wide_order
    simp only [ra, rs, Std.bind_ok, Std.uncurry_apply_pair]
    cases fits
    · have bound := IteratorOrder.wordsValue_lt b.val
      change wordsValue b.val < radix ^ b.val.length at bound
      have small : wordsValue b.val < capacity :=
        bound.trans_le (Nat.pow_le_pow_right (by decide) wb)
      have large := overflow rfl
      rw [va] at large
      refine ⟨1#i8, rfl, ?_⟩
      exact (Int.sign_eq_one_of_pos (by omega)).symm
    · obtain ⟨b', rb, vb⟩ := readWide b wb
      change coefficientValue b' = wordsValue b.val at vb
      have run := cmp_mag cmp scaled b'
      have sign (l r : Nat) :
          (orderCode (compare l r)).val = Int.sign ((l : Int) - r) := by
        cases h : compare l r with
        | lt =>
          have := Nat.compare_eq_lt.mp h
          exact (Int.sign_eq_neg_one_of_neg (by omega)).symm
        | eq => simp [Nat.compare_eq_eq.mp h, orderCode]
        | gt =>
          have := Nat.compare_eq_gt.mp h
          exact (Int.sign_eq_one_of_pos (by omega)).symm
      simp only [ite_true, rb, Std.bind_ok, run]
      exact ⟨_, rfl, by rw [sign, vs rfl, va, vb]⟩
  unfold fixed_compare.magnitude_order
  by_cases ha : Slice.len a ≤ 2#usize
  · rw [ite_eq_left ha]
    by_cases hb : Slice.len b ≤ 2#usize
    · rw [ite_eq_left hb]
      have ha' : a.val.length ≤ 2 := by scalar_tac
      have hb' : b.val.length ≤ 2 := by scalar_tac
      obtain ⟨x, rx, vx⟩ := readNarrow a pa ha'
      obtain ⟨y, ry, vy⟩ := readNarrow b pb hb'
      change x.val = wordsValue a.val at vx
      change y.val = wordsValue b.val at vy
      simp only [rx, ry, Std.bind_ok]
      simpa only [vx, vy] using narrowScale mul x gap y
    · rw [ite_eq_right hb]
      exact wide
  · rw [ite_eq_right ha]
    exact wide

private theorem operand
    (search : ∀ it : DivisionCorePremises.WordIter, it.i = 0 → it.slice.val.length = 4 →
      ∀ i rest, DivisionCorePremises.rPositionModel it = .ok (i, rest) →
        ∃ o, extractedRPosition it = .ok (i, o))
    (a : Uint256) (e : I64) (nz : coefficientValue a ≠ 0) :
    ∃ words : Slice U64, fixed_exact.normalized.ExactDecimalRef.from_wide a e false =
      .ok ⟨words, e, false⟩ ∧ 0 < words.val.length ∧ words.val.length ≤ 4 ∧
        wordsValue words.val = coefficientValue a := by
  let s := a.to_slice
  have width : s.val.length = 4 := uint256_slice_length a
  obtain ⟨u, run, trim⟩ := DivisionProof.search_used_by extractedMapOr
    ⟨rfl, fun _ _ => rfl⟩ s.val s rfl width.le
  have used : payload.integer_words s = .ok u := by
    unfold payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    change Std.bind (extractedRPosition ⟨s, 0⟩) _ = _
    rw [DivisionProof.search_bind (search ⟨s, 0⟩ rfl width) _ (fun _ _ _ => rfl)]
    exact run
  obtain ⟨words, read, range, _⟩ :=
    checked (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ s trim.1)
  have value : wordsValue words.val = coefficientValue a := by
    rw [range, List.slice_zero_j, trim.value, slice_array_val, ← coefficient_words]
  have positive : 0 < words.val.length := Nat.pos_of_ne_zero (fun h => by
    have nil := List.length_eq_zero_iff.mp h
    rw [nil] at value
    exact nz value.symm)
  have bound : words.val.length ≤ 4 := by
    rw [range, List.slice_zero_j, List.length_take, width]
    exact Nat.min_le_right _ _
  refine ⟨words, ?_, positive, bound, value⟩
  unfold fixed_exact.normalized.ExactDecimalRef.from_wide fixed_exact.normalized.ExactDecimalRef.from_words
  dsimp only [s] at used read
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
    (Array.to_slice a) ⟨u⟩ = .ok words at read
  simp only [Std.lift, Std.bind_ok, used, read]

theorem guardOfReading
    (mul : MulAdd core.num.U64.carrying_mul_add)
    (cmp : CompareFour (payload.compare_equal_width core.cmp.OrdU64))
    (first : FirstMutEmpty core.slice.Slice.first_mut)
    (absDiff : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
      z.val = (x.val - y.val).natAbs)
    (search : ∀ it : DivisionCorePremises.WordIter, it.i = 0 → it.slice.val.length = 4 →
      ∀ i rest, DivisionCorePremises.rPositionModel it = .ok (i, rest) →
        ∃ o, extractedRPosition it = .ok (i, o))
    (x : FixedExactDecimal) (hx : coefficientValue x.coefficient ≠ 0) :
    ∃ r, fixed_compare.fixed_parts_order (x.coefficient, x.exponent, false)
        (Array.make 4#usize [100#u64, 0#u64, 0#u64, 0#u64], 0#i64, false) = .ok r ∧
      (0 ≤ r.val ↔ (100 : ℚ) ≤ decimalValue (coefficientValue x.coefficient) x.exponent.val) := by
  let hundred : Uint256 := Array.make 4#usize [100#u64, 0#u64, 0#u64, 0#u64]
  have hv : coefficientValue hundred = 100 := rfl
  obtain ⟨a, ra, pa, wa, va⟩ := operand search x.coefficient x.exponent hx
  obtain ⟨b, rb, pb, wb, vb⟩ := operand search hundred 0#i64 (by rw [hv]; decide)
  have run := DivisionNumberMagnitude.comparison_plan_order absDiff (fun s : Slice U64 => wordsValue s.val)
    fixed_compare.magnitude_order a b x.exponent 0#i64 false false (by
      intro na nb hi lo order gap
      rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact magnitude_order mul cmp first _ _ gap pa pb wa wb na
      · exact magnitude_order mul cmp first _ _ gap pb pa wb wa nb)
  have empty (s : Slice U64) (pos : 0 < s.val.length) :
      core.slice.Slice.is_empty s = .ok false := by
    unfold core.slice.Slice.is_empty
    have nz : s.val ≠ [] := fun h => by simp [h] at pos
    simp [nz]
  have na : wordsValue a.val ≠ 0 := va ▸ hx
  have nb : wordsValue b.val ≠ 0 := by rw [vb, hv]; decide
  simp only [na, nb, decide_false] at run
  obtain ⟨out, success, sign⟩ := run
  refine ⟨out, ?_, ?_⟩
  · change fixed_compare.fixed_parts_order (x.coefficient, x.exponent, false)
      (hundred, 0#i64, false) = .ok out
    simp only [fixed_compare.fixed_parts_order, Std.uncurry_apply_pair, ra, rb, Std.bind_ok,
      fixed_compare.exact_decimal_order, fixed_exact.normalized.ExactDecimalRef.parts,
      empty _ pa, empty _ pb]
    exact success
  rw [sign, va, vb, hv]
  simp only [DivisionNumberMagnitude.comparisonSign, DivisionNumberMagnitude.signedMagnitude, Bool.false_eq_true,
    ite_false, show (0#i64).val = 0 from rfl]
  by_cases h : 0 ≤ x.exponent.val
  · rw [min_eq_right h, sub_zero, sub_self, Int.toNat_zero, pow_zero, Nat.mul_one,
      le_decimal_nonneg _ _ h hx]
    constructor <;> intro bound
    · by_contra lt
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at bound
      omega
    · rcases lt_or_eq_of_le bound with lt | eq
      · rw [Int.sign_eq_one_of_pos (by omega)]
        decide
      · rw [← eq]
        simp
  · have he : x.exponent.val ≤ 0 := by omega
    rw [min_eq_left he, sub_self, Int.toNat_zero, pow_zero, Nat.mul_one, zero_sub,
      le_decimal_neg _ _ he hx]
    constructor <;> intro bound
    · by_contra lt
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at bound
      omega
    · rcases lt_or_eq_of_le bound with lt | eq
      · rw [Int.sign_eq_one_of_pos (by omega)]
        decide
      · rw [eq]
        simp

theorem guard_of_contracts (first : FirstMutEmpty core.slice.Slice.first_mut) :
    TranscendentalIntervalKernelSpec.GuardStatement := by
  intro c absDiff
  exact guardOfReading c.1.carryingMulAdd (DivisionProof.compare_correct c) first absDiff
    (fun it start width => c.1.rPosition it start (.inl width))

end Feelite.TranscendentalIntervalGuard
