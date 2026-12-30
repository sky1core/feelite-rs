import RoundedPowerExtractedSteps
import RoundedPowerWords

/-!
`quantizeModel`, the control flow of `rounded_power::Bound::quantize` written by hand, returns
the image that `RoundedPowerQuantize.quantized` decides.
With the premise of agreement, `Bound::quantize` returns that image.
-/

namespace Feelite.RoundedPowerExtracted

open Aeneas Aeneas.Std Result
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint)
open Feelite.RoundedPowerBracket (Endpoint width)
open Feelite.RoundedPowerQuantize (quantized bumped)
open Feelite.QuantumPrimitiveContracts (CarryMulAdd CombineAddPremise)

/-- The number written by decimal digits, least significant first. -/
def lsd : List U8 → ℕ
  | [] => 0
  | d :: rest => d.val + 10 * lsd rest

def step (acc : ℕ) (d : U8) : ℕ := acc * 10 + d.val

theorem foldl_reverse (l : List U8) (acc : ℕ) :
    l.reverse.foldl step acc = acc * 10 ^ l.length + lsd l := by
  induction l generalizing acc with
  | nil => simp [lsd]
  | cons d r ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, step, lsd, List.length_cons]
    ring

theorem le_foldl (l : List U8) (acc : ℕ) : acc ≤ l.foldl step acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons d r ih =>
    rw [List.foldl_cons]
    exact le_trans (by unfold step; omega) (ih (step acc d))

theorem lsd_split (l : List U8) (k : ℕ) :
    lsd l = lsd (l.take k) + 10 ^ k * lsd (l.drop k) := by
  induction l generalizing k with
  | nil => simp [lsd]
  | cons d r ih =>
    cases k with
    | zero => simp [lsd]
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, lsd]
      rw [ih k]
      ring

theorem lsd_lt (l : List U8) (h : ∀ d ∈ l, d.val < 10) : lsd l < 10 ^ l.length := by
  induction l with
  | nil => simp [lsd]
  | cons d r ih =>
    have tail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have head := h d List.mem_cons_self
    simp only [lsd, List.length_cons, pow_succ]
    omega

theorem lsd_take_lt (l : List U8) (k : ℕ) (h : ∀ d ∈ l, d.val < 10) :
    lsd (l.take k) < 10 ^ k :=
  lt_of_lt_of_le (lsd_lt _ fun d hd => h d (List.mem_of_mem_take hd))
    (Nat.pow_le_pow_right (by norm_num) (List.length_take_le k l))

theorem lsd_drop (l : List U8) (k : ℕ) (h : ∀ d ∈ l, d.val < 10) :
    lsd (l.drop k) = lsd l / 10 ^ k := by
  rw [lsd_split l k, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (lsd_take_lt l k h), Nat.zero_add]

theorem lsd_take (l : List U8) (k : ℕ) (h : ∀ d ∈ l, d.val < 10) :
    lsd (l.take k) = lsd l % 10 ^ k := by
  rw [lsd_split l k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lsd_take_lt l k h)]

theorem lsd_digit (l : List U8) (k : ℕ) (h : ∀ d ∈ l, d.val < 10) (hk : k < l.length) :
    l[k].val = lsd l / 10 ^ k % 10 := by
  rw [← lsd_drop l k h, List.drop_eq_getElem_cons hk]
  have := h l[k] (List.getElem_mem hk)
  simp only [lsd]
  omega

theorem any_nonzero (l : List U8) : (l.any fun d => d != 0#u8) = decide (lsd l ≠ 0) := by
  induction l with
  | nil => simp [lsd]
  | cons d r ih =>
    rw [List.any_cons, ih]
    by_cases hd : d = 0#u8
    · subst hd
      simp [lsd]
    · have : d.val ≠ 0 := fun hz => hd (UScalar.eq_of_val_eq hz)
      simp [lsd, hd, this]

theorem sum_lsd (l : List U8) :
    ∑ i ∈ Finset.range l.length, (if h : i < l.length then l[i].val else 0) * 10 ^ i = lsd l := by
  induction l with
  | nil => simp [lsd]
  | cons d r ih =>
    simp only [lsd, List.length_cons]
    rw [← ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.zero_lt_succ, _root_.dite_true, List.getElem_cons_zero, pow_zero, mul_one,
      Nat.add_lt_add_iff_right, List.getElem_cons_succ]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem value_lsd (s : Slice U8) : PowerPrefixMultiplySpec.value s = lsd s.val := by
  unfold PowerPrefixMultiplySpec.value PowerPrefixMultiplySpec.digit
  exact sum_lsd s.val

theorem digits_lt (s : Slice U8) (h : PowerPrefixMultiplySpec.Positive s) : ∀ d ∈ s.val, d.val < 10 := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have := h.2.1 i
  unfold PowerPrefixMultiplySpec.digit at this
  rwa [dite_eq_left hi] at this

theorem zero_limbs : limbs feelite_decnum.rounded_power.ZERO.val = 0 :=
  RoundedPowerWords.zero_value

theorem appendAll_spec (mul : CarryMulAdd) (l : List U8) : ∀ coeff : Uint256,
    l.foldl step (limbs coeff.val) < 2 ^ 256 →
    ∃ out, appendAll coeff l = .ok out ∧ limbs out.val = l.foldl step (limbs coeff.val) := by
  induction l with
  | nil =>
    intro coeff _
    exact ⟨coeff, rfl, rfl⟩
  | cons d r ih =>
    intro coeff h
    rw [List.foldl_cons] at h ⊢
    have fits : limbs coeff.val * 10 + d.val < 2 ^ 256 := lt_of_le_of_lt (le_foldl r _) h
    obtain ⟨next, run, val⟩ := RoundedPowerWords.append_bounded_spec mul coeff d fits
    have val' : limbs next.val = step (limbs coeff.val) d := val
    obtain ⟨out, run', outVal⟩ := ih next (by rw [val']; exact h)
    refine ⟨out, ?_, by rw [outVal, val']⟩
    rw [appendAll]
    simp only [run, Std.bind_ok]
    exact run'

theorem and_one64 (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  change (x.bv &&& (1 : BitVec 64)).toNat = x.bv.toNat % 2
  simp

theorem odd_flag64 (x : U64) : ((x &&& 1#u64) != 0#u64) = decide (x.val % 2 = 1) := by
  have low := and_one64 x
  have small : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases odd : x.val % 2 = 1
  · rw [decide_eq_true odd, bne_iff_ne]
    intro same
    have zero : (x &&& 1#u64).val = 0 := by rw [same]; rfl
    omega
  · rw [decide_eq_false odd, bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (low.trans (show x.val % 2 = 0 by omega))

theorem first_word_parity (c : Uint256) (h : 0 < c.val.length) :
    c.val[0].val % 2 = limbs c.val % 2 := by
  match hc : c.val, h with
  | w :: rest, _ =>
    simp only [List.getElem_cons_zero, limbs, List.foldr_cons]
    omega

theorem quantize_model (mul : CarryMulAdd)
    (add : CombineAddPremise feelite_decnum.radix_carry.combine_equal_width.byOp)
    (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    (b : Bound) (e : Endpoint) (s : ℕ) (quantum : I64) (limit : Uint256)
    (h : Denotes b e) (hs : s ≤ 38) (hq : quantum.val = -(s : ℤ))
    (hlimit : limbs limit.val = 10 ^ (38 + s)) (hx : |e.exponent| ≤ 2 ^ 100) :
    ∃ r, quantizeModel b quantum limit = .ok r ∧
      Image r (quantized s e.coefficient e.exponent) := by
  have hb := abs_le.mp hx
  have lo : I128.min = -2 ^ 127 := by scalar_tac
  have hi : I128.max = 2 ^ 127 - 1 := by scalar_tac
  have usize := usize_lt
  have lenMax : b.len.val ≤ Usize.max := by scalar_tac
  have wid := h.width_eq
  have hexp := h.exponent
  have hover := overflow_spec b (by rw [hexp]; exact hx)
  obtain ⟨digits, hprefix, hdv⟩ := prefix_spec b h.range.2
  have hact : (BoundIncrementSpec.active b.digits b.len.val).val = digits.val := by
    rw [hdv]
    simp only [BoundIncrementSpec.active, Slice.from_val]
  have hlt : ∀ d ∈ digits.val, d.val < 10 := by
    rw [← hact]
    exact digits_lt _ h.positive
  have hval : lsd digits.val = e.coefficient := by
    rw [← hact, ← value_lsd]
    exact h.coefficient
  have hlen : digits.val.length = b.len.val := by
    rw [hdv, List.length_take]
    exact Nat.min_eq_left h.range.2
  obtain ⟨_, chi⟩ := h.bounds
  have range := h.range
  unfold quantized
  rw [wid]
  by_cases over : 38 < b.exp.val + b.len.val
  · refine ⟨.Overflow, ?_, ?_⟩
    · simp only [quantizeModel, hover, Std.bind_ok, decide_eq_true over, ↓reduceIte]
    · rw [ite_eq_left (by rw [← hexp]; exact over)]
      trivial
  · rw [ite_eq_right (by rw [← hexp]; exact over)]
    have hcq : (IScalar.cast IScalarTy.I128 quantum).val = quantum.val := by
      rw [IScalar.cast_val_eq]
      change Int.bmod quantum.val (2 ^ 64) = _
      apply Int.bmod_eq_of_le_mul_two <;> omega
    obtain ⟨shift, hshift, hsv⟩ := checked (I128.sub_spec (x := b.exp)
      (y := IScalar.cast IScalarTy.I128 quantum) (by rw [hcq]; omega) (by rw [hcq]; omega))
    rw [hcq, hq, hexp] at hsv
    have zero128 : (0#i128).val = 0 := rfl
    by_cases nonneg : shift ≥ 0#i128
    · have hge : -(s : ℤ) ≤ e.exponent := by
        have := (IScalar.le_equiv _ _).mp nonneg
        rw [zero128, hsv] at this
        omega
      rw [ite_eq_left hge]
      have total : digits.val.reverse.foldl step (limbs feelite_decnum.rounded_power.ZERO.val) = e.coefficient := by
        rw [foldl_reverse, zero_limbs, hval]
        ring
      have small : e.coefficient < 2 ^ 256 :=
        calc e.coefficient < 10 ^ b.len.val := chi
          _ ≤ 10 ^ 76 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < 2 ^ 256 := by norm_num
      obtain ⟨coeff, hrun, hcv⟩ := appendAll_spec mul digits.val.reverse
        feelite_decnum.rounded_power.ZERO
        (by rw [total]; exact small)
      have hcx : (IScalar.cast IScalarTy.I64 b.exp).val = b.exp.val := by
        rw [IScalar.cast_val_eq]
        change Int.bmod b.exp.val (2 ^ 64) = _
        apply Int.bmod_eq_of_le_mul_two <;> omega
      refine ⟨.Value coeff (IScalar.cast IScalarTy.I64 b.exp), ?_, ?_⟩
      · simp only [quantizeModel, hover, Std.bind_ok, decide_eq_false over, Bool.false_eq_true,
          ↓reduceIte, hshift, hprefix, nonneg, hrun]
      · change limbs coeff.val = e.coefficient ∧
          (IScalar.cast IScalarTy.I64 b.exp).val = e.exponent
        exact ⟨by rw [hcv, total], by rw [hcx, hexp]⟩
    · have hlt0 : e.exponent < -(s : ℤ) := by
        have := mt (IScalar.le_equiv _ _).mpr nonneg
        rw [zero128, hsv] at this
        omega
      rw [ite_eq_right (by omega : ¬ -(s : ℤ) ≤ e.exponent)]
      have notMin : shift ≠ IScalar.min .I128 := by
        intro hm
        rw [hsv, IScalar.min_IScalarTy_I128_eq] at hm
        omega
      obtain ⟨dropped, negRun, hdrv⟩ := checked (IScalar.neg_step shift notMin)
      have hneg : (-. shift : Result I128) = .ok dropped := negRun
      rw [hsv] at hdrv
      have hlen128 : (UScalar.hcast IScalarTy.I128 b.len).val = b.len.val := by
        rw [UScalar.hcast_val_eq]
        change Int.bmod (b.len.val : Int) (2 ^ 128) = _
        apply Int.bmod_eq_of_le_mul_two <;> omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -(s : ℤ) - e.exponent :=
        ⟨(-(s : ℤ) - e.exponent).toNat, by omega⟩
      have hkt : (-(s : ℤ) - e.exponent).toNat = k := by omega
      rw [hkt]
      by_cases far : dropped > UScalar.hcast IScalarTy.I128 b.len
      · have hfar : b.len.val < k := by
          have := (IScalar.lt_equiv _ _).mp far
          rw [hlen128, hdrv] at this
          omega
        rw [ite_eq_left hfar]
        refine ⟨.Value feelite_decnum.rounded_power.ZERO quantum, ?_, ?_⟩
        · simp only [quantizeModel, hover, Std.bind_ok, decide_eq_false over,
            Bool.false_eq_true, ↓reduceIte, hshift, hprefix, nonneg, hneg, far]
        · change limbs feelite_decnum.rounded_power.ZERO.val = 0 ∧ quantum.val = -(s : ℤ)
          exact ⟨zero_limbs, hq⟩
      · have hnear : ¬ b.len.val < k := by
          intro hf
          apply far
          apply (IScalar.lt_equiv _ _).mpr
          rw [hlen128, hdrv]
          omega
        rw [ite_eq_right hnear]
        obtain ⟨cut, hcutdef⟩ : ∃ c, c = IScalar.hcast UScalarTy.Usize dropped := ⟨_, rfl⟩
        have hcut : cut.val = k := by
          rw [hcutdef, IScalar.hcast_val_eq, hdrv]
          have bound : (b.len.val : ℤ) < 2 ^ UScalarTy.Usize.numBits := by
            exact_mod_cast b.len.hBounds
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have keptVal : lsd (digits.val.drop cut.val) = e.coefficient / 10 ^ k := by
          rw [hcut, lsd_drop _ _ hlt, hval]
        have total : (digits.val.drop cut.val).reverse.foldl step (limbs feelite_decnum.rounded_power.ZERO.val) =
            e.coefficient / 10 ^ k := by
          rw [foldl_reverse, zero_limbs, keptVal]
          ring
        have ksmall : e.coefficient / 10 ^ k < 10 ^ (38 + s) := by
          apply Nat.div_lt_of_lt_mul
          calc e.coefficient < 10 ^ b.len.val := chi
            _ ≤ 10 ^ (k + (38 + s)) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 10 ^ k * 10 ^ (38 + s) := pow_add _ _ _
        have cap76 : 10 ^ (38 + s) ≤ 10 ^ 76 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have big : (10 : ℕ) ^ 76 + 1 < 2 ^ 256 := by norm_num
        obtain ⟨coeff, hrun, hcv⟩ := appendAll_spec mul (digits.val.drop cut.val).reverse
          feelite_decnum.rounded_power.ZERO
          (by rw [total]; omega)
        rw [total] at hcv
        have one : (1#usize).val = 1 := rfl
        obtain ⟨below, hbelow, hbv, _⟩ := checked (Usize.sub_spec (x := cut) (y := 1#usize)
          (by rw [one, hcut]; omega))
        rw [one, hcut] at hbv
        have hin : below.val < b.digits.val.length := by
          rw [hbv]
          omega
        obtain ⟨half, hhalf, hhv⟩ := checked (Slice.index_usize_spec b.digits below hin)
        have halfVal : half.val = e.coefficient / 10 ^ (k - 1) % 10 := by
          have inl : k - 1 < digits.val.length := by
            rw [hlen]
            omega
          have same : b.digits.val[below.val] = digits.val[k - 1] := by
            simp only [hdv, hbv, List.getElem_take]
          rw [hhv, same, lsd_digit _ _ hlt inl, hval]
        have clen : coeff.val.length = 4 := coeff.property
        obtain ⟨word, hword, hwv⟩ := checked (Array.index_usize_spec coeff 0#usize
          (by change (0#usize).val < coeff.val.length; rw [clen]; decide))
        have oddVal : ((word &&& 1#u64) != 0#u64) =
            decide (e.coefficient / 10 ^ k % 2 = 1) := by
          rw [odd_flag64, hwv, ← hcv]
          congr 2
          exact first_word_parity coeff (by rw [clen]; decide)
        have lowVal : ((digits.val.take below.val).any fun d => d != 0#u8) =
            decide (e.coefficient % 10 ^ (k - 1) ≠ 0) := by
          rw [any_nonzero, hbv, lsd_take _ _ hlt, hval]
        have five : (5#u8).val = 5 := rfl
        have atHalf : decide (half = 5#u8) = decide (e.coefficient / 10 ^ (k - 1) % 10 = 5) := by
          rw [← halfVal]
          apply decide_eq_decide.mpr
          constructor
          · intro eq
            rw [eq]
            rfl
          · intro eq
            exact UScalar.eq_of_val_eq (eq.trans five.symm)
        have aboveHalf : decide (half > 5#u8) =
            decide (5 < e.coefficient / 10 ^ (k - 1) % 10) := by
          rw [← halfVal]
          apply decide_eq_decide.mpr
          rw [gt_iff_lt, UScalar.lt_equiv, five]
        have bumpRun : feelite_decnum.round.half_even_increment
            (decide (half > 5#u8) || (decide (half = 5#u8) && !((word &&& 1#u64) != 0#u64) &&
              (digits.val.take below.val).any fun d => d != 0#u8))
            (decide (half = 5#u8)) ((word &&& 1#u64) != 0#u64) =
            .ok (decide ((5 < e.coefficient / 10 ^ (k - 1) % 10 ∨
              (e.coefficient / 10 ^ (k - 1) % 10 = 5 ∧ ¬ e.coefficient / 10 ^ k % 2 = 1 ∧
                e.coefficient % 10 ^ (k - 1) ≠ 0)) ∨
              (e.coefficient / 10 ^ (k - 1) % 10 = 5 ∧ e.coefficient / 10 ^ k % 2 = 1))) := by
          rw [oddVal, lowVal, atHalf, aboveHalf]
          unfold feelite_decnum.round.half_even_increment
          by_cases p1 : 5 < e.coefficient / 10 ^ (k - 1) % 10 <;>
            by_cases p2 : e.coefficient / 10 ^ (k - 1) % 10 = 5 <;>
            by_cases p3 : e.coefficient / 10 ^ k % 2 = 1 <;>
            by_cases p4 : e.coefficient % 10 ^ (k - 1) ≠ 0 <;>
            simp [p1, p2, p3, p4]
        unfold bumped
        by_cases bump : (5 < e.coefficient / 10 ^ (k - 1) % 10 ∨
              (e.coefficient / 10 ^ (k - 1) % 10 = 5 ∧ ¬ e.coefficient / 10 ^ k % 2 = 1 ∧
                e.coefficient % 10 ^ (k - 1) ≠ 0)) ∨
              (e.coefficient / 10 ^ (k - 1) % 10 = 5 ∧ e.coefficient / 10 ^ k % 2 = 1)
        · rw [ite_eq_left bump]
          obtain ⟨sum, fitsFlag, hadd, hsum⟩ := RoundedPowerWords.increment_spec add coeff
            (by change limbs coeff.val + 1 < 2 ^ 256; rw [hcv]; omega)
          have sumVal : limbs sum.val = e.coefficient / 10 ^ k + 1 := by
            rw [← hcv]
            exact hsum
          obtain ⟨order, hcmp, hord⟩ := RoundedPowerWords.cmp_mag_spec cmp sum limit
          have hord' : order.val < 0 ↔ e.coefficient / 10 ^ k + 1 < 10 ^ (38 + s) := by
            rw [← sumVal, ← hlimit]
            exact hord
          have zero8 : (0#i8).val = 0 := rfl
          by_cases large : order ≥ 0#i8
          · have big' : 10 ^ (38 + s) ≤ e.coefficient / 10 ^ k + 1 := by
              have := (IScalar.le_equiv _ _).mp large
              rw [zero8] at this
              by_contra hn
              have := hord'.mpr (by omega)
              omega
            rw [ite_eq_left big']
            refine ⟨.Overflow, ?_, trivial⟩
            simp only [quantizeModel, hover, Std.bind_ok, decide_eq_false over,
              Bool.false_eq_true, ↓reduceIte, hshift, hprefix, nonneg, hneg, far, ← hcutdef, hrun,
              hbelow, hhalf, hword, bumpRun, decide_eq_true bump, hadd, Std.uncurry_apply_pair,
              hcmp, large]
          · have small' : ¬ 10 ^ (38 + s) ≤ e.coefficient / 10 ^ k + 1 := by
              have := mt (IScalar.le_equiv _ _).mpr large
              rw [zero8] at this
              have := hord'.mp (by omega)
              omega
            rw [ite_eq_right small']
            refine ⟨.Value sum quantum, ?_, ?_⟩
            · simp only [quantizeModel, hover, Std.bind_ok, decide_eq_false over,
                Bool.false_eq_true, ↓reduceIte, hshift, hprefix, nonneg, hneg, far, ← hcutdef,
                hrun, hbelow, hhalf, hword, bumpRun, decide_eq_true bump, hadd,
                Std.uncurry_apply_pair, hcmp, large]
            · change limbs sum.val = e.coefficient / 10 ^ k + 1 ∧ quantum.val = -(s : ℤ)
              exact ⟨sumVal, hq⟩
        · rw [ite_eq_right bump]
          obtain ⟨order, hcmp, hord⟩ := RoundedPowerWords.cmp_mag_spec cmp coeff limit
          have hord' : order.val < 0 ↔ e.coefficient / 10 ^ k < 10 ^ (38 + s) := by
            rw [← hcv, ← hlimit]
            exact hord
          have zero8 : (0#i8).val = 0 := rfl
          have neg : ¬ order ≥ 0#i8 := by
            intro large
            have := (IScalar.le_equiv _ _).mp large
            rw [zero8] at this
            have := hord'.mpr ksmall
            omega
          rw [ite_eq_right (by omega : ¬ 10 ^ (38 + s) ≤ e.coefficient / 10 ^ k)]
          refine ⟨.Value coeff quantum, ?_, ?_⟩
          · simp only [quantizeModel, hover, Std.bind_ok, decide_eq_false over,
              Bool.false_eq_true, ↓reduceIte, hshift, hprefix, nonneg, hneg, far, ← hcutdef,
              hrun, hbelow, hhalf, hword, bumpRun, decide_eq_false bump, hcmp, neg]
          · change limbs coeff.val = e.coefficient / 10 ^ k ∧ quantum.val = -(s : ℤ)
            exact ⟨hcv, hq⟩

/-- `Bound::quantize` for the quantum `10^-s` and the limit `10^(38+s)`. -/
theorem quantize_contract (k : Contracts) (w : WordPremises) (b : Bound) (e : Endpoint) (s : ℕ)
    (quantum : I64) (limit : Uint256) (h : Denotes b e) (hs : s ≤ 38)
    (hq : quantum.val = -(s : ℤ)) (hlimit : limbs limit.val = 10 ^ (38 + s))
    (hx : |e.exponent| ≤ 2 ^ 100) :
    ∃ r, Bound.quantize b quantum limit = .ok r ∧
      Image r (quantized s e.coefficient e.exponent) := by
  obtain ⟨r, run, image⟩ :=
    quantize_model w.multiply w.add w.compare b e s quantum limit h hs hq hlimit hx
  exact ⟨r, k.quantize b e s quantum limit r h hs hq hlimit hx run, image⟩

#print axioms quantize_model

end Feelite.RoundedPowerExtracted
