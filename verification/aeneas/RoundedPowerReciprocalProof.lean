import RoundedPowerQuantizeProof

/-!
`reciprocalModel`, the control flow of `rounded_power::reciprocal_endpoint` written by hand,
returns the image that `RoundedPowerReciprocal.reciprocated` decides and a remainder buffer of
the same length. With the premise of agreement, `reciprocal_endpoint` returns that image.
-/

namespace Feelite.RoundedPowerExtracted

open Aeneas Aeneas.Std Result ControlFlow
open PowerStage.feelite_decnum
open PowerStage.feelite_decnum.rounded_power (Bound RoundedEndpoint)
open Feelite.RoundedPowerBracket (Endpoint width)
open Feelite.RoundedPowerReciprocal (reciprocated quotientUnits)

/-- Every element is a decimal digit. -/
def Decimal (l : List U8) : Prop := ∀ d ∈ l, d.val < 10

theorem lsd_set (l : List U8) (i : ℕ) (h : i < l.length) (x : U8) :
    (lsd (l.set i x) : ℤ) = lsd l + 10 ^ i * ((x.val : ℤ) - l[i].val) := by
  induction l generalizing i with
  | nil => simp at h
  | cons d r ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, lsd, List.getElem_cons_zero]
      push_cast
      ring
    | succ i =>
      simp only [List.set_cons_succ, lsd, List.getElem_cons_succ]
      have := ih i (by simpa using h)
      push_cast
      rw [this]
      ring

theorem decimal_set {l : List U8} (hl : Decimal l) {x : U8} (hx : x.val < 10) (i : ℕ) :
    Decimal (l.set i x) := by
  intro d hd
  rcases List.mem_or_eq_of_mem_set hd with h | h
  · exact hl d h
  · rw [h]
    exact hx

theorem foldl_lt (x y : List U8) (hlen : x.length = y.length) (hx : Decimal x) :
    ∀ a b : ℕ, a < b → x.foldl step a < y.foldl step b := by
  induction x generalizing y with
  | nil =>
    intro a b h
    have : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst this
    exact h
  | cons dx xs ih =>
    intro a b h
    cases y with
    | nil => simp at hlen
    | cons dy ys =>
      rw [List.foldl_cons, List.foldl_cons]
      have small := hx dx List.mem_cons_self
      apply ih ys (by simpa using hlen) (fun d hd => hx d (List.mem_cons_of_mem _ hd))
      unfold step
      omega

theorem lex_foldl (x y : List U8) (hlen : x.length = y.length) (hx : Decimal x)
    (hy : Decimal y) (a : ℕ) :
    List.compareLex (fun p q => compare p.val q.val) x y =
      compare (x.foldl step a) (y.foldl step a) := by
  induction x generalizing y a with
  | nil =>
    have : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst this
    rw [List.compareLex_nil_nil]
    simp
  | cons dx xs ih =>
    cases y with
    | nil => simp at hlen
    | cons dy ys =>
      have hl : xs.length = ys.length := by simpa using hlen
      have hxs : Decimal xs := fun d hd => hx d (List.mem_cons_of_mem _ hd)
      have hys : Decimal ys := fun d hd => hy d (List.mem_cons_of_mem _ hd)
      rw [List.compareLex_cons_cons, List.foldl_cons, List.foldl_cons]
      cases top : compare dx.val dy.val with
      | lt =>
        have lt := Nat.compare_eq_lt.mp top
        exact (Nat.compare_eq_lt.mpr (foldl_lt xs ys hl hxs _ _ (by unfold step; omega))).symm
      | gt =>
        have gt := Nat.compare_eq_gt.mp top
        exact (Nat.compare_eq_gt.mpr (foldl_lt ys xs hl.symm hys _ _ (by unfold step; omega))).symm
      | eq =>
        have eq := Nat.compare_eq_eq.mp top
        change List.compareLex _ xs ys = _
        rw [ih ys hl hxs hys (step a dx)]
        unfold step
        rw [eq]

theorem decimal_reverse {l : List U8} (h : Decimal l) : Decimal l.reverse :=
  fun d hd => h d (List.mem_reverse.mp hd)

theorem lex_digits (a b : List U8) (hlen : a.length = b.length) (ha : Decimal a)
    (hb : Decimal b) :
    List.compareLex (fun p q => compare p.val q.val) a.reverse b.reverse =
      compare (lsd a) (lsd b) := by
  have h := lex_foldl a.reverse b.reverse (by simpa using hlen) (decimal_reverse ha)
    (decimal_reverse hb) 0
  rw [foldl_reverse, foldl_reverse, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add] at h
  exact h

theorem compare_digits (c : CoreOrder) (a b : Slice U8) (hlen : a.val.length = b.val.length)
    (ha : Decimal a.val) (hb : Decimal b.val) :
    feelite_decnum.payload.compare_equal_width core.cmp.OrdU8 a b =
      .ok (compare (lsd a.val) (lsd b.val)) := by
  unfold feelite_decnum.payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  rw [← lex_digits a.val b.val hlen ha hb]
  exact c.cmp a b hlen

theorem decimal_take {l : List U8} (h : Decimal l) (n : ℕ) : Decimal (l.take n) :=
  fun d hd => h d (List.mem_of_mem_take hd)

/-- `residue_order` compares the numbers that the digits write. -/
theorem residue_order_spec (c : CoreOrder) (value denominator : Slice U8)
    (hlen : value.val.length = denominator.val.length + 1) (hv : Decimal value.val)
    (hd : Decimal denominator.val) :
    feelite_decnum.rounded_power.residue_order value denominator =
      .ok (compare (lsd value.val) (lsd denominator.val)) := by
  have inside : denominator.len.val < value.val.length := by
    rw [Slice.len_val]
    change denominator.val.length < _
    omega
  have widthVal : denominator.len.val = denominator.val.length := by
    rw [Slice.len_val]
  obtain ⟨top, topRun, topVal⟩ := checked (Slice.index_usize_spec value denominator.len inside)
  have split := lsd_split value.val denominator.val.length
  have dropTop : value.val.drop denominator.val.length = [top] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega), topVal]
    simp only [widthVal]
  rw [dropTop] at split
  have small := lsd_lt denominator.val hd
  unfold feelite_decnum.rounded_power.residue_order
  simp only [topRun, Std.bind_ok, Std.lift, core.cmp.impls.OrdU8.cmp]
  refine (c.thenWith (F := feelite_decnum.rounded_power.residue_order.closure) _ _ _).trans ?_
  by_cases zero : top.val = 0
  · have eq : compare top.val (0#u8).val = Ordering.eq := Nat.compare_eq_eq.mpr zero
    rw [ite_eq_left eq]
    obtain ⟨low, lowRun, lowVal, lowLen⟩ := checked
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨denominator.len⟩ value
        (by change denominator.len.val ≤ value.val.length; omega))
    have lowList : low.val = value.val.take denominator.val.length := by
      simpa only [List.slice_zero_j, widthVal] using lowVal
    change Std.bind
      (core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := denominator.len } value)
      (fun s2 => feelite_decnum.payload.compare_equal_width core.cmp.OrdU8 s2 denominator) = _
    rw [lowRun, Std.bind_ok]
    rw [compare_digits c low denominator (by rw [lowList, List.length_take]; omega)
      (by rw [lowList]; exact decimal_take hv _) hd, lowList]
    simp only [lsd, zero] at split
    rw [split]
    simp
  · have gt : compare top.val (0#u8).val = Ordering.gt :=
      Nat.compare_eq_gt.mpr (Nat.pos_of_ne_zero zero)
    rw [ite_eq_right (by rw [gt]; decide), gt]
    have big : lsd denominator.val < lsd value.val := by
      rw [split]
      simp only [lsd]
      have : 10 ^ denominator.val.length ≤ 10 ^ denominator.val.length * (top.val + 10 * 0) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [Nat.compare_eq_gt.mpr big]

theorem hcast_digit (x : U8) (h : x.val < 10) : (UScalar.hcast IScalarTy.I8 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  change Int.bmod (x.val : Int) (2 ^ 8) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem subtract_digits_spec (ys : List U8) : ∀ (i : Usize) (value : Slice U8) (borrow : I8),
    Decimal value.val → Decimal ys → i.val + ys.length < value.val.length →
    (borrow.val = 0 ∨ borrow.val = 1) →
    ∃ out last, subtractDigits ys i value borrow = .ok (out, last) ∧
      out.val.length = value.val.length ∧ Decimal out.val ∧ (last.val = 0 ∨ last.val = 1) ∧
      (∀ j, i.val + ys.length ≤ j → out.val[j]? = value.val[j]?) ∧
      (lsd out.val : ℤ) = lsd value.val - 10 ^ i.val * (lsd ys + borrow.val) +
        10 ^ (i.val + ys.length) * last.val := by
  induction ys with
  | nil =>
    intro i value borrow hv _ _ hb
    refine ⟨value, borrow, rfl, rfl, hv, hb, fun _ _ => rfl, ?_⟩
    simp only [lsd, List.length_nil, Nat.add_zero]
    push_cast
    ring
  | cons y rest ih =>
    intro i value borrow hv hy hlen hb
    have ylt := hy y List.mem_cons_self
    have hrest : Decimal rest := fun d hd => hy d (List.mem_cons_of_mem _ hd)
    simp only [List.length_cons] at hlen
    have inside : i.val < value.val.length := by omega
    obtain ⟨x, xRun, xVal⟩ := checked (Slice.index_usize_spec value i inside)
    have xlt : x.val < 10 := by
      rw [xVal]
      exact hv _ (List.getElem_mem inside)
    have x8 := hcast_digit x xlt
    have y8 := hcast_digit y ylt
    have lo : I8.min = -128 := I8.min_eq
    have hi : I8.max = 127 := I8.max_eq
    obtain ⟨d, dRun, dVal⟩ := checked (I8.sub_spec (x := UScalar.hcast .I8 x)
      (y := UScalar.hcast .I8 y) (by rw [x8, y8]; omega) (by rw [x8, y8]; omega))
    rw [x8, y8] at dVal
    obtain ⟨v, vRun, vVal⟩ := checked (I8.sub_spec (x := d) (y := borrow)
      (by rw [dVal]; omega) (by rw [dVal]; omega))
    rw [dVal] at vVal
    obtain ⟨next, hnext⟩ : ∃ n, n = core.convert.num.FromI8Bool.from (decide (v < 0#i8)) :=
      ⟨_, rfl⟩
    have zero8 : (0#i8).val = 0 := rfl
    have nextVal : next.val = if v.val < 0 then 1 else 0 := by
      rw [hnext]
      by_cases neg : v < 0#i8
      · have : v.val < 0 := by
          have := (IScalar.lt_equiv _ _).mp neg
          rwa [zero8] at this
        rw [decide_eq_true neg, ite_eq_left this]
        rfl
      · have : ¬ v.val < 0 := fun h => neg ((IScalar.lt_equiv _ _).mpr (by rw [zero8]; exact h))
        rw [decide_eq_false neg, ite_eq_right this]
        rfl
    have nb : next.val = 0 ∨ next.val = 1 := by
      rw [nextVal]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have ten10 : (10#i8).val = 10 := rfl
    obtain ⟨ten, tenRun, tenVal⟩ := checked (I8.mul_spec (x := 10#i8) (y := next)
      (by rw [ten10]; omega) (by rw [ten10]; omega))
    rw [ten10] at tenVal
    obtain ⟨w, wRun, wVal⟩ := checked (I8.add_spec (x := v) (y := ten)
      (by rw [tenVal]; omega) (by rw [tenVal]; omega))
    rw [tenVal] at wVal
    have wRange : 0 ≤ w.val ∧ w.val < 10 := by
      rw [wVal, nextVal]
      split_ifs <;> omega
    have digitVal : ((IScalar.hcast UScalarTy.U8 w).val : ℤ) = w.val := by
      rw [IScalar.hcast_val_eq]
      change (((w.val % 2 ^ 8).toNat : ℕ) : ℤ) = _
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_of_nonneg wRange.1
    obtain ⟨value1, updRun, updVal⟩ := checked
      (Slice.update_spec value i (IScalar.hcast .U8 w) inside)
    have list1 : value1.val = value.val.set i.val (IScalar.hcast .U8 w) := by
      rw [updVal, Slice.set_val_eq]
    have one : (1#usize).val = 1 := rfl
    have cap : value.val.length ≤ Usize.max := by scalar_tac
    obtain ⟨i1, iRun, iVal⟩ := checked (Usize.add_spec (x := i) (y := 1#usize)
      (by rw [one]; omega))
    rw [one] at iVal
    obtain ⟨out, last, run, outLen, outDec, lastB, keep, outVal⟩ := ih i1 value1 next
      (by rw [list1]; exact decimal_set hv (by omega) _) hrest
      (by rw [list1, List.length_set, iVal]; omega) nb
    refine ⟨out, last, ?_, ?_, outDec, lastB, ?_, ?_⟩
    · simp only [subtractDigits, xRun, Std.bind_ok, dRun, vRun, ← hnext, tenRun, wRun, updRun,
        iRun, run]
    · rw [outLen, list1, List.length_set]
    · intro j hj
      simp only [List.length_cons] at hj
      rw [keep j (by rw [iVal]; omega), list1, List.getElem?_set_ne (by omega)]
    · rw [outVal, list1, lsd_set _ _ inside, iVal, digitVal, ← xVal, wVal, vVal]
      simp only [lsd, List.length_cons]
      push_cast
      ring

/-- `subtractResidue` leaves the difference of the two numbers in the digits of the value. -/
theorem subtract_residue_spec (value denominator : Slice U8)
    (hlen : value.val.length = denominator.val.length + 1) (hv : Decimal value.val)
    (hd : Decimal denominator.val) (hge : lsd denominator.val ≤ lsd value.val) :
    ∃ out, subtractResidue value denominator = .ok out ∧
      out.val.length = value.val.length ∧ Decimal out.val ∧
      lsd out.val + lsd denominator.val = lsd value.val := by
  have zero : (0#usize).val = 0 := rfl
  have zero8 : (0#i8).val = 0 := rfl
  obtain ⟨mid, last, run, midLen, midDec, lastB, _, midVal⟩ :=
    subtract_digits_spec denominator.val 0#usize value 0#i8 hv hd (by rw [zero]; omega)
      (Or.inl rfl)
  rw [zero, zero8] at midVal
  have widthVal : denominator.len.val = denominator.val.length := by
    rw [Slice.len_val]
  have inside : denominator.len.val < mid.val.length := by omega
  obtain ⟨top, topRun, topVal⟩ := checked (Slice.index_usize_spec mid denominator.len inside)
  have split := lsd_split mid.val denominator.val.length
  have dropTop : mid.val.drop denominator.val.length = [top] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega), topVal]
    simp only [widthVal]
  have single : lsd [top] = top.val := by simp [lsd]
  rw [dropTop, single] at split
  have low := lsd_take_lt mid.val denominator.val.length midDec
  have topLt : top.val < 10 := by
    rw [topVal]
    exact midDec _ (List.getElem_mem inside)
  have lastNat : (IScalar.hcast UScalarTy.U8 last).val = last.val.toNat := by
    rw [IScalar.hcast_val_eq]
    change (last.val % 2 ^ 8).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have borrowLe : last.val.toNat ≤ top.val := by
    rcases lastB with h | h
    · rw [h]
      exact Nat.zero_le _
    · rw [h]
      by_contra none
      have topZero : top.val = 0 := by
        have : ¬ 1 ≤ top.val := none
        omega
      rw [topZero, Nat.mul_zero, Nat.add_zero] at split
      rw [h] at midVal
      simp only [Nat.zero_add, pow_zero, one_mul, add_zero, mul_one] at midVal
      have : (lsd mid.val : ℤ) < 10 ^ denominator.val.length := by
        rw [split]
        exact_mod_cast low
      have : (lsd denominator.val : ℤ) ≤ lsd value.val := by exact_mod_cast hge
      omega
  obtain ⟨top1, subRun, subVal, _⟩ := checked (U8.sub_spec (x := top)
    (y := IScalar.hcast .U8 last) (by rw [lastNat]; exact borrowLe))
  rw [lastNat] at subVal
  obtain ⟨out, updRun, updVal⟩ := checked (Slice.update_spec mid denominator.len top1 inside)
  have outList : out.val = mid.val.set denominator.len.val top1 := by
    rw [updVal, Slice.set_val_eq]
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · simp only [subtractResidue, run, Std.bind_ok, Std.uncurry_apply_pair, topRun, subRun,
      updRun]
  · rw [outList, List.length_set, midLen]
  · rw [outList]
    exact decimal_set midDec (by omega) _
  · have whole : (lsd out.val : ℤ) + lsd denominator.val = lsd value.val := by
      rw [outList, lsd_set _ _ inside, ← topVal, subVal, midVal, widthVal]
      simp only [Nat.zero_add, pow_zero, one_mul, add_zero]
      have cast : ((top.val - last.val.toNat : ℕ) : ℤ) = top.val - last.val := by
        rw [Nat.cast_sub borrowLe, Int.toNat_of_nonneg (by omega)]
      rw [cast]
      ring
    exact_mod_cast whole

theorem residue_digit_spec (c : CoreOrder) (denominator remainder : Slice U8)
    (hlen : remainder.val.length = denominator.val.length + 1) (hr : Decimal remainder.val)
    (hd : Decimal denominator.val) (pos : 0 < lsd denominator.val)
    (small : lsd remainder.val < 10 * lsd denominator.val) :
    ∃ out digit, residueDigit denominator remainder = .ok (out, digit) ∧
      out.val.length = remainder.val.length ∧ Decimal out.val ∧
      lsd out.val = lsd remainder.val % lsd denominator.val ∧
      digit.val = lsd remainder.val / lsd denominator.val := by
  have run : residueDigit denominator remainder ⦃ fun r : Slice U8 × U8 =>
      r.1.val.length = remainder.val.length ∧ Decimal r.1.val ∧
      lsd r.1.val + r.2.val * lsd denominator.val = lsd remainder.val ∧
      lsd r.1.val < lsd denominator.val ⦄ := by
    unfold residueDigit
    apply loop.spec_decr_nat (fun st : Slice U8 × U8 => lsd st.1.val)
      (fun st : Slice U8 × U8 => st.1.val.length = remainder.val.length ∧ Decimal st.1.val ∧
        lsd st.1.val + st.2.val * lsd denominator.val = lsd remainder.val)
    · rintro ⟨rem, digit⟩ ⟨len, dec, total⟩
      simp only at len dec total
      unfold residueDigitBody
      simp only [residue_order_spec c rem denominator (by omega) dec hd, Std.bind_ok, c.isLt]
      by_cases below : lsd rem.val < lsd denominator.val
      · rw [Nat.compare_eq_lt.mpr below]
        simp only [decide_true, ↓reduceIte]
        apply (WP.spec_ok _).2
        exact ⟨len, dec, total, below⟩
      · have notLt : compare (lsd rem.val) (lsd denominator.val) ≠ Ordering.lt :=
          fun h => below (Nat.compare_eq_lt.mp h)
        simp only [decide_eq_false notLt, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rem1, subRun, len1, dec1, val1⟩ :=
          subtract_residue_spec rem denominator (by omega) dec hd (by omega)
        have bound : digit.val * lsd denominator.val < 10 * lsd denominator.val := by omega
        have digitLt : digit.val < 10 := Nat.lt_of_mul_lt_mul_right bound
        have max : U8.max = 255 := U8.max_eq
        have one : (1#u8).val = 1 := rfl
        obtain ⟨digit1, addRun, addVal⟩ := checked (U8.add_spec (x := digit) (y := 1#u8)
          (by rw [one]; omega))
        rw [one] at addVal
        simp only [subRun, Std.bind_ok, addRun]
        apply (WP.spec_ok _).2
        refine ⟨⟨by rw [len1]; exact len, dec1, ?_⟩, ?_⟩
        · show lsd rem1.val + digit1.val * lsd denominator.val = lsd remainder.val
          rw [addVal, Nat.add_mul, Nat.one_mul]
          omega
        · show lsd rem1.val < lsd rem.val
          omega
    · exact ⟨rfl, hr, by simp⟩
  obtain ⟨⟨out, digit⟩, hrun, len, dec, total, below⟩ := checked run
  simp only at len dec total below
  refine ⟨out, digit, hrun, len, dec, ?_, ?_⟩
  · rw [← total, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt below]
  · rw [← total, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt below, Nat.zero_add]

/-- The numerator that `j` iterations have fed: the digit one and then zeros. -/
def fedNumber (j : ℕ) : ℕ := if j = 0 then 0 else 10 ^ (j - 1)

theorem fedNumber_succ (j : ℕ) :
    fedNumber (j + 1) = 10 * fedNumber j + if j = 0 then 1 else 0 := by
  unfold fedNumber
  cases j with
  | zero => simp
  | succ k => simp [pow_succ, Nat.mul_comm]

theorem fedNumber_mono (a m : ℕ) : fedNumber a ≤ fedNumber (a + m) := by
  unfold fedNumber
  cases a with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem feed_div (N D b : ℕ) (pos : 0 < D) :
    (10 * N + b) / D = 10 * (N / D) + (10 * (N % D) + b) / D ∧
      (10 * N + b) % D = (10 * (N % D) + b) % D := by
  have split := Nat.div_add_mod N D
  have e : 10 * N + b = (10 * (N % D) + b) + D * (10 * (N / D)) := by linarith
  rw [e, Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl⟩

theorem shift_in (l : List U8) (n : ℕ) (h : l.length = n + 1) (x : U8) :
    (l.take 1 ++ l.take n ++ l.drop (1 + n)).set 0 x = x :: l.take n := by
  cases l with
  | nil => simp at h
  | cons a t =>
    have drop : List.drop (1 + n) (a :: t) = [] := List.drop_eq_nil_of_le (by omega)
    rw [drop, List.append_nil]
    rfl

theorem divide_digits_spec (c : CoreOrder) (mul : Feelite.QuantumPrimitiveContracts.CarryMulAdd)
    (denominator : Slice U8) (digits : Usize)
    (hdig : digits.val = denominator.val.length + 1) (hd : Decimal denominator.val)
    (pos : 0 < lsd denominator.val) :
    ∀ (n j : ℕ) (remainder : Slice U8) (q : Uint256),
      remainder.val.length = denominator.val.length + 1 → Decimal remainder.val →
      lsd remainder.val = fedNumber j % lsd denominator.val →
      limbs q.val = fedNumber j / lsd denominator.val →
      fedNumber (j + n) ≤ lsd denominator.val * 10 ^ 76 →
      ∃ out q1, divideDigits denominator digits n j remainder q = .ok (out, q1) ∧
        out.val.length = remainder.val.length ∧ Decimal out.val ∧
        lsd out.val = fedNumber (j + n) % lsd denominator.val ∧
        limbs q1.val = fedNumber (j + n) / lsd denominator.val := by
  intro n
  induction n with
  | zero =>
    intro j remainder q _ hr hrem hq _
    exact ⟨remainder, q, rfl, rfl, hr, hrem, hq⟩
  | succ n ih =>
    intro j remainder q hlen hr hrem hq hbound
    have one : (1#usize).val = 1 := rfl
    have zero : (0#usize).val = 0 := rfl
    obtain ⟨width, widthRun, widthVal, _⟩ := checked (Usize.sub_spec (x := digits)
      (y := 1#usize) (by rw [one, hdig]; omega))
    rw [one, hdig, Nat.add_sub_cancel] at widthVal
    obtain ⟨shifted, shiftRun, shiftVal⟩ := c.copy remainder width 1#usize
      (by rw [one, widthVal]; omega)
    rw [one, widthVal] at shiftVal
    obtain ⟨bit, hbit⟩ : ∃ x, x = core.convert.num.FromU8Bool.from (decide (j = 0)) := ⟨_, rfl⟩
    have bitVal : bit.val = if j = 0 then 1 else 0 := by
      rw [hbit]
      by_cases first : j = 0
      · rw [decide_eq_true first, ite_eq_left first]
        rfl
      · rw [decide_eq_false first, ite_eq_right first]
        rfl
    have bitLe : bit.val ≤ 1 := by
      rw [bitVal]
      split_ifs <;> omega
    have shiftLen : shifted.val.length = denominator.val.length + 1 := by
      rw [shiftVal]
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    obtain ⟨fed, fedRun, fedVal⟩ := checked (Slice.update_spec shifted 0#usize bit
      (by rw [zero]; change 0 < shifted.val.length; omega))
    have fedList : fed.val = bit :: remainder.val.take denominator.val.length := by
      rw [fedVal, Slice.set_val_eq, shiftVal, zero]
      exact shift_in remainder.val _ hlen bit
    have denSmall := lsd_lt denominator.val hd
    have remSmall : lsd remainder.val < lsd denominator.val := by
      rw [hrem]
      exact Nat.mod_lt _ pos
    have lowSame : lsd (remainder.val.take denominator.val.length) = lsd remainder.val := by
      rw [lsd_take _ _ hr, Nat.mod_eq_of_lt (by omega)]
    have fedLsd : lsd fed.val = bit.val + 10 * lsd remainder.val := by
      rw [fedList]
      simp only [lsd, lowSame]
    have fedDec : Decimal fed.val := by
      rw [fedList]
      intro d hd'
      rcases List.mem_cons.mp hd' with h | h
      · rw [h]
        omega
      · exact hr d (List.mem_of_mem_take h)
    have fedLen : fed.val.length = denominator.val.length + 1 := by
      rw [fedList, List.length_cons, List.length_take]
      omega
    obtain ⟨reduced, digit, redRun, redLen, redDec, redVal, digitVal⟩ :=
      residue_digit_spec c denominator fed fedLen fedDec hd pos (by rw [fedLsd]; omega)
    have next := fedNumber_succ j
    rw [← bitVal] at next
    have feed := feed_div (fedNumber j) (lsd denominator.val) bit.val pos
    rw [← next, ← hrem, ← hq] at feed
    have fedSame : lsd fed.val = 10 * lsd remainder.val + bit.val := by
      rw [fedLsd, Nat.add_comm]
    rw [← fedSame, ← redVal, ← digitVal] at feed
    have reach : j + 1 + n = j + (n + 1) := by omega
    have quotient : fedNumber (j + 1) / lsd denominator.val ≤ 10 ^ 76 := by
      have mono := fedNumber_mono (j + 1) n
      rw [reach] at mono
      calc fedNumber (j + 1) / lsd denominator.val
          ≤ (lsd denominator.val * 10 ^ 76) / lsd denominator.val :=
            Nat.div_le_div_right (le_trans mono hbound)
        _ = 10 ^ 76 := Nat.mul_div_cancel_left _ pos
    have big : (10 : ℕ) ^ 76 < 2 ^ 256 := by norm_num
    obtain ⟨q1, appendRun, appendVal⟩ := RoundedPowerWords.append_bounded_spec mul q digit
      (by
        change limbs q.val * 10 + digit.val < 2 ^ 256
        rw [Nat.mul_comm, ← feed.1]
        omega)
    have q1Val : limbs q1.val = fedNumber (j + 1) / lsd denominator.val := by
      rw [feed.1, Nat.mul_comm]
      exact appendVal
    obtain ⟨out, q2, run, outLen, outDec, outVal, q2Val⟩ := ih (j + 1) reduced q1
      (by rw [redLen]; exact fedLen) redDec feed.2.symm q1Val
      (by rw [reach]; exact hbound)
    rw [reach] at outVal q2Val
    refine ⟨out, q2, ?_, ?_, outDec, outVal, q2Val⟩
    · simp only [divideDigits, widthRun, Std.bind_ok, shiftRun, ← hbit, fedRun, redRun,
        Std.uncurry_apply_pair, appendRun, run]
    · rw [outLen, redLen, fedLen, hlen]

theorem double_digits_spec : ∀ (n : ℕ) (i : Usize) (s : Slice U8) (carry : U8),
    Decimal s.val → i.val + n = s.val.length → carry.val ≤ 1 →
    ∃ out, doubleDigits n i s carry = .ok out ∧ out.val.length = s.val.length ∧
      Decimal out.val ∧ ∃ last : ℕ, last ≤ 1 ∧
        lsd out.val + 10 ^ s.val.length * last =
          lsd s.val + 10 ^ i.val * (carry.val + lsd (s.val.drop i.val)) := by
  intro n
  induction n with
  | zero =>
    intro i s carry hs hi hc
    refine ⟨s, rfl, rfl, hs, carry.val, hc, ?_⟩
    rw [List.drop_of_length_le (by omega)]
    simp only [lsd, Nat.add_zero]
    rw [show s.val.length = i.val by omega]
  | succ n ih =>
    intro i s carry hs hi hc
    have inside : i.val < s.val.length := by omega
    obtain ⟨digit, digitRun, digitVal⟩ := checked (Slice.index_usize_spec s i inside)
    have digitLt : digit.val < 10 := by
      rw [digitVal]
      exact hs _ (List.getElem_mem inside)
    have max : U8.max = 255 := U8.max_eq
    have two : (2#u8).val = 2 := rfl
    have ten : (10#u8).val = 10 := rfl
    obtain ⟨twice, twiceRun, twiceVal⟩ := checked (U8.mul_spec (x := 2#u8) (y := digit)
      (by rw [two]; omega))
    rw [two] at twiceVal
    obtain ⟨doubled, doubledRun, doubledVal⟩ := checked (U8.add_spec (x := twice) (y := carry)
      (by omega))
    rw [twiceVal] at doubledVal
    obtain ⟨low, lowRun, lowVal⟩ := checked (U8.rem_spec doubled (y := 10#u8)
      (by rw [ten]; omega))
    obtain ⟨high, highRun, highVal⟩ := checked (U8.div_spec doubled (y := 10#u8)
      (by rw [ten]; omega))
    rw [ten, doubledVal] at lowVal highVal
    obtain ⟨s1, updRun, updVal⟩ := checked (Slice.update_spec s i low inside)
    have list1 : s1.val = s.val.set i.val low := by
      rw [updVal, Slice.set_val_eq]
    have one : (1#usize).val = 1 := rfl
    have cap : s.val.length ≤ Usize.max := by scalar_tac
    obtain ⟨i1, iRun, iVal⟩ := checked (Usize.add_spec (x := i) (y := 1#usize)
      (by rw [one]; omega))
    rw [one] at iVal
    obtain ⟨out, run, outLen, outDec, last, lastLe, outVal⟩ := ih i1 s1 high
      (by rw [list1]; exact decimal_set hs (by omega) _)
      (by rw [list1, List.length_set, iVal]; omega) (by omega)
    refine ⟨out, ?_, ?_, outDec, last, lastLe, ?_⟩
    · simp only [doubleDigits, digitRun, Std.bind_ok, twiceRun, doubledRun, lowRun, highRun,
        updRun, iRun, run]
    · rw [outLen, list1, List.length_set]
    · rw [list1, List.length_set, iVal, List.drop_set_of_lt (by omega)] at outVal
      have set := lsd_set s.val i.val inside low
      rw [← digitVal] at set
      have tail : lsd (s.val.drop i.val) = digit.val + 10 * lsd (s.val.drop (i.val + 1)) := by
        rw [List.drop_eq_getElem_cons inside, ← digitVal]
        rfl
      rw [tail]
      have e1 : ((lsd out.val : ℕ) : ℤ) + 10 ^ s.val.length * (last : ℤ) =
          lsd (s.val.set i.val low) + 10 ^ (i.val + 1) *
            ((high.val : ℤ) + lsd (s.val.drop (i.val + 1))) := by
        exact_mod_cast outVal
      have e3 : (low.val : ℤ) + 10 * high.val = 2 * digit.val + carry.val := by
        rw [lowVal, highVal]
        push_cast
        omega
      have e4 : (10 : ℤ) ^ i.val * ((low.val : ℤ) + 10 * high.val) =
          10 ^ i.val * (2 * (digit.val : ℤ) + carry.val) := by
        rw [e3]
      rw [pow_succ] at e1
      have goal : ((lsd out.val : ℕ) : ℤ) + 10 ^ s.val.length * (last : ℤ) =
          lsd s.val + 10 ^ i.val *
            ((carry.val : ℤ) + ((digit.val : ℤ) + 10 * lsd (s.val.drop (i.val + 1)))) := by
        linarith [e1, set, e4]
      exact_mod_cast goal

theorem lsd_replicate (n : ℕ) : lsd (List.replicate n 0#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0#u8).val + 10 * lsd (List.replicate n 0#u8) = 0
    rw [ih]
    rfl

theorem decimal_replicate (n : ℕ) : Decimal (List.replicate n 0#u8) := by
  intro d hd
  rw [List.eq_of_mem_replicate hd]
  have zero : (0#u8).val = 0 := rfl
  omega

theorem reciprocal_model (c : CoreOrder) (w : WordPremises) (b : Bound) (e : Endpoint) (s : ℕ)
    (scale : I32) (limit : Uint256) (remainder : Slice U8)
    (h : Denotes b e) (hs : s ≤ 38) (hscale : scale.val = (s : ℤ))
    (hlimit : limbs limit.val = 10 ^ (38 + s)) (hrem : b.len.val + 1 ≤ remainder.val.length)
    (hx : |e.exponent| ≤ 2 ^ 100) :
    ∃ r remainder1, reciprocalModel b scale limit remainder = .ok (r, remainder1) ∧
      remainder1.val.length = remainder.val.length ∧
      Image r ((reciprocated s e.coefficient e.exponent).map fun u => (u, -(s : ℤ))) := by
  have hb := abs_le.mp hx
  have lo : I128.min = -2 ^ 127 := by scalar_tac
  have hi : I128.max = 2 ^ 127 - 1 := by scalar_tac
  have lo32 : I32.min = -2 ^ 31 := by scalar_tac
  have hi32 : I32.max = 2 ^ 31 - 1 := by scalar_tac
  have lo64 : I64.min = -2 ^ 63 := by scalar_tac
  have usize := usize_lt
  have lenMax : b.len.val ≤ Usize.max := by scalar_tac
  have remMax : remainder.val.length ≤ Usize.max := by scalar_tac
  have wid := h.width_eq
  have hexp := h.exponent
  obtain ⟨clo, chi⟩ := h.bounds
  have range := h.range
  have cpos := h.pos
  have from128 : (core.convert.num.FromI128I32.from scale).val = (s : ℤ) := by
    rw [core.convert.num.FromI128I32.from_val_eq, hscale]
  have from64 : (core.convert.num.FromI64I32.from scale).val = (s : ℤ) := by
    rw [core.convert.num.FromI64I32.from_val_eq, hscale]
  have notMin : core.convert.num.FromI64I32.from scale ≠ IScalar.min .I64 := by
    intro hm
    rw [from64, IScalar.min_IScalarTy_I64_eq] at hm
    omega
  obtain ⟨quantum, negRun, quantumVal⟩ := checked (IScalar.neg_step _ notMin)
  have hneg : (-. (core.convert.num.FromI64I32.from scale) : Result I64) = .ok quantum := negRun
  rw [from64] at quantumVal
  obtain ⟨power, powerRun, powerVal⟩ := checked (I128.sub_spec
    (x := core.convert.num.FromI128I32.from scale) (y := b.exp)
    (by rw [from128, hexp]; omega) (by rw [from128, hexp]; omega))
  rw [from128, hexp] at powerVal
  have one128 : (1#i128).val = 1 := rfl
  obtain ⟨next, nextRun, nextVal⟩ := checked (I128.add_spec (x := power) (y := 1#i128)
    (by rw [powerVal, one128]; omega) (by rw [powerVal, one128]; omega))
  rw [powerVal, one128] at nextVal
  have len128 : (UScalar.hcast IScalarTy.I128 b.len).val = b.len.val := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (b.len.val : Int) (2 ^ 128) = _
    apply Int.bmod_eq_of_le_mul_two <;> omega
  unfold reciprocated
  rw [wid]
  by_cases near : next < UScalar.hcast IScalarTy.I128 b.len
  · have small : (s : ℤ) - e.exponent + 1 < (b.len.val : ℤ) := by
      have := (IScalar.lt_equiv _ _).mp near
      rw [len128, nextVal] at this
      exact this
    rw [ite_eq_left small]
    refine ⟨.Value feelite_decnum.rounded_power.ZERO quantum, remainder, ?_, rfl, ?_⟩
    · simp only [reciprocalModel, powerRun, Std.bind_ok, nextRun, near, ↓reduceIte, hneg]
    · change limbs feelite_decnum.rounded_power.ZERO.val = 0 ∧ quantum.val = -(s : ℤ)
      exact ⟨zero_limbs, quantumVal⟩
  · have large : ¬ (s : ℤ) - e.exponent + 1 < (b.len.val : ℤ) := by
      intro lt
      apply near
      apply (IScalar.lt_equiv _ _).mpr
      rw [len128, nextVal]
      exact lt
    rw [ite_eq_right large]
    obtain ⟨excess, excessRun, excessVal⟩ := checked (I128.sub_spec (x := next)
      (y := UScalar.hcast IScalarTy.I128 b.len)
      (by rw [nextVal, len128]; omega) (by rw [nextVal, len128]; omega))
    rw [nextVal, len128] at excessVal
    have v38 : (38#i32).val = 38 := rfl
    obtain ⟨places, placesRun, placesVal⟩ := checked (I32.add_spec (x := 38#i32) (y := scale)
      (by rw [v38, hscale]; omega) (by rw [v38, hscale]; omega))
    rw [v38, hscale] at placesVal
    have places128 : (core.convert.num.FromI128I32.from places).val = 38 + (s : ℤ) := by
      rw [core.convert.num.FromI128I32.from_val_eq, placesVal]
    by_cases far : excess > core.convert.num.FromI128I32.from places
    · have big : 38 + (s : ℤ) < (s : ℤ) - e.exponent + 1 - (b.len.val : ℤ) := by
        have := (IScalar.lt_equiv _ _).mp far
        rw [places128, excessVal] at this
        exact this
      rw [ite_eq_left big]
      refine ⟨.Overflow, remainder, ?_, rfl, trivial⟩
      simp only [reciprocalModel, powerRun, Std.bind_ok, nextRun, near, ↓reduceIte, excessRun,
        placesRun, far]
    · have fits : ¬ 38 + (s : ℤ) < (s : ℤ) - e.exponent + 1 - (b.len.val : ℤ) := by
        intro lt
        apply far
        apply (IScalar.lt_equiv _ _).mpr
        rw [places128, excessVal]
        exact lt
      rw [ite_eq_right fits]
      obtain ⟨P, hP⟩ : ∃ P : ℕ, (P : ℤ) = (s : ℤ) - e.exponent :=
        ⟨((s : ℤ) - e.exponent).toNat, by omega⟩
      have toNat : ((s : ℤ) - e.exponent).toNat = P := by omega
      rw [toNat]
      have powerNat : (power.val + 1).toNat = P + 1 := by
        rw [powerVal]
        omega
      have one : (1#usize).val = 1 := rfl
      have zeroU : (0#usize).val = 0 := rfl
      have zero8u : (0#u8).val = 0 := rfl
      obtain ⟨digits, digitsRun, digitsVal⟩ := checked (Usize.add_spec (x := b.len)
        (y := 1#usize) (by rw [one]; omega))
      rw [one] at digitsVal
      obtain ⟨denominator, prefixRun, denVal⟩ := prefix_spec b range.2
      have denLen : denominator.val.length = b.len.val := by
        rw [denVal, List.length_take]
        exact Nat.min_eq_left range.2
      have hact : (BoundIncrementSpec.active b.digits b.len.val).val = denominator.val := by
        rw [denVal]
        simp only [BoundIncrementSpec.active, Slice.from_val]
      have denDec : Decimal denominator.val := by
        rw [← hact]
        exact digits_lt _ h.positive
      have denLsd : lsd denominator.val = e.coefficient := by
        rw [← hact, ← value_lsd]
        exact h.coefficient
      obtain ⟨⟨window, back⟩, windowRun, -, windowLen, backVal⟩ := checked
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨digits⟩ remainder (by
          change digits.val ≤ remainder.val.length
          omega))
      change window.val.length = digits.val at windowLen
      obtain ⟨cleared, fillRun, -, clearedVal⟩ := checked
        (core.slice.Slice.fill.spec core.clone.CloneU8 window 0#u8 ((WP.spec_ok _).2 rfl))
      change cleared.val = List.replicate window.val.length 0#u8 at clearedVal
      have clearedLen : cleared.val.length = denominator.val.length + 1 := by
        rw [clearedVal, List.length_replicate, windowLen, digitsVal, denLen]
      have clearedDec : Decimal cleared.val := by
        rw [clearedVal]
        exact decimal_replicate _
      have clearedLsd : lsd cleared.val = 0 := by
        rw [clearedVal]
        exact lsd_replicate _
      have fed0 : fedNumber 0 = 0 := rfl
      have fedP : fedNumber (0 + (P + 1)) = 10 ^ P := by
        unfold fedNumber
        rw [ite_eq_right (by omega), show 0 + (P + 1) - 1 = P by omega]
      have feedBound : fedNumber (0 + (P + 1)) ≤ lsd denominator.val * 10 ^ 76 := by
        rw [fedP, denLsd]
        calc 10 ^ P ≤ 10 ^ (b.len.val - 1 + 76) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 10 ^ (b.len.val - 1) * 10 ^ 76 := pow_add _ _ _
          _ ≤ e.coefficient * 10 ^ 76 := Nat.mul_le_mul_right _ clo
      obtain ⟨rest, q, divideRun, restLen, restDec, restLsd, qVal⟩ :=
        divide_digits_spec c w.multiply denominator digits (by rw [digitsVal, denLen]) denDec
          (by rw [denLsd]; exact cpos) (P + 1) 0 cleared feelite_decnum.rounded_power.ZERO
          clearedLen clearedDec (by rw [clearedLsd, fed0, Nat.zero_mod])
          (by rw [zero_limbs, fed0, Nat.zero_div]) feedBound
      rw [fedP, denLsd] at restLsd qVal
      rw [clearedLen] at restLen
      obtain ⟨order, cmpRun, orderIff⟩ := RoundedPowerWords.cmp_mag_spec w.compare q limit
      have orderIff' : order.val < 0 ↔ 10 ^ P / e.coefficient < 10 ^ (38 + s) := by
        rw [← qVal, ← hlimit]
        exact orderIff
      have zero8 : (0#i8).val = 0 := rfl
      by_cases over : order ≥ 0#i8
      · have big : 10 ^ (38 + s) ≤ 10 ^ P / e.coefficient := by
          have := (IScalar.le_equiv _ _).mp over
          rw [zero8] at this
          by_contra hn
          have := orderIff'.mpr (by omega)
          omega
        rw [ite_eq_left big]
        refine ⟨.Overflow, back rest, ?_, ?_, trivial⟩
        · simp only [reciprocalModel, powerRun, Std.bind_ok, nextRun, near, ↓reduceIte,
            excessRun, placesRun, far, digitsRun, prefixRun, windowRun, Std.uncurry_apply_pair,
            fillRun, powerNat, divideRun, cmpRun, over]
        · rw [backVal, List.length_setSlice!]
      · have small : ¬ 10 ^ (38 + s) ≤ 10 ^ P / e.coefficient := by
          intro le
          have := mt (IScalar.le_equiv _ _).mpr over
          rw [zero8] at this
          have := orderIff'.mp (by omega)
          omega
        rw [ite_eq_right small]
        obtain ⟨doubled, doubleRun, doubledLen, doubledDec, last, lastLe, doubledVal⟩ :=
          double_digits_spec rest.val.length 0#usize rest 0#u8 restDec (by rw [zeroU]; omega)
            (by rw [zero8u]; omega)
        rw [zeroU, zero8u, List.drop_zero, pow_zero, restLsd, restLen] at doubledVal
        have doubledSmall := lsd_lt doubled.val doubledDec
        rw [doubledLen, restLen] at doubledSmall
        have remSmall : 10 ^ P % e.coefficient < e.coefficient := Nat.mod_lt _ cpos
        have cSmall : e.coefficient < 10 ^ denominator.val.length := by
          rw [denLen]
          exact chi
        have twice : lsd doubled.val = 2 * (10 ^ P % e.coefficient) := by
          have tenL : (10 : ℕ) ^ (denominator.val.length + 1) =
              10 ^ denominator.val.length * 10 := pow_succ _ _
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp lastLe with zero | single
          · rw [zero] at doubledVal
            omega
          · rw [single] at doubledVal
            omega
        have midRun := residue_order_spec c doubled denominator (by rw [doubledLen, restLen])
          doubledDec denDec
        rw [twice, denLsd] at midRun
        have gtRun : feelite_decnum.core.cmp.Ordering.is_gt
            (compare (2 * (10 ^ P % e.coefficient)) e.coefficient) =
            .ok (decide (e.coefficient < 2 * (10 ^ P % e.coefficient))) := by
          rw [c.isGt]
          exact congrArg _ (decide_eq_decide.mpr Nat.compare_eq_gt)
        have eqRun : feelite_decnum.core.cmp.Ordering.is_eq
            (compare (2 * (10 ^ P % e.coefficient)) e.coefficient) =
            .ok (decide (2 * (10 ^ P % e.coefficient) = e.coefficient)) := by
          rw [c.isEq]
          exact congrArg _ (decide_eq_decide.mpr Nat.compare_eq_eq)
        have qLen : q.val.length = 4 := q.property
        obtain ⟨word, wordRun, wordVal⟩ := checked (Array.index_usize_spec q 0#usize
          (by change (0#usize).val < q.val.length; rw [qLen]; decide))
        have oddVal : ((word &&& 1#u64) != 0#u64) =
            decide (10 ^ P / e.coefficient % 2 = 1) := by
          rw [odd_flag64, wordVal, ← qVal]
          congr 2
          exact first_word_parity q (by rw [qLen]; decide)
        have bumpRun : feelite_decnum.round.half_even_increment
            (decide (e.coefficient < 2 * (10 ^ P % e.coefficient)))
            (decide (2 * (10 ^ P % e.coefficient) = e.coefficient))
            ((word &&& 1#u64) != 0#u64) =
            .ok (decide (e.coefficient < 2 * (10 ^ P % e.coefficient) ∨
              (2 * (10 ^ P % e.coefficient) = e.coefficient ∧
                10 ^ P / e.coefficient % 2 = 1))) := by
          rw [oddVal]
          unfold feelite_decnum.round.half_even_increment
          by_cases p1 : e.coefficient < 2 * (10 ^ P % e.coefficient) <;>
            by_cases p2 : 2 * (10 ^ P % e.coefficient) = e.coefficient <;>
            by_cases p3 : 10 ^ P / e.coefficient % 2 = 1 <;>
            simp [p1, p2, p3]
        have cap76 : 10 ^ (38 + s) ≤ 10 ^ 76 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have big256 : (10 : ℕ) ^ 76 + 1 < 2 ^ 256 := by norm_num
        unfold quotientUnits
        by_cases bump : e.coefficient < 2 * (10 ^ P % e.coefficient) ∨
            (2 * (10 ^ P % e.coefficient) = e.coefficient ∧ 10 ^ P / e.coefficient % 2 = 1)
        · rw [ite_eq_left bump]
          obtain ⟨sum, fitsFlag, addRun, sumVal'⟩ := RoundedPowerWords.increment_spec w.add q
            (by change limbs q.val + 1 < 2 ^ 256; rw [qVal]; omega)
          have sumVal : limbs sum.val = 10 ^ P / e.coefficient + 1 := by
            rw [← qVal]
            exact sumVal'
          obtain ⟨order1, cmpRun1, orderIff1⟩ :=
            RoundedPowerWords.cmp_mag_spec w.compare sum limit
          have orderIff1' : order1.val < 0 ↔ 10 ^ P / e.coefficient + 1 < 10 ^ (38 + s) := by
            rw [← sumVal, ← hlimit]
            exact orderIff1
          by_cases large1 : order1 ≥ 0#i8
          · have big' : 10 ^ (38 + s) ≤ 10 ^ P / e.coefficient + 1 := by
              have := (IScalar.le_equiv _ _).mp large1
              rw [zero8] at this
              by_contra hn
              have := orderIff1'.mpr (by omega)
              omega
            rw [ite_eq_left big']
            refine ⟨.Overflow, back doubled, ?_, ?_, trivial⟩
            · simp only [reciprocalModel, powerRun, Std.bind_ok, nextRun, near, ↓reduceIte,
                excessRun, placesRun, far, digitsRun, prefixRun, windowRun,
                Std.uncurry_apply_pair, fillRun, powerNat, divideRun, cmpRun, over, doubleRun,
                midRun, gtRun, eqRun, wordRun, bumpRun, decide_eq_true bump, addRun, cmpRun1,
                large1]
            · rw [backVal, List.length_setSlice!]
          · have small' : ¬ 10 ^ (38 + s) ≤ 10 ^ P / e.coefficient + 1 := by
              intro le
              have := mt (IScalar.le_equiv _ _).mpr large1
              rw [zero8] at this
              have := orderIff1'.mp (by omega)
              omega
            rw [ite_eq_right small']
            refine ⟨.Value sum quantum, back doubled, ?_, ?_, ?_⟩
            · simp only [reciprocalModel, powerRun, Std.bind_ok, nextRun, near, ↓reduceIte,
                excessRun, placesRun, far, digitsRun, prefixRun, windowRun,
                Std.uncurry_apply_pair, fillRun, powerNat, divideRun, cmpRun, over, doubleRun,
                midRun, gtRun, eqRun, wordRun, bumpRun, decide_eq_true bump, addRun, cmpRun1,
                large1, hneg]
            · rw [backVal, List.length_setSlice!]
            · change limbs sum.val = 10 ^ P / e.coefficient + 1 ∧ quantum.val = -(s : ℤ)
              exact ⟨sumVal, quantumVal⟩
        · rw [ite_eq_right bump, ite_eq_right small]
          refine ⟨.Value q quantum, back doubled, ?_, ?_, ?_⟩
          · simp only [reciprocalModel, powerRun, Std.bind_ok, nextRun, near, ↓reduceIte,
              excessRun, placesRun, far, digitsRun, prefixRun, windowRun,
              Std.uncurry_apply_pair, fillRun, powerNat, divideRun, cmpRun, over, doubleRun,
              midRun, gtRun, eqRun, wordRun, bumpRun, decide_eq_false bump, Bool.false_eq_true,
              hneg]
          · rw [backVal, List.length_setSlice!]
          · change limbs q.val = 10 ^ P / e.coefficient ∧ quantum.val = -(s : ℤ)
            exact ⟨qVal, quantumVal⟩

/-- `reciprocal_endpoint` for the scale `s` and the limit `10^(38+s)`, with a remainder buffer
one digit longer than the bound. -/
theorem reciprocal_contract (k : Contracts) (c : CoreOrder) (w : WordPremises) (b : Bound)
    (e : Endpoint) (s : ℕ) (scale : I32) (limit : Uint256) (remainder : Slice U8)
    (h : Denotes b e) (hs : s ≤ 38) (hscale : scale.val = (s : ℤ))
    (hlimit : limbs limit.val = 10 ^ (38 + s)) (hrem : b.len.val + 1 ≤ remainder.val.length)
    (hx : |e.exponent| ≤ 2 ^ 100) :
    ∃ r remainder1, rounded_power.reciprocal_endpoint b scale limit remainder =
        .ok (r, remainder1) ∧
      remainder1.val.length = remainder.val.length ∧
      Image r ((reciprocated s e.coefficient e.exponent).map fun u => (u, -(s : ℤ))) := by
  obtain ⟨r, remainder1, run, len, image⟩ :=
    reciprocal_model c w b e s scale limit remainder h hs hscale hlimit hrem hx
  obtain ⟨remainder2, run2, len2⟩ :=
    k.reciprocal b e s scale limit remainder r remainder1 h hs hscale hlimit hrem hx run
  exact ⟨r, remainder2, run2, len2.trans len, image⟩

#print axioms reciprocal_model

end Feelite.RoundedPowerExtracted
