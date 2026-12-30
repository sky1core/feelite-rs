import RoundedPowerMultiplySpec
import PowerPrefixMultiplyProof
import BoundIncrementProof

/-!
`RoundedPowerMultiplySpec.multiplyAssign`, the control flow of `Bound::multiply_assign` written
by hand over the extracted `multiply_prefix` and `Bound::increment`, leaves the endpoint
product. No theorem relates `multiplyAssign` to the Rust function.
-/

namespace Feelite.RoundedPowerMultiplyProof

open Aeneas Aeneas.Std Result
open feelite_decnum.rounded_power (Bound multiply_prefix)
open Feelite.RoundedPowerBracket (Endpoint multiply truncate width)
open Feelite.RoundedPowerMultiplySpec
open Feelite.BoundIncrementProof (checked)
open Feelite.BoundIncrementSpec (active)

theorem usize_lt : Usize.max < 2 ^ 64 := by
  rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]

theorem active_length (digits : Slice U8) (n : ℕ) (h : n ≤ digits.val.length) :
    (active digits n).val.length = n := by
  simp only [active, Slice.from_val, List.length_take]
  exact Nat.min_eq_left h

theorem prefixOf_spec (b : Bound) (h : b.len.val ≤ b.digits.val.length) :
    prefixOf b = .ok (active b.digits b.len.val) := by
  obtain ⟨s, hs, hsv, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨b.len⟩ b.digits h)
  have same : s = active b.digits b.len.val := by
    apply Slice.ext
    simpa only [active, Slice.from_val, List.slice_zero_j] using hsv
  simp only [prefixOf, Slice.index_SliceIndexRangeToUsizeSliceInst, hs, same]

/-- The copy loop writes `count` ring digits from position `i` and keeps the digits below. -/
theorem retain_spec (ring : Slice U8) (dropped precision : Usize) (hp : 0 < precision.val)
    (hring : precision.val ≤ ring.val.length) :
    ∀ (count : ℕ) (i : Usize) (digits : Slice U8),
      i.val + count ≤ digits.val.length →
      i.val + count + dropped.val ≤ Usize.max →
      ∃ out, retain ring dropped precision count i digits = .ok out ∧
        out.val.length = digits.val.length ∧
        (∀ j, j < i.val → out.val[j]? = digits.val[j]?) ∧
        (∀ j, i.val ≤ j → j < i.val + count →
          out.val[j]? = ring.val[(j + dropped.val) % precision.val]?) := by
  intro count
  induction count with
  | zero =>
    intro i digits _ _
    exact ⟨digits, rfl, rfl, fun _ _ => rfl, fun j h1 h2 => absurd h2 (by omega)⟩
  | succ count ih =>
    intro i digits hfit hmax
    obtain ⟨j, hj, hjv⟩ := checked (Usize.add_spec (x := i) (y := dropped) (by omega))
    obtain ⟨k, hk, hkv⟩ := checked (UScalar.rem_spec j (y := precision) hp.ne')
    have hkr : k.val < ring.val.length := by
      rw [hkv]
      exact lt_of_lt_of_le (Nat.mod_lt _ hp) hring
    obtain ⟨digit, hd, hdv⟩ := checked (Slice.index_usize_spec ring k hkr)
    have hil : i.val < digits.val.length := by omega
    obtain ⟨digits1, hu, huv⟩ := checked (Slice.update_spec digits i digit hil)
    have one : (1#usize).val = 1 := rfl
    obtain ⟨i1, hi1, hi1v⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) (by
      rw [one]
      omega))
    rw [one] at hi1v
    have hlen1 : digits1.val.length = digits.val.length := by
      rw [huv]
      simp only [Slice.set_val_eq, List.length_set]
    obtain ⟨out, ho, hol, hpre, hnew⟩ := ih i1 digits1 (by rw [hlen1, hi1v]; omega)
      (by rw [hi1v]; omega)
    refine ⟨out, ?_, hol.trans hlen1, ?_, ?_⟩
    · rw [retain]
      simp only [hj, hk, hd, hu, hi1, Std.bind_ok]
      exact ho
    · intro t ht
      rw [hpre t (by rw [hi1v]; omega), huv]
      simp only [Slice.set_val_eq]
      exact List.getElem?_set_ne (by omega)
    · intro t h1 h2
      by_cases ht : t = i.val
      · rw [hpre t (by rw [hi1v]; omega), huv, ht]
        simp only [Slice.set_val_eq]
        rw [List.getElem?_set_self hil, ← hjv, ← hkv, List.getElem?_eq_getElem hkr, hdv]
      · exact hnew t (by rw [hi1v]; omega) (by rw [hi1v]; omega)

theorem digit_of_getElem? (xs ys : Slice U8) (i j : ℕ) (hi : i < xs.val.length)
    (h : xs.val[i]? = ys.val[j]?) : PowerPrefixMultiplySpec.digit xs i = PowerPrefixMultiplySpec.digit ys j := by
  have hj : j < ys.val.length := by
    by_contra hn
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_none (by omega)] at h
    cases h
  unfold PowerPrefixMultiplySpec.digit
  rw [dite_eq_left hi, dite_eq_left hj]
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
  exact congrArg UScalar.val (Option.some.inj h)

/-- Digits copied from the ring of a correct prefix product are a positive coefficient with
the retained digits of the product. -/
theorem retained_digits {product cap n : ℕ} {lost : Bool} {ring : Slice U8}
    (hc : PowerPrefixMultiplySpec.Correct product cap n lost ring) (hcap : 0 < cap)
    (digits : Slice U8) (len : ℕ) (hlen : len = n - (n - cap)) (hfit : len ≤ digits.val.length)
    (hcopy : ∀ j, j < len → digits.val[j]? = ring.val[(j + (n - cap)) % cap]?) :
    PowerPrefixMultiplySpec.Positive (active digits len) ∧
      PowerPrefixMultiplySpec.value (active digits len) = product / 10 ^ (n - cap) := by
  obtain ⟨size, ⟨npos, lo, hi⟩, dig, kept, _⟩ := hc
  have alen := active_length digits len hfit
  have lpos : 0 < len := by omega
  have dg : ∀ j, j < len → PowerPrefixMultiplySpec.digit (active digits len) j =
      PowerPrefixMultiplySpec.digit ring ((j + (n - cap)) % cap) := by
    intro j hj
    apply digit_of_getElem? _ _ _ _ (by rw [alen]; exact hj)
    rw [← hcopy j hj]
    simp only [active, Slice.from_val, List.getElem?_take, ite_eq_left hj]
  refine ⟨⟨by rw [alen]; exact lpos, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j < len
    · rw [dg j hj, dig (j + (n - cap)) (by omega) (by omega)]
      exact Nat.mod_lt _ (by norm_num)
    · unfold PowerPrefixMultiplySpec.digit
      rw [dite_eq_right (by rw [alen]; exact hj)]
      norm_num
  · rw [alen, dg (len - 1) (by omega), dig (len - 1 + (n - cap)) (by omega) (by omega)]
    have idx : len - 1 + (n - cap) = n - 1 := by omega
    rw [idx]
    have q1 : 1 ≤ product / 10 ^ (n - 1) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [one_mul]; exact lo)
    have q9 : product / 10 ^ (n - 1) < 10 := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_succ, Nat.sub_add_cancel npos]
      exact hi
    rw [Nat.mod_eq_of_lt q9]
    exact q1
  · rw [← kept]
    simp only [PowerPrefixMultiplySpec.value, PowerPrefixMultiplySpec.readPrefix, alen, size]
    rw [← hlen]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dg i (Finset.mem_range.mp hi), Nat.add_comm (n - cap) i]

theorem multiply_assign_model : Statement := by
  intro self rhs up ring a b h
  obtain ⟨hl, hr, ⟨rpos, rfit⟩, hposn, hdiag, ⟨xlo, xhi⟩⟩ := h
  have lo : I128.min = -2 ^ 127 := by scalar_tac
  have hi : I128.max = 2 ^ 127 - 1 := by scalar_tac
  have usize := usize_lt
  obtain ⟨exp, hexp, hexpv⟩ := checked (I128.add_spec (x := self.exp)
    (y := (rhs.getD self).exp) (by rw [hl.exponent, hr.exponent]; exact xlo)
    (by rw [hl.exponent, hr.exponent]; omega))
  have hleft := prefixOf_spec self hl.range.2
  have hright := prefixOf_spec (rhs.getD self) hr.range.2
  have llen := active_length self.digits self.len.val hl.range.2
  have rlen := active_length (rhs.getD self).digits (rhs.getD self).len.val hr.range.2
  obtain ⟨n, lost, ring1, hmp, hc⟩ := PowerPrefixMultiply.multiply_prefix_correct
    (active self.digits self.len.val) (active (rhs.getD self).digits (rhs.getD self).len.val)
    ring ⟨hl.positive, hr.positive, rpos, by rw [llen, rlen]; exact hposn,
      by rw [llen, rlen]; exact hdiag⟩
  have ca : PowerPrefixMultiplySpec.value (active self.digits self.len.val) = a.coefficient :=
    hl.coefficient
  have cb : PowerPrefixMultiplySpec.value (active (rhs.getD self).digits (rhs.getD self).len.val) =
      b.coefficient := hr.coefficient
  have ua := (PowerPrefixMultiply.decimal_bounds hl.positive).2
  have ub := (PowerPrefixMultiply.decimal_bounds hr.positive).2
  rw [llen, ca] at ua
  rw [rlen, cb] at ub
  rw [ca, cb] at hc
  have hc' := hc
  obtain ⟨size, ⟨npos, plo, phi⟩, _, _, disc⟩ := hc'
  have nle : n.val ≤ self.len.val + (rhs.getD self).len.val := by
    have up' : a.coefficient * b.coefficient <
        10 ^ (self.len.val + (rhs.getD self).len.val) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' ua ub
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp (lt_of_le_of_lt plo up')
    omega
  have nmax : n.val ≤ Usize.max := by scalar_tac
  have cap : (Slice.len ring1).val = ring.val.length := by
    rw [Slice.len_val]
    exact size
  obtain ⟨dropped, hdef⟩ : ∃ d, d = core.num.Usize.saturating_sub n (Slice.len ring1) :=
    ⟨_, rfl⟩
  have hdrop : dropped.val = n.val - ring.val.length := by
    rw [hdef]
    change (max 0 (n.val - (Slice.len ring1).val)) % 2 ^ UScalarTy.Usize.numBits = _
    rw [Nat.zero_max, cap, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.hBounds
  have hcast : (UScalar.hcast IScalarTy.I128 dropped).val =
      ((n.val - ring.val.length : ℕ) : ℤ) := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (dropped.val : Int) (2 ^ 128) = _
    rw [hdrop]
    apply Int.bmod_eq_of_le_mul_two <;> omega
  obtain ⟨exp1, hexp1, hexp1v⟩ := checked (I128.add_spec (x := exp)
    (y := UScalar.hcast IScalarTy.I128 dropped)
    (by rw [hexpv, hcast, hl.exponent, hr.exponent]; omega)
    (by rw [hexpv, hcast, hl.exponent, hr.exponent]; omega))
  obtain ⟨len, hlen, hlenv, _⟩ := checked (Usize.sub_spec (x := n) (y := dropped)
    (by rw [hdrop]; omega))
  have lenv : len.val = n.val - (n.val - ring.val.length) := by rw [hlenv, hdrop]
  have zero : (0#usize).val = 0 := rfl
  obtain ⟨digits, hret, hdl, _, hnew⟩ := retain_spec ring1 dropped (Slice.len ring1)
    (by rw [cap]; exact rpos) (by rw [cap, size]) len.val 0#usize self.digits
    (by rw [zero]; omega) (by rw [zero, hdrop]; omega)
  have hcopy : ∀ j, j < len.val →
      digits.val[j]? = ring1.val[(j + (n.val - ring.val.length)) % ring.val.length]? := by
    intro j hj
    have := hnew j (by rw [zero]; omega) (by rw [zero]; omega)
    rwa [hdrop, cap] at this
  obtain ⟨cpos, cval⟩ := retained_digits hc rpos digits len.val lenv (by rw [hdl]; omega) hcopy
  have wid : width (a.coefficient * b.coefficient) = n.val := by
    unfold width
    rw [Nat.log_eq_of_pow_le_of_lt_pow plo (by rwa [Nat.sub_add_cancel npos])]
    omega
  have range : 0 < len.val ∧ len.val ≤ digits.val.length := ⟨by omega, by rw [hdl]; omega⟩
  have cexp : exp1.val =
      a.exponent + b.exponent + ((n.val - ring.val.length : ℕ) : ℤ) := by
    rw [hexp1v, hexpv, hcast, hl.exponent, hr.exponent]
  subst hdef
  cases hul : (up && lost) with
  | false =>
    refine ⟨{ digits := digits, len := len, exp := exp1 }, ring1, ?_, ?_, ?_, hdl, size⟩
    · simp only [multiplyAssign, hexp, hleft, hright, hmp, hexp1, hlen, hret, Std.bind_ok,
        Std.uncurry_apply_pair, hul, Bool.false_eq_true, ↓reduceIte]
    · have target : multiply ring.val.length up a b =
          ⟨a.coefficient * b.coefficient / 10 ^ (n.val - ring.val.length),
            a.exponent + b.exponent + ((n.val - ring.val.length : ℕ) : ℤ)⟩ := by
        unfold multiply truncate
        rw [wid, ite_eq_right]
        rintro ⟨hu, hne⟩
        rw [hu, disc.mpr hne] at hul
        cases hul
      rw [target]
      exact ⟨range, cpos, cval, cexp⟩
    · change len.val ≤ ring.val.length
      omega
  | true =>
    obtain ⟨hu, hlost⟩ : up = true ∧ lost = true := by simpa using hul
    obtain ⟨after, back, hinc, hcorr, _⟩ := BoundIncrementProof.increment_correct
      { digits := digits, len := len, exp := exp1 }
      ⟨range, cpos, fun _ => by
        change exp1.val < I128.max
        rw [cexp]
        omega⟩
    have alen : after.len.val = len.val := congrArg UScalar.val hcorr.length
    have astore : after.digits.val.length = digits.val.length := hcorr.storage
    refine ⟨after, ring1, ?_, ?_, ?_, astore.trans hdl, size⟩
    · simp only [multiplyAssign, hexp, hleft, hright, hmp, hexp1, hlen, hret, Std.bind_ok,
        Std.uncurry_apply_pair, hul, ↓reduceIte, hinc]
    · have arange : 0 < after.len.val ∧ after.len.val ≤ after.digits.val.length := by
        rw [alen, astore]
        exact range
      unfold multiply truncate
      rw [wid, ite_eq_left ⟨hu, disc.mp hlost⟩]
      rcases hcorr.value with ⟨lt, cv, ev⟩ | ⟨eq, cv, ev⟩
      · change PowerPrefixMultiplySpec.value (active digits len.val) + 1 < 10 ^ len.val at lt
        rw [cval, lenv] at lt
        rw [ite_eq_left lt]
        refine ⟨arange, hcorr.positive, ?_, ?_⟩
        · rw [cv]
          exact congrArg (· + 1) cval
        · rw [ev]
          exact cexp
      · change PowerPrefixMultiplySpec.value (active digits len.val) + 1 = 10 ^ len.val at eq
        rw [cval, lenv] at eq
        rw [ite_eq_right (by omega)]
        refine ⟨arange, hcorr.positive, ?_, ?_⟩
        · rw [cv]
          change 10 ^ (len.val - 1) = 10 ^ (n.val - (n.val - ring.val.length) - 1)
          rw [lenv]
        · rw [ev]
          exact congrArg (· + 1) cexp
    · rw [alen]
      omega

#print axioms multiply_assign_model

end Feelite.RoundedPowerMultiplyProof
