import RoundedPowerArithmetic

/-!
A mathematical model, written by hand, of the interval computation in
`rounded_power::rounded_integer_power`. `RoundedPowerExtractedLoops` relates `reduce` and
`accumulate` to the two loops of the extracted function under a contract for
`Bound::multiply_assign`.

An endpoint is a positive coefficient with a decimal exponent. A product keeps at most `p`
leading digits; the lower endpoint discards the rest and the upper endpoint adds one unit
when a discarded digit is nonzero. The power is built by squaring and multiplying. The two
endpoints enclose the exact power, and they are the exact power when `p` holds every digit of
each product.
-/

namespace Feelite.RoundedPowerBracket

open Feelite.RoundedPowerArithmetic Feelite.RoundedPowerSpec

structure Endpoint where
  coefficient : ℕ
  exponent : ℤ

def Endpoint.value (e : Endpoint) : ℚ := endpointValue e.coefficient e.exponent

/-- The number of decimal digits of a positive coefficient. -/
def width (c : ℕ) : ℕ := Nat.log 10 c + 1

theorem lt_width (c : ℕ) : c < 10 ^ width c := Nat.lt_pow_succ_log_self (by norm_num) c

theorem width_le (c : ℕ) (hc : c ≠ 0) : 10 ^ (width c - 1) ≤ c := by
  simpa [width] using Nat.pow_log_le_self 10 hc

theorem width_le_of_lt {c w : ℕ} (hc : c ≠ 0) (h : c < 10 ^ w) : width c ≤ w := by
  have := Nat.log_lt_of_lt_pow hc h
  unfold width
  omega

theorem width_pow_le (c k p : ℕ) (hc : 0 < c) (hp : 0 < p) (h : width c * k ≤ p) :
    width (c ^ k) ≤ p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have one : width (c ^ 0) = 1 := by simp [width]
    omega
  · refine le_trans (width_le_of_lt (pow_ne_zero k hc.ne') ?_) h
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (lt_width c) hk.ne'

/-- A coefficient cut to at most `p` leading digits. With `up`, a nonzero discarded part adds
one unit, and a coefficient that leaves its width becomes a power of ten one exponent higher. -/
def truncate (p : ℕ) (up : Bool) (c : ℕ) (x : ℤ) : Endpoint :=
  if up = true ∧ c % 10 ^ (width c - p) ≠ 0 then
    if c / 10 ^ (width c - p) + 1 < 10 ^ (width c - (width c - p)) then
      ⟨c / 10 ^ (width c - p) + 1, x + (width c - p : ℕ)⟩
    else ⟨10 ^ (width c - (width c - p) - 1), x + (width c - p : ℕ) + 1⟩
  else ⟨c / 10 ^ (width c - p), x + (width c - p : ℕ)⟩

def multiply (p : ℕ) (up : Bool) (a b : Endpoint) : Endpoint :=
  truncate p up (a.coefficient * b.coefficient) (a.exponent + b.exponent)

theorem kept_pos (p c : ℕ) (hp : 0 < p) (hc : 0 < c) : 0 < c / 10 ^ (width c - p) := by
  apply Nat.div_pos _ (by positivity)
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (width_le c hc.ne')

theorem kept_lt (p c : ℕ) :
    c / 10 ^ (width c - p) < 10 ^ (width c - (width c - p)) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, Nat.add_sub_cancel' (Nat.sub_le _ _)]
  exact lt_width c

theorem truncate_pos (p : ℕ) (up : Bool) (c : ℕ) (x : ℤ) (hp : 0 < p) (hc : 0 < c) :
    0 < (truncate p up c x).coefficient := by
  unfold truncate
  split_ifs
  · exact Nat.succ_pos _
  · positivity
  · exact kept_pos p c hp hc

theorem truncate_down_le (p c : ℕ) (x : ℤ) :
    (truncate p false c x).value ≤ endpointValue c x := by
  unfold truncate Endpoint.value
  simp only [Bool.false_eq_true, false_and, ite_false]
  rw [endpointValue_shift]
  exact endpointValue_le (Nat.div_mul_le_self _ _) _

theorem truncate_up_ge (p c : ℕ) (x : ℤ) (hp : 0 < p) :
    endpointValue c x ≤ (truncate p true c x).value := by
  have succ : endpointValue c x ≤
      endpointValue (c / 10 ^ (width c - p) + 1) (x + (width c - p : ℕ)) := by
    rw [endpointValue_shift]
    refine endpointValue_le ?_ _
    have := Nat.lt_mul_div_succ c (show 0 < 10 ^ (width c - p) by positivity)
    rw [Nat.mul_comm] at this
    exact this.le
  unfold truncate Endpoint.value
  by_cases lost : c % 10 ^ (width c - p) ≠ 0
  · rw [ite_eq_left ⟨rfl, lost⟩]
    split_ifs with h
    · exact succ
    · have full : c / 10 ^ (width c - p) + 1 = 10 ^ (width c - (width c - p)) := by
        have := kept_lt p c
        omega
      have len : 0 < width c - (width c - p) := by
        have : 0 < width c := Nat.succ_pos _
        omega
      dsimp only
      rw [carry_value _ _ _ len full]
      exact succ
  · rw [ite_eq_right (fun h => lost h.2)]
    dsimp only
    rw [endpointValue_shift, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (not_not.mp lost))]

theorem truncate_exact (p : ℕ) (up : Bool) (c : ℕ) (x : ℤ) (h : width c ≤ p) :
    truncate p up c x = ⟨c, x⟩ := by
  unfold truncate
  have d : width c - p = 0 := by omega
  simp [d, Nat.mod_one]

structure Pair where
  lower : Endpoint
  upper : Endpoint

/-- Both endpoints are positive and the value lies between them. -/
def Pair.Encloses (b : Pair) (q : ℚ) : Prop :=
  0 < b.lower.coefficient ∧ 0 < b.upper.coefficient ∧ b.lower.value ≤ q ∧ q ≤ b.upper.value

/-- Both endpoints are the same coefficient and exponent. -/
def Pair.Exact (b : Pair) (c : ℕ) (x : ℤ) : Prop := b.lower = ⟨c, x⟩ ∧ b.upper = ⟨c, x⟩

def times (p : ℕ) (a b : Pair) : Pair :=
  ⟨multiply p false a.lower b.lower, multiply p true a.upper b.upper⟩

theorem times_encloses {p : ℕ} {a b : Pair} {q r : ℚ} (hp : 0 < p) (ha : a.Encloses q)
    (hb : b.Encloses r) : (times p a b).Encloses (q * r) := by
  obtain ⟨al, au, alo, ahi⟩ := ha
  obtain ⟨bl, bu, blo, bhi⟩ := hb
  have alv : 0 < a.lower.value := endpointValue_pos al _
  have blv : 0 < b.lower.value := endpointValue_pos bl _
  refine ⟨truncate_pos _ _ _ _ hp (Nat.mul_pos al bl), truncate_pos _ _ _ _ hp (Nat.mul_pos au bu),
    ?_, ?_⟩
  · refine le_trans (truncate_down_le _ _ _) ?_
    rw [← endpointValue_mul]
    exact mul_le_mul alo blo blv.le (le_trans alv.le alo)
  · refine le_trans ?_ (truncate_up_ge _ _ _ hp)
    rw [← endpointValue_mul]
    exact mul_le_mul ahi bhi (le_trans blv.le blo) (le_trans (le_trans alv.le alo) ahi)

theorem times_exact {p : ℕ} {a b : Pair} {c₁ c₂ : ℕ} {x₁ x₂ : ℤ} (ha : a.Exact c₁ x₁)
    (hb : b.Exact c₂ x₂) (hw : width (c₁ * c₂) ≤ p) : (times p a b).Exact (c₁ * c₂) (x₁ + x₂) := by
  obtain ⟨al, au⟩ := ha
  obtain ⟨bl, bu⟩ := hb
  unfold times multiply Pair.Exact
  rw [al, au, bl, bu]
  dsimp only
  exact ⟨truncate_exact _ _ _ _ hw, truncate_exact _ _ _ _ hw⟩

/-- Squares the base while the remaining exponent is even. -/
def reduce (p : ℕ) (base : Pair) (remaining : ℕ) : Pair × ℕ :=
  if h : remaining % 2 = 0 ∧ 0 < remaining then reduce p (times p base base) (remaining / 2)
  else (base, remaining)
termination_by remaining
decreasing_by omega

/-- Squares the base for each remaining bit and multiplies it into the result for a set bit. -/
def accumulate (p : ℕ) (base acc : Pair) (remaining : ℕ) : Pair :=
  if h : remaining = 0 then acc
  else accumulate p (times p base base)
    (if remaining % 2 = 1 then times p acc (times p base base) else acc) (remaining / 2)
termination_by remaining
decreasing_by omega

/-- The two endpoints of the `n`-th power of an endpoint at precision `p`. -/
def bracket (p : ℕ) (b : Endpoint) (n : ℕ) : Pair :=
  accumulate p (reduce p ⟨b, b⟩ n).1 (reduce p ⟨b, b⟩ n).1 ((reduce p ⟨b, b⟩ n).2 / 2)

theorem reduce_spec {p : ℕ} (hp : 0 < p) (B : ℚ) (C : ℕ) (X : ℤ) :
    ∀ (remaining m : ℕ) (base : Pair), 0 < remaining → base.Encloses (B ^ m) →
      ∃ t, remaining = 2 ^ t * (reduce p base remaining).2 ∧
        (reduce p base remaining).2 % 2 = 1 ∧
        (reduce p base remaining).1.Encloses (B ^ (m * 2 ^ t)) ∧
        (base.Exact (C ^ m) (m * X) → (∀ k, k ≤ m * remaining → width (C ^ k) ≤ p) →
          (reduce p base remaining).1.Exact (C ^ (m * 2 ^ t)) ((m * 2 ^ t : ℕ) * X)) := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | _ remaining ih =>
    intro m base hr hb
    rw [reduce]
    by_cases h : remaining % 2 = 0 ∧ 0 < remaining
    · rw [dite_eq_left h]
      have hsq : (times p base base).Encloses (B ^ (m + m)) := by
        rw [pow_add]
        exact times_encloses hp hb hb
      obtain ⟨t, ht, hodd, henc, hex⟩ := ih (remaining / 2) (by omega) (m + m) (times p base base)
        (by omega) hsq
      refine ⟨t + 1, ?_, hodd, ?_, ?_⟩
      · rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc, ← ht]
        omega
      · have e : m * 2 ^ (t + 1) = (m + m) * 2 ^ t := by ring
        rw [e]
        exact henc
      · intro hbase hwidth
        have e : m * 2 ^ (t + 1) = (m + m) * 2 ^ t := by ring
        rw [e]
        apply hex
        · have := times_exact (p := p) hbase hbase (by
            rw [← pow_add]
            apply hwidth
            have : 2 ≤ remaining := by omega
            nlinarith)
          rw [← pow_add] at this
          have ex : (m : ℤ) * X + (m : ℤ) * X = ((m + m : ℕ) : ℤ) * X := by
            push_cast
            ring
          rw [ex] at this
          exact this
        · intro k hk
          apply hwidth
          have : (m + m) * (remaining / 2) = m * remaining := by
            have : remaining = 2 * (remaining / 2) := by omega
            nlinarith
          omega
    · rw [dite_eq_right h]
      refine ⟨0, by simp, by omega, by simpa using hb, ?_⟩
      intro hbase _
      simpa using hbase

theorem accumulate_spec {p : ℕ} (hp : 0 < p) (B : ℚ) (C : ℕ) (X : ℤ) :
    ∀ (remaining m a : ℕ) (base acc : Pair), base.Encloses (B ^ m) → acc.Encloses (B ^ a) →
      (accumulate p base acc remaining).Encloses (B ^ (a + 2 * m * remaining)) ∧
      (base.Exact (C ^ m) (m * X) → acc.Exact (C ^ a) (a * X) →
        (∀ k, k ≤ a + 2 * m * remaining → width (C ^ k) ≤ p) →
        (accumulate p base acc remaining).Exact (C ^ (a + 2 * m * remaining))
          ((a + 2 * m * remaining : ℕ) * X)) := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | _ remaining ih =>
    intro m a base acc hb ha
    rw [accumulate]
    by_cases h : remaining = 0
    · rw [dite_eq_left h]
      subst h
      exact ⟨by simpa using ha, fun _ hacc _ => by simpa using hacc⟩
    · rw [dite_eq_right h]
      have hsq : (times p base base).Encloses (B ^ (m + m)) := by
        rw [pow_add]
        exact times_encloses hp hb hb
      have sqExact : base.Exact (C ^ m) (m * X) → width (C ^ (m + m)) ≤ p →
          (times p base base).Exact (C ^ (m + m)) ((m + m : ℕ) * X) := by
        intro hbase hw
        have := times_exact (p := p) hbase hbase (by rw [← pow_add]; exact hw)
        rw [← pow_add] at this
        have ex : (m : ℤ) * X + (m : ℤ) * X = ((m + m : ℕ) : ℤ) * X := by
          push_cast
          ring
        rw [ex] at this
        exact this
      have big : 2 * m ≤ 2 * m * remaining := by
        have : 1 ≤ remaining := by omega
        nlinarith
      by_cases odd : remaining % 2 = 1
      · rw [ite_eq_left odd]
        have hacc : (times p acc (times p base base)).Encloses (B ^ (a + (m + m))) := by
          rw [pow_add]
          exact times_encloses hp ha hsq
        obtain ⟨henc, hex⟩ := ih (remaining / 2) (by omega) (m + m) (a + (m + m)) _ _ hsq hacc
        have e : a + (m + m) + 2 * (m + m) * (remaining / 2) = a + 2 * m * remaining := by
          have : remaining = 2 * (remaining / 2) + 1 := by omega
          nlinarith
        rw [e] at henc hex
        refine ⟨henc, ?_⟩
        intro hbase hacc0 hwidth
        have hs := sqExact hbase (hwidth _ (by omega))
        apply hex hs
        · have := times_exact (p := p) hacc0 hs (by
            rw [← pow_add]
            exact hwidth _ (by omega))
          rw [← pow_add] at this
          have ex : (a : ℤ) * X + ((m + m : ℕ) : ℤ) * X = ((a + (m + m) : ℕ) : ℤ) * X := by
            push_cast
            ring
          rw [ex] at this
          exact this
        · exact hwidth
      · rw [ite_eq_right odd]
        obtain ⟨henc, hex⟩ := ih (remaining / 2) (by omega) (m + m) a _ _ hsq ha
        have e : a + 2 * (m + m) * (remaining / 2) = a + 2 * m * remaining := by
          have : remaining = 2 * (remaining / 2) := by omega
          nlinarith
        rw [e] at henc hex
        refine ⟨henc, ?_⟩
        intro hbase hacc0 hwidth
        exact hex (sqExact hbase (hwidth _ (by omega))) hacc0 hwidth

theorem odd_split (t r : ℕ) (h : r % 2 = 1) : 2 ^ t + 2 * 2 ^ t * (r / 2) = 2 ^ t * r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
  have half : (2 * k + 1) / 2 = k := by omega
  rw [half]
  ring

theorem bracket_spec {p : ℕ} (hp : 0 < p) (b : Endpoint) (n : ℕ) (hb : 0 < b.coefficient)
    (hn : 0 < n) :
    (bracket p b n).Encloses (b.value ^ n) ∧
      ((∀ k, k ≤ n → width (b.coefficient ^ k) ≤ p) →
        (bracket p b n).Exact (b.coefficient ^ n) (n * b.exponent)) := by
  have start : (Pair.mk b b).Encloses (b.value ^ 1) := by
    rw [pow_one]
    exact ⟨hb, hb, le_refl _, le_refl _⟩
  obtain ⟨t, ht, hodd, henc, hex⟩ := reduce_spec hp b.value b.coefficient b.exponent n 1 ⟨b, b⟩ hn start
  simp only [Nat.one_mul] at henc hex
  obtain ⟨aenc, aex⟩ := accumulate_spec hp b.value b.coefficient b.exponent
    ((reduce p ⟨b, b⟩ n).2 / 2) (2 ^ t) (2 ^ t) _ _ henc henc
  have e : 2 ^ t + 2 * 2 ^ t * ((reduce p ⟨b, b⟩ n).2 / 2) = n := by
    rw [odd_split t _ hodd, ← ht]
  rw [e] at aenc aex
  unfold bracket
  refine ⟨aenc, ?_⟩
  intro hwidth
  have base := hex (by constructor <;> (cases b; simp)) (by simpa using hwidth)
  exact aex base base hwidth

end Feelite.RoundedPowerBracket
