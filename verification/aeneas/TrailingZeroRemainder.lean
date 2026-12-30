import TrailingZeroWords

namespace Feelite.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionProof
open DecimalNormalizeExtract.decimal_factors

abbrev WordState := U64 × U32

/-- `out.1` is `original` without its `out.2` trailing decimal zeros. -/
structure StrippedWord (original : Nat) (out : WordState) : Prop where
  bound : out.2.val < 19
  positive : 0 < out.1.val
  stopped : out.1.val % 10 ≠ 0
  value : out.1.val * 10 ^ out.2.val = original

private theorem places_lt {r p original bound : Nat} (hr : 0 < r)
    (hval : r * 10 ^ p = original) (hsmall : original < 10 ^ bound) : p < bound := by
  by_contra! hp
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) hp
  have hmul := Nat.le_mul_of_pos_left (10 ^ p) hr
  omega

private def BoundedWordInvariant (original : Nat) (limit : U64) (s : WordState) : Prop :=
  s.2.val ≤ limit.val ∧ (s.1.val = 0 → s.2.val = 0) ∧ s.1.val * 10 ^ s.2.val = original

private theorem strip_u64_bounded (r limit : U64) :
    strip_u64_trailing_zeros r limit ⦃ out =>
      BoundedWordInvariant r.val limit out ∧
      (out.2.val < limit.val → out.1.val % 10 = 0 → r.val = 0) ⦄ := by
  unfold strip_u64_trailing_zeros strip_u64_trailing_zeros_loop
  refine loop.spec_decr_nat (fun s : WordState => s.1.val)
    (BoundedWordInvariant r.val limit) _
    (fun s => strip_u64_trailing_zeros_loop.body limit s.1 s.2) (r, 0#u32) ?_ ?_
  · intro ⟨rem, places⟩ inv
    obtain ⟨within, wasZero, value⟩ := inv
    change places.val ≤ limit.val at within
    change rem.val = 0 → places.val = 0 at wasZero
    change rem.val * 10 ^ places.val = r.val at value
    unfold strip_u64_trailing_zeros_loop.body core.num.U64.is_multiple_of UScalar.is_multiple_of
    simp only [Std.lift, Std.bind_ok, show (10#u64).val = 10 from rfl, beq_iff_eq]
    by_cases below : core.convert.num.FromU64U32.from places < limit
    · rw [ite_eq_left below]
      by_cases zero : rem = 0#u64
      · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨⟨by simpa only [zero] using within, by simpa only [zero] using wasZero,
          by simpa only [zero] using value⟩, by simp [← value, zero]⟩
      · have nz : (rem != 0#u64) = true := bne_iff_ne.mpr zero
        simp only [nz, ↓reduceIte]
        by_cases h : rem.val % 10 = 0
        · rw [ite_eq_left h]
          have pos : 0 < rem.val := Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))
          have small : places.val < 20 :=
            places_lt pos value ((U64.lt_succ_max r).trans_le (by decide))
          obtain ⟨q, runq, qval⟩ := UScalar.div_spec rem (y := 10#u64) (by decide)
          obtain ⟨p, runp, pval⟩ := checked
            (UScalar.add_spec (x := places) (y := 1#u32) (by
              rw [show (1#u32).val = 1 from rfl, UScalar.max_U32_eq]
              omega))
          rw [runq, Std.bind_ok, runp, Std.bind_ok, WP.spec_ok]
          have hexact : q.val * 10 = rem.val := by
            change q.val = rem.val / 10 at qval
            rw [qval, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
          have qpos : 0 < q.val := by omega
          change p.val = places.val + 1 at pval
          change (core.convert.num.FromU64U32.from places).val < limit.val at below
          rw [core.convert.num.FromU64U32.from_val_eq] at below
          refine ⟨⟨by change p.val ≤ limit.val; omega, fun eq => (Nat.ne_of_gt qpos eq).elim, ?_⟩,
            by change q.val < rem.val; omega⟩
          change q.val * 10 ^ p.val = r.val
          rw [pval, pow_succ', ← mul_assoc, hexact, value]
        · rw [ite_eq_right h, WP.spec_ok]
          exact ⟨⟨within, wasZero, value⟩, fun _ eq => (h eq).elim⟩
    · rw [ite_eq_right below, WP.spec_ok]
      change ¬ (core.convert.num.FromU64U32.from places).val < limit.val at below
      rw [core.convert.num.FromU64U32.from_val_eq] at below
      exact ⟨⟨within, wasZero, value⟩, fun lt _ => (below lt).elim⟩
  · exact ⟨Nat.zero_le _, fun _ => rfl, by change r.val * 10 ^ 0 = r.val; simp⟩

theorem strip_word_trailing_zeros_correct (r : U64) (hr : 0 < r.val) (hsmall : r.val < 10 ^ 19) :
    strip_word_trailing_zeros r ⦃ out => StrippedWord r.val out ⦄ := by
  have nonzero : (r != 0#u64) = true := bne_iff_ne.mpr
    (fun eq => Nat.ne_of_gt hr (congrArg UScalar.val eq))
  unfold strip_word_trailing_zeros
  simp only [nonzero, massert, ite_true, Std.bind_ok]
  obtain ⟨out, run, ⟨_, _, value⟩, stops⟩ := checked (strip_u64_bounded r core.num.U64.MAX)
  have pos : 0 < out.1.val := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at value
    omega
  have p := places_lt pos value hsmall
  have lt : out.2.val < core.num.U64.MAX.val := by
    change out.2.val < 2 ^ 64 - 1
    omega
  rw [run, WP.spec_ok]
  exact ⟨p, pos, fun h => Nat.ne_of_gt hr (stops lt h), value⟩

#print axioms strip_word_trailing_zeros_correct

open Feelite.DivisionCorePremises

theorem strip_u64_correct :
    ScalarPaddingPremise (fun n : U64 => n.val)
      feelite_decnum.decimal_factors.strip_u64_trailing_zeros := by
  intro r limit
  obtain ⟨⟨out, removed⟩, run, ⟨within, zeroCount, value⟩, stopped⟩ :=
    checked (strip_u64_bounded r limit)
  have small : removed.val < 20 := by
    by_cases zero : out.val = 0
    · rw [zeroCount zero]
      decide
    · exact places_lt (Nat.pos_of_ne_zero zero) value
        ((U64.lt_succ_max r).trans_le (by decide))
  refine ⟨out, removed, run, within, by omega, value.symm, ?_, ?_⟩
  · intro zero
    apply zeroCount
    change r.val = 0 at zero
    rw [zero, mul_eq_zero] at value
    exact value.resolve_right (pow_ne_zero _ (by decide))
  · exact fun nonzero count h => nonzero (stopped count h)

#print axioms strip_u64_correct

theorem partial_remove {n q r k p tail : Nat}
    (division : n = q * 10 ^ k + r) (r_bound : r < 10 ^ k)
    (r_repr : r = tail * 10 ^ p) (tail_pos : 0 < tail) (tail_nonzero : tail % 10 ≠ 0) :
    p < k ∧ n % 10 ^ p = 0 ∧ (n / 10 ^ p) % 10 ≠ 0 := by
  have hp : p < k := by
    by_contra! h
    have i := Nat.pow_le_pow_right (by decide : 0 < 10) h
    have j := Nat.le_mul_of_pos_left (10 ^ p) tail_pos
    omega
  have dpos : 0 < k - p := by omega
  have triv : 10 ^ k = 10 ^ (k - p) * 10 ^ p := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hp)]
  generalize qs_eq : q * 10 ^ (k - p) + tail = qs
  have n_eq : n = qs * 10 ^ p := by
    rw [← qs_eq, Nat.add_mul, Nat.mul_assoc, ← triv, ← r_repr, ← division]
  have q_computed : n / 10 ^ p = qs := by
    rw [n_eq, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  have pd : 10 ∣ 10 ^ (k - p) := dvd_pow_self 10 (by omega)
  have qp : (q * 10 ^ (k - p)) % 10 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right pd q)
  refine ⟨hp, ?_, ?_⟩
  · rw [n_eq, Nat.mul_mod_left]
  · rw [q_computed, ← qs_eq, Nat.add_mod, qp, Nat.zero_add, Nat.mod_mod]
    exact tail_nonzero

theorem low_limb_stops {word : U64} {rest : List U64} (h : word.val % 2 ≠ 0) :
    wordsValue (word :: rest) % 10 ≠ 0 := by
  intro impossible
  have even : 2 ∣ wordsValue (word :: rest) :=
    dvd_trans (by decide : 2 ∣ 10) (Nat.dvd_of_mod_eq_zero impossible)
  have radixEven : radix % 2 = 0 := by rfl
  have ev := Nat.mod_eq_zero_of_dvd even
  rw [words_cons, Nat.add_mod, Nat.mul_mod, radixEven, Nat.zero_mul, Nat.zero_mod,
    Nat.add_zero, Nat.mod_mod] at ev
  exact h ev

theorem exact_remove_decreases {n q k : Nat} (h : n = q * 10 ^ k)
    (hpos : 0 < n) (hk : 0 < k) : 0 < q ∧ q < n := by
  have qpos : 0 < q := by
    by_contra! zero
    have z : q = 0 := by omega
    simp [z] at h
    omega
  have pk : 1 < 10 ^ k := by
    simpa using (Nat.pow_lt_pow_right (by decide : 1 < 10) hk)
  have hmul := Nat.mul_le_mul_left q (show 2 ≤ 10 ^ k by omega)
  exact ⟨qpos, by omega⟩

#print axioms partial_remove
#print axioms low_limb_stops
#print axioms exact_remove_decreases
end Feelite.TrailingZeros
