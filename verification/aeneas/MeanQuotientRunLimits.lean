import MeanQuotientRunLoop
import MeanQuotientRunShape
import DivisionLimbQuotientNarrow
import DivisionFinish

namespace Feelite.MeanQuotientRun

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue radix capacity)
open DivisionProof (coefficient_at_finer_exponent)
open DivisionSpec (FitsStorage decimalValue)
open AggregateDecimalDownshiftSpec (Nearest signed rounded)
open AggregateDecimalExpansionSpec (Applied numerator)
open MeanQuotientSpec (ticks)
open MeanQuotientRunSpec
open DivisionLimbQuotientNarrow (IterCmpPremise)
open DecimalNormalization (NonzeroEnd)
open feelite_decnum
open feelite_decnum.fixed_division.mean_quotient
open private signed_natAbs from MeanQuotientRefusal

theorem coefficient_run (c : AggregateDecimalDownshiftSpec.Contracts) (cmp : IterCmpPremise) (w : Buffer)
    (inc : Bool) :
    round.automatic_coefficient_fits (alloc.vec.Vec.deref w) inc =
      ok (decide (rounded (wordsValue w.val) inc < 10 ^ 76)) := by
  obtain ⟨u, used, trimmed⟩ := AggregateDecimalDownshift.used_correct c (alloc.vec.Vec.deref w)
  rw [DivisionProof.automatic_coefficient_correct _ _ used trimmed (DivisionLimbQuotientNarrow.compare_four cmp)]
  have data : (alloc.vec.Vec.deref w).val = w.val := by simp [alloc.vec.Vec.deref]
  rw [data]
  cases inc <;> simp [rounded]

theorem carry_run {v out : Buffer} {inc : Bool} (applied : Applied v inc out) (target : I64)
    (negative : Bool) : carryFinish v inc target negative = finish out target negative := by
  unfold carryFinish
  unfold Applied at applied
  cases inc with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at applied ⊢
    simp only [Std.bind_ok, applied]
  | true =>
    simp only [ite_true] at applied ⊢
    obtain ⟨carry, s, run, last⟩ := applied
    simp only [Std.lift, alloc.vec.Vec.deref_mut, run, Std.bind_ok, Std.uncurry_apply_pair]
    cases carry with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at last ⊢
      simp only [Std.bind_ok, last]
    | true =>
      simp only [ite_true] at last ⊢
      simp only [last, Std.bind_ok]

theorem checked_run (c : AggregateDecimalDownshiftSpec.Contracts) (cmp : IterCmpPremise) (v : Buffer)
    (inc : Bool) (target : I64) (negative : Bool) :
    checkedFinish v inc target negative =
      if rounded (wordsValue v.val) inc < 10 ^ 76 then carryFinish v inc target negative
      else ok (.Err .Unrepresentable) := by
  unfold checkedFinish
  simp only [coefficient_run c cmp, Std.bind_ok, decide_eq_true_iff]

theorem reserve_run (p : Premises) (v : Buffer) (r : U64) (e t : I64)
    (room : v.val.length * 8 ≤ Isize.max) : reserve v r e t = ok v := by
  have sub : (core.num.Usize.saturating_sub 5#usize (alloc.vec.Vec.len v)).val =
      5 - v.val.length := by
    change (max 0 (5 - v.val.length)) % 2 ^ UScalarTy.Usize.numBits = _
    rw [Nat.zero_max, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (5#usize).hBounds
  have enough : 40 ≤ Isize.max := by scalar_tac
  unfold reserve
  split
  · split
    · simp only [Std.lift, Std.bind_ok]
      exact p.buffer.reserve _ _ (by rw [sub]; omega)
    · rfl
  · rfl

theorem wide_value {v : Buffer} (trimmed : NonzeroEnd v.val) (width : 4 < v.val.length) :
    capacity ≤ wordsValue v.val := by
  rw [MeanAccumulatorTrim.nonzeroEnd_iff] at trimmed
  rcases trimmed with empty | large
  · rw [empty] at width
    contradiction
  · have h : 4 ≤ v.val.length - 1 := by omega
    exact le_trans (show capacity ≤ radix ^ 4 by decide)
      ((Nat.pow_le_pow_right (by decide) h).trans large)

theorem wide_failure {q r d k : Nat} (large : capacity ≤ q) (nz : r ≠ 0) (less : r < d)
    (t : Int) (negative : Bool) :
    roundedAt ((q * d + r) * 10 ^ k) d t negative (ok (.Err .Unrepresentable)) := by
  let n := (q * d + r) * 10 ^ k
  let y := rounded (n / d) (AggregateDecimalDownshiftSpec.up (n / d) (n % d) d)
  have pos := Nat.zero_lt_of_lt less
  have lower : q * 10 ^ k ≤ y := by
    have estimate : q * 10 ^ k ≤ n / d := by
      rw [Nat.le_div_iff_mul_le pos, mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    unfold y rounded
    split <;> omega
  have limit := (Nat.mul_le_mul_right (10 ^ k) large).trans lower
  have lower' : capacity ≤ y :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (10 : Nat) ^ k)) limit
  have near := AggregateDecimalDownshift.nearest (n / d) (n % d) d (Nat.mod_lt n pos)
  refine ⟨y, by simpa only [Nat.div_add_mod'] using near, Or.inr ⟨?_, rfl⟩⟩
  by_cases exact_ : n = y * d
  · right
    rintro ⟨c, f, width, _, eq⟩
    change c.natAbs < capacity at width
    have ten : (10 : Int).natAbs = 10 := by decide
    rcases le_total t f with le | le
    · have factors : y = c.natAbs * 10 ^ (f - t).toNat := by
        simpa only [Int.natAbs_mul, Int.natAbs_pow, signed_natAbs, ten] using
          congrArg Int.natAbs (coefficient_at_finer_exponent le eq.symm)
      have smaller : k < (f - t).toNat := by
        by_contra! h
        have lt := Nat.mul_lt_mul_of_pos_right width (by positivity : 0 < (10 : Nat) ^ k)
        rw [factors] at limit
        exact not_lt_of_ge limit ((Nat.mul_le_mul_left c.natAbs
          (Nat.pow_le_pow_right (by decide) h)).trans_lt lt)
      obtain ⟨z, hz⟩ := (show 10 ^ k ∣ y from by
        rw [factors]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ smaller.le) _)
      have cancel : q * d + r = z * d := by
        apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (10 : Nat) ^ k)
        rw [show (q * d + r) * 10 ^ k = y * d from exact_, hz]
        ring
      have mod := congrArg (· % d) cancel
      simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt less] at mod
      exact nz mod
    · have factors : c.natAbs = y * 10 ^ (t - f).toNat := by
        simpa only [Int.natAbs_mul, Int.natAbs_pow, signed_natAbs, ten] using
          congrArg Int.natAbs (coefficient_at_finer_exponent le eq)
      rw [factors] at width
      exact (not_le_of_gt width) (lower'.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · left
    exact fun fit => fit.elim exact_ (not_lt_of_ge ((show 10 ^ 76 ≤ capacity by decide).trans lower'))

end Feelite.MeanQuotientRun
