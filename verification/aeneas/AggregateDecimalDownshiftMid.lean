import AggregateDecimalDownshiftSpec

namespace Feelite.AggregateDecimalDownshift

open AggregateDecimalDownshiftSpec
open Aeneas Aeneas.Std
open feelite_decnum.decimal_discard

private theorem below_top_correct (out : Discard) :
    out.below_top = .ok (out.sticky || decide (out.leading_two.val % 10 ≠ 0)) := by
  cases h : out.sticky <;>
    simp [Discard.below_top, h, core.num.U64.is_multiple_of, UScalar.is_multiple_of,
      Std.bind_ok, Bool.not_eq_true, Bool.beq_eq_decide_eq]

private theorem midpoint_from_digits (out : Discard) (sticky : Bool) :
    out.midpoint sticky = .ok (match compare out.leading_two.val 50 with
      | .eq => if sticky || out.sticky then .gt else .eq
      | order => order) := by
  obtain ⟨top, hTop, hTopVal⟩ := UScalar.div_spec out.leading_two (y := 10#u64) (by decide)
  change top.val = out.leading_two.val / 10 at hTopVal
  simp only [Discard.midpoint, Discard.top, hTop, Std.bind_ok, Std.lift,
    core.cmp.impls.OrdU64.cmp, hTopVal, show (5#u64).val = 5 from rfl]
  by_cases hlt : out.leading_two.val < 50
  · rw [Nat.compare_eq_lt.mpr (show out.leading_two.val / 10 < 5 by omega),
      Nat.compare_eq_lt.mpr hlt]
  · by_cases heq : out.leading_two.val = 50
    · rw [Nat.compare_eq_eq.mpr (show out.leading_two.val / 10 = 5 by omega),
        Nat.compare_eq_eq.mpr heq]
      cases sticky with
      | false => simp [below_top_correct, heq, Std.bind_ok, apply_ite Result.ok]
      | true => rfl
    · rw [Nat.compare_eq_gt.mpr (show 50 < out.leading_two.val by omega)]
      by_cases htop : out.leading_two.val / 10 = 5
      · have hmod : out.leading_two.val % 10 ≠ 0 := by omega
        rw [Nat.compare_eq_eq.mpr htop]
        cases sticky <;> simp [below_top_correct, hmod, Std.bind_ok]
      · rw [Nat.compare_eq_gt.mpr (show 5 < out.leading_two.val / 10 by omega)]

private theorem compare_midpoint (place u pair tail d r : Nat) (hr : r < d)
    (hTail : tail < 10 * place) (hDigits : 100 * u = pair * (10 * place) + tail) :
    (match compare pair 50 with
      | .eq => if r ≠ 0 ∨ tail ≠ 0 then .gt else .eq
      | order => order) = compare (2 * (d * u + r)) (d * (10 * place)) := by
  have hd : 0 < d := by omega
  have hHalf : d * (10 * place) = 2 * (d * (5 * place)) := by
    rw [Nat.mul_left_comm d 10 place, Nat.mul_left_comm d 5 place]
    omega
  rw [hHalf]
  by_cases hlt : pair < 50
  · have hPair := Nat.mul_le_mul_right (10 * place) (show pair ≤ 49 by omega)
    have hu : u + 1 ≤ 5 * place := by omega
    have hGap := Nat.mul_le_mul_left d hu
    rw [Nat.mul_add, Nat.mul_one] at hGap
    rw [Nat.compare_eq_lt.mpr hlt]
    exact (Nat.compare_eq_lt.mpr (by omega)).symm
  · by_cases heq : pair = 50
    · rw [Nat.compare_eq_eq.mpr heq]
      rw [heq] at hDigits
      by_cases hAbove : r ≠ 0 ∨ tail ≠ 0
      · rw [ite_eq_left hAbove]
        have hLower := Nat.mul_le_mul_left d (show 5 * place ≤ u by omega)
        have hStrict : d * (5 * place) < d * u + r := by
          rcases hAbove with hr0 | ht0
          · omega
          · have hu : 5 * place < u := by omega
            have h := Nat.mul_lt_mul_of_pos_left hu hd
            omega
        exact (Nat.compare_eq_gt.mpr (by omega)).symm
      · rw [ite_eq_right hAbove]
        have hr0 : r = 0 := by omega
        have ht0 : tail = 0 := by omega
        have hu : u = 5 * place := by omega
        simp [hu, hr0]
    · have hPair := Nat.mul_le_mul_right (10 * place) (show 51 ≤ pair by omega)
      have hu : 5 * place < u := by omega
      have hStrict := Nat.mul_lt_mul_of_pos_left hu hd
      rw [Nat.compare_eq_gt.mpr (show 50 < pair by omega)]
      exact (Nat.compare_eq_gt.mpr (by omega)).symm

theorem nonzeroFromLeading {dropped : Discard} {k u : Nat}
    (lead : Leading k u dropped.leading_two.val dropped.sticky) :
    dropped.nonzero = .ok (decide (u ≠ 0)) := by
  obtain ⟨tail, scaled, _, sticky⟩ := lead
  unfold Discard.nonzero
  by_cases zero : dropped.leading_two = 0#u64
  · have same : tail ≠ 0 ↔ u ≠ 0 := by
      rw [zero, show (0#u64).val = 0 from rfl, Nat.zero_mul] at scaled
      omega
    simp [zero, sticky, same]
  · have pos : 0 < dropped.leading_two.val :=
      Nat.pos_of_ne_zero (fun h => zero ((UScalar.eq_equiv ..).mpr h))
    have large : 0 < dropped.leading_two.val * 10 ^ k + tail :=
      Nat.add_pos_left (Nat.mul_pos pos (Nat.pow_pos (by decide))) _
    have nz : u ≠ 0 := by omega
    simp [zero, nz]

theorem midpoint : MidpointStatement := by
  intro out k u d r hk _ hr hLeading
  obtain ⟨tail, hDigits, hTail, hSticky⟩ := hLeading
  have hPower : (10 : Nat) ^ k = 10 * 10 ^ (k - 1) := by
    calc
      10 ^ k = 10 ^ (k - 1 + 1) := congrArg (fun n : Nat => 10 ^ n) (by omega)
      _ = 10 * 10 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [midpoint_from_digits, hSticky, hPower]
  rw [hPower] at hDigits hTail
  exact congrArg Result.ok (by
    simpa only [← Bool.decide_or, decide_eq_true_eq] using
      compare_midpoint (10 ^ (k - 1)) u out.leading_two.val tail d r hr hTail hDigits)

end Feelite.AggregateDecimalDownshift
