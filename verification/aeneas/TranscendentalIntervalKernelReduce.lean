import TranscendentalIntervalKernelSpec
import DivisionWordProofs

/-!
The range-reduction loop of `decimal_exp`: repeated subtraction of the `ln 10` interval
while the lower endpoint is at least the upper endpoint of `ln 10`.
-/

namespace Feelite.TranscendentalIntervalKernelReduce

open Aeneas Aeneas.Std
open DivisionProof (checked)
open TranscendentalIntervalKernelMath
open TranscendentalIntervalKernelSpec
open feelite_decnum
open feelite_decnum.fixed_exp_log

/-- Conclusions of the word-level statements used by the reduction loop. -/
structure ReduceOps : Prop where
  minus : ∀ a b : Interval, ∃ r, a.nonnegative_minus b = .ok r ∧
    toNI r = TranscendentalIntervalKernelMath.minus (toNI a) (toNI b)
  compare : ∀ a b : W7, payload.compare_equal_width core.cmp.OrdU64 a.to_slice b.to_slice =
    .ok (compare (V a) (V b))
  isGe : IsGe core.cmp.Ordering.is_ge

abbrev State := Interval × I128

theorem reduce_loop (w : ReduceOps) (x ln10 : Interval)
    (hpos : 0 < V ln10.hi) (hl : V ln10.lo ≤ V ln10.hi)
    (hsmall : V x.lo < 1000 * V ln10.hi) :
    ∃ (k : ℕ) (lo hi : W7) (decade : I128),
      decimal_exp_loop x ln10 0#i128 = .ok (lo, hi, decade) ∧ decade.val = k ∧
      k * V ln10.hi ≤ V x.lo ∧ V lo = V x.lo - k * V ln10.hi ∧
      V hi = V x.hi - k * V ln10.lo ∧ V lo < V ln10.hi := by
  let inv (st : State) : Prop :=
    ∃ k : ℕ, st.2.val = k ∧ k * V ln10.hi ≤ V x.lo ∧
      V st.1.lo = V x.lo - k * V ln10.hi ∧ V st.1.hi = V x.hi - k * V ln10.lo
  let post (r : W7 × W7 × I128) : Prop :=
    ∃ k : ℕ, r.2.2.val = k ∧ k * V ln10.hi ≤ V x.lo ∧
      V r.1 = V x.lo - k * V ln10.hi ∧ V r.2.1 = V x.hi - k * V ln10.lo ∧
      V r.1 < V ln10.hi
  have main : decimal_exp_loop x ln10 0#i128 ⦃ post ⦄ := by
    unfold decimal_exp_loop
    apply loop.spec_decr_nat (fun st : State => V st.1.lo) inv post
    · rintro ⟨xc, dc⟩ ⟨k, hk, hle, hlo, hhi⟩
      simp only at hk hle hlo hhi
      unfold decimal_exp_loop.body
      have hcmp := w.compare xc.lo ln10.hi
      have hge := w.isGe (compare (V xc.lo) (V ln10.hi))
      simp only [lift, Std.bind_ok, hcmp, hge]
      by_cases hlt : V xc.lo < V ln10.hi
      · have hc : compare (V xc.lo) (V ln10.hi) = .lt := Nat.compare_eq_lt.mpr hlt
        simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          WP.spec_ok]
        exact ⟨k, hk, hle, hlo, hhi, hlt⟩
      · have hc : compare (V xc.lo) (V ln10.hi) ≠ .lt := by
          intro h; exact hlt (Nat.compare_eq_lt.mp h)
        simp only [ne_eq, hc, not_false_eq_true, decide_true, ↓reduceIte]
        obtain ⟨x1, hx1, hx1v⟩ := w.minus xc ln10
        have hkb : k < 1000 := by
          by_contra hcon
          have : 1000 * V ln10.hi ≤ k * V ln10.hi := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨d1, hd1, hd1v⟩ := checked (I128.add_spec (x := dc) (y := 1#i128)
          (by scalar_tac) (by scalar_tac))
        show (do
          let x2 ← xc.nonnegative_minus ln10
          let d2 ← dc + 1#i128
          Result.ok (ControlFlow.cont (x2, d2))) ⦃ _ ⦄
        rw [hx1, Std.bind_ok, hd1, Std.bind_ok, WP.spec_ok]
        have e1 : V x1.lo = V xc.lo - V ln10.hi := congrArg NI.lo hx1v
        have e2 : V x1.hi = V xc.hi - V ln10.lo := congrArg NI.hi hx1v
        have hge' : V ln10.hi ≤ V xc.lo := Nat.le_of_not_lt hlt
        have hmul : (k + 1) * V ln10.hi = k * V ln10.hi + V ln10.hi := by ring
        have hmul2 : (k + 1) * V ln10.lo = k * V ln10.lo + V ln10.lo := by ring
        refine ⟨⟨k + 1, ?_, ?_, ?_, ?_⟩, ?_⟩
        · show d1.val = ((k + 1 : ℕ) : Int)
          rw [hd1v, hk]; simp
        · show (k + 1) * V ln10.hi ≤ V x.lo
          omega
        · show V x1.lo = V x.lo - (k + 1) * V ln10.hi
          omega
        · show V x1.hi = V x.hi - (k + 1) * V ln10.lo
          omega
        · show V x1.lo < V xc.lo
          omega
    · refine ⟨0, rfl, ?_, ?_, ?_⟩
      · omega
      · show V x.lo = V x.lo - 0 * V ln10.hi
        omega
      · show V x.hi = V x.hi - 0 * V ln10.lo
        omega
  obtain ⟨⟨lo, hi, decade⟩, hrun, k, hk, hle, hlo, hhi, hlt⟩ := checked main
  exact ⟨k, lo, hi, decade, hrun, hk, hle, hlo, hhi, hlt⟩

#print axioms reduce_loop

end Feelite.TranscendentalIntervalKernelReduce
