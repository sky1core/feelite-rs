import LogIntervalKernelSpec
import TranscendentalIntervalBasic

namespace Feelite.LogIntervalKernelLoop

open Aeneas Aeneas.Std
open DivisionProof (checked)
open TranscendentalIntervalKernelMath (U U_pos)
open TranscendentalIntervalKernelSpec
open LogIntervalKernelMath (Halved halved_zero halved_step halved_count)
open LogIntervalKernelSpec (HalveStatement)
open feelite_decnum.fixed_exp_log

private theorem halveLoop :
    HalveStatement (fun m two twos =>
      loop (fun (mantissa, count) => log_interval_loop0.body two mantissa count) (m, twos)) := by
  intro comparison isGe divide m two htwo hexact hlo hhi
  let initial := (⟨V m.lo, V m.lo⟩ : TranscendentalIntervalKernelMath.NI)
  let inv (state : Interval × U64) : Prop :=
    Halved initial (toNI state.1) state.2.val
  let post (out : W7 × W7 × U64) : Prop :=
    Halved initial ⟨V out.1, V out.2.1⟩ out.2.2.val ∧ V out.1 < 2 * U
  have room : 10 * U + 3 ≤ cap := by
    unfold U cap DivisionCorePremises.radix
    decide +kernel
  have run : loop (fun (mantissa, count) => log_interval_loop0.body two mantissa count)
      (m, 0#u64) ⦃ post ⦄ := by
    apply loop.spec_decr_nat (fun state : Interval × U64 => V state.1.lo) inv post
    · rintro ⟨mantissa, count⟩ h
      change Halved initial (toNI mantissa) count.val at h
      have compareRun := TranscendentalIntervalBasic.compare comparison mantissa.lo two
      have geRun := isGe (compare (V mantissa.lo) (V two))
      simp only [log_interval_loop0.body, Std.lift, Std.bind_ok, compareRun, geRun]
      by_cases below : V mantissa.lo < V two
      · have order := Nat.compare_eq_lt.mpr below
        simp only [order, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, WP.spec_ok]
        exact ⟨h, htwo ▸ below⟩
      · have order : compare (V mantissa.lo) (V two) ≠ .lt :=
          fun eq => below (Nat.compare_eq_lt.mp eq)
        simp only [decide_eq_true order, ite_true]
        have ge : 2 * U ≤ (toNI mantissa).lo := by
          change 2 * U ≤ V mantissa.lo
          rw [← htwo]
          exact Nat.le_of_not_gt below
        have lowerBound : V mantissa.lo ≤ V m.lo := calc
          V mantissa.lo = V mantissa.lo * 1 := (Nat.mul_one _).symm
          _ ≤ V mantissa.lo * 2 ^ count.val :=
            Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
          _ ≤ V m.lo := h.count
        have width : V mantissa.hi ≤ V mantissa.lo + 2 := h.width
        obtain ⟨next, nextRun, nextValue⟩ :=
          TranscendentalIntervalBasic.dividedByWord divide mantissa 2#u64 (by decide) (by omega)
        have nextHalved : Halved initial (toNI next) (count.val + 1) := by
          rw [nextValue]
          exact halved_step h ge
        have countBound := halved_count h (show initial.lo < 10 * U from hhi)
        obtain ⟨count', countRun, countValue⟩ := checked
          (U64.add_spec (x := count) (y := 1#u64) (by scalar_tac))
        rw [nextRun, Std.bind_ok, countRun, Std.bind_ok, WP.spec_ok]
        change Halved initial (toNI next) count'.val ∧ V next.lo < V mantissa.lo
        refine ⟨?_, ?_⟩
        · simpa only [countValue, show (1#u64).val = 1 from rfl] using nextHalved
        · have half : V next.lo = V mantissa.lo / 2 :=
            congrArg TranscendentalIntervalKernelMath.NI.lo nextValue
          have positive : 0 < V mantissa.lo := Nat.lt_of_lt_of_le U_pos h.lo
          omega
    · change Halved initial ⟨V m.lo, V m.hi⟩ 0
      rw [hexact]
      exact halved_zero hlo
  obtain ⟨⟨lo, hi, twos⟩, returned, invariant, below⟩ := checked run
  exact ⟨lo, hi, twos, returned, invariant, below⟩

theorem halve1 : HalveStatement log_interval_loop1 := halveLoop

theorem halve2 : HalveStatement log_interval_loop2 := halveLoop

#print axioms halve1
#print axioms halve2

end Feelite.LogIntervalKernelLoop
