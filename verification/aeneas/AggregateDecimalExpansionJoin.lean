import AggregateDecimalExpansionSpec

namespace Feelite.AggregateDecimalExpansion

open Aeneas Aeneas.Std
open AggregateDecimalExpansionSpec
open AggregateDigitStreamSpec (Words)
open DivisionCorePremises (wordsValue radix)

private theorem exact_iff {w v : Words} {r d t : U64} {i : Nat}
    (h : Expansion w r d i v t) :
    d.val ∣ numerator w r d * 10 ^ i ↔ t.val = 0 := by
  rw [h.value, numerator, Nat.dvd_add_right (dvd_mul_left d.val (wordsValue v.val))]
  exact ⟨fun div => Nat.eq_zero_of_dvd_of_lt div h.bound, fun e => e ▸ dvd_zero _⟩

private theorem stop_initial {w : Words} {r d : U64} {k j : Nat}
    (first : First (numerator w r d) d.val k j) (pos : 0 < j) : r.val ≠ 0 := by
  intro zero
  apply first.earlier 0 pos
  rw [pow_zero, Nat.mul_one, numerator, zero, Nat.add_zero]
  exact dvd_mul_left _ _

theorem composed (expand : ExpansionStatement) (first : FirstStatement)
    (carry : CarryStatement) (choice : ChoiceStatement) (reject : RejectionStatement) :
    Statement := by
  intro prem w r d e target hr ht k n room
  have hd : 0 < d.val := Nat.zero_lt_of_lt hr
  have small : d.val < radix := U64.lt_succ_max d
  by_cases possible : k ≤ 117 ∨ Terminates n d.val
  · right
    obtain ⟨j, spec⟩ := first n d.val k hd small possible
    have limit : j ≤ min k 117 := spec.limit
    have available : ∀ i, i ≤ j → i ≠ 0 → w.val.length + blocks i < Usize.max := by
      intro i le nonzero
      have enough := room (stop_initial spec (by omega))
      unfold blocks at *
      omega
    obtain ⟨v, t, run⟩ := expand prem w r d j hr (available j le_rfl)
    refine ⟨j, v, t, spec, run, ?_, ?_⟩
    · intro i hi
      obtain ⟨u, s, partialRun⟩ := expand prem w r d i hr (available i hi.le)
      exact ⟨u, s, partialRun, fun z => spec.earlier i hi ((exact_iff partialRun).mpr z)⟩
    · by_cases z : t.val = 0
      · left
        have le : j ≤ (e - target).toNat := le_trans limit (min_le_left ..)
        refine ⟨z, by omega, by omega, ?_⟩
        rw [run.value, numerator, z, Nat.add_zero]
      · right
        have stop : j = k := spec.stop.resolve_right (fun h => z ((exact_iff run).mp h))
        have nonzero : r.val ≠ 0 := by
          intro zero
          have isZero : j = 0 := Nat.eq_zero_of_not_pos (fun h => stop_initial spec h zero)
          apply z
          apply (exact_iff run).mp
          rw [isZero, pow_zero, Nat.mul_one, numerator, zero, Nat.add_zero]
          exact dvd_mul_left _ _
        have width : v.val.length ≤ w.val.length + blocks (min k 117) := by
          apply le_trans run.length
          unfold blocks
          omega
        obtain ⟨c, inc, decision, best⟩ := choice (wordsValue v.val) t d run.bound
        obtain ⟨out, applied, value, length⟩ := carry v inc (width.trans_lt (room nonzero))
        refine ⟨z, stop, c, inc, out, decision, applied, by omega, ?_⟩
        rw [← stop, run.value, value]
        exact best
  · have big : 117 < k := Nat.lt_of_not_ge fun h => possible (.inl h)
    have no : ¬ Terminates n d.val := fun h => possible (.inr h)
    exact .inl ⟨big, no, reject n d.val k hd small big no⟩

end Feelite.AggregateDecimalExpansion
