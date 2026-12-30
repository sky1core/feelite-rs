import AggregateDecimalDownshiftSpec

namespace Feelite.AggregateDecimalDownshift

open Aeneas Aeneas.Std
open DivisionProof (checked)

theorem last_remainder (r split : U64) (h : 0 < split.val) (k : U32)
    (hr : r.val < 10 ^ k.val) :
    ∃ (i m leading : U64) (flag : Bool),
      (r / split : Result U64) = .ok i ∧
      (if k = 1#u32 then .ok 10#u64 else .ok 1#u64 : Result U64) = .ok m ∧
      (i * m : Result U64) = .ok leading ∧
      core.num.U64.is_multiple_of r split = .ok flag ∧
      leading.val = r.val / split.val * (if k.val = 1 then 10 else 1) ∧
      decide (¬ flag = true) = decide (r.val % split.val ≠ 0) := by
  obtain ⟨i, hi, hiv⟩ := UScalar.div_spec r h.ne'
  let m : U64 := if k = 1#u32 then 10#u64 else 1#u64
  have hm : m.val = if k.val = 1 then 10 else 1 := by
    unfold m
    by_cases he : k = 1#u32
    · subst k
      rfl
    · have hv : k.val ≠ 1 := fun h => he ((UScalar.eq_equiv _ _).2 h)
      rw [ite_eq_right he, ite_eq_right hv]
      rfl
  have fits : i.val * m.val ≤ U64.max := by
    rw [hm]
    split
    · rename_i hk
      rw [hk, pow_one] at hr
      have hi' : i.val ≤ r.val := hiv ▸ Nat.div_le_self _ _
      have bound : i.val * 10 ≤ 18446744073709551615 := by omega
      scalar_tac
    · have := U64.le_max i
      scalar_tac
  obtain ⟨l, hl, hlv⟩ := checked (U64.mul_spec (x := i) (y := m) fits)
  obtain ⟨flag, hf, hfv⟩ := checked (core.num.U64.is_multiple_of.spec r split)
  refine ⟨i, m, l, flag, hi, ?_, hl, hf, ?_, ?_⟩
  · unfold m
    split <;> rfl
  · rw [hlv, hiv, hm]
  · rw [decide_eq_decide]
    exact not_congr (Iff.of_eq hfv)

end Feelite.AggregateDecimalDownshift
