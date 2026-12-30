import AggregateDigitStreamSpec

namespace Feelite.AggregateDigitStreamChecks

open Aeneas Aeneas.Std
open AggregateDigitStreamSpec

private def empty : Words := ⟨Slice.from [] (by simp)⟩

private theorem space : empty.val.length < Usize.max := by
  change 0 < Usize.max
  scalar_tac

theorem rejects_constant_digit (r : Result (U64 × U64)) :
    ¬ Digits (fun _ _ => r) := by
  intro h
  obtain ⟨x, s, hx, _, _, a⟩ := h 0#u64 4#u128 (by decide) (by decide)
  obtain ⟨y, t, hy, _, _, b⟩ := h 1#u64 4#u128 (by decide) (by decide)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hx.symm.trans hy))
  exact (by decide : (0 : Nat) ≠ 10) (a.trans b.symm)

theorem rejects_constant_append (r : Result Words) :
    ¬ Append (fun _ _ => r) := by
  intro h
  obtain ⟨x, hx, a, _⟩ := h empty 0#u64 space (by decide)
  obtain ⟨y, hy, b, _⟩ := h empty 1#u64 space (by decide)
  have := Result.ok_injective (hx.symm.trans hy)
  subst y
  exact (by decide : (0 : Nat) ≠ 1) (a.symm.trans b)

theorem rejects_no_growth (f : AppendFn)
    (fixed : ∀ w x v, f w x = .ok v → v.val.length = w.val.length) : ¬ Append f := by
  intro h
  obtain ⟨v, run, _, len⟩ := h empty 1#u64 space (by decide)
  have := (fixed _ _ _ run).symm.trans len
  exact (by decide : (0 : Nat) ≠ 1) this

theorem terminating_exception :
    1 ∣ (1 : Nat) * 10 ^ 118 ∧
    ∃ c z : Nat, 10 ^ 118 = c * 10 ^ z ∧ c < DivisionCorePremises.capacity :=
  ⟨one_dvd _, 1, 118, (one_mul _).symm, by decide⟩

end Feelite.AggregateDigitStreamChecks

#print axioms Feelite.AggregateDigitStreamChecks.rejects_constant_digit
#print axioms Feelite.AggregateDigitStreamChecks.rejects_constant_append
#print axioms Feelite.AggregateDigitStreamChecks.rejects_no_growth
#print axioms Feelite.AggregateDigitStreamChecks.terminating_exception
