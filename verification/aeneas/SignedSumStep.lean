import Aeneas

namespace Feelite.SumDispatch

open Aeneas Aeneas.Std

def plusI64 : Prop :=
  ∀ a b : I64, I64.min ≤ a.val + b.val → a.val + b.val ≤ I64.max →
    ∃ c, (a + b : Result I64) = .ok c ∧ c.val = a.val + b.val

def plusI128 : Prop :=
  ∀ a b : I128, I128.min ≤ a.val + b.val → a.val + b.val ≤ I128.max →
    ∃ c, (a + b : Result I128) = .ok c ∧ c.val = a.val + b.val

private theorem signed_add {ty : IScalarTy} (a b : IScalar ty)
    (low : IScalar.min ty ≤ a.val + b.val) (high : a.val + b.val ≤ IScalar.max ty) :
    ∃ c, (a + b : Result (IScalar ty)) = .ok c ∧ c.val = a.val + b.val := by
  have h := IScalar.add_spec (x := a) (y := b) low high
  cases run : (a + b : Result (IScalar ty)) with
  | ret c => exact ⟨c, rfl, (WP.spec_ok c).mp (run ▸ h)⟩
  | vis _ _ => simp only [run, WP.spec_vis] at h
  | div => simp only [run, WP.spec_div] at h

theorem plusI64_holds : plusI64 := by
  intro a b low high
  exact signed_add a b (by simpa only [IScalar.min_IScalarTy_I64_eq]) (by simpa only [IScalar.max_IScalarTy_I64_eq])

theorem plusI128_holds : plusI128 := by
  intro a b low high
  exact signed_add a b (by simpa only [IScalar.min_IScalarTy_I128_eq]) (by simpa only [IScalar.max_IScalarTy_I128_eq])

end Feelite.SumDispatch
