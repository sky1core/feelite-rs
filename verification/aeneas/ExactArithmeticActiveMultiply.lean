import ActiveLimbMultiplyOuter
import ExactDecimalArithmeticPremises

open Aeneas Aeneas.Std

namespace feelite_decnum

def MulActiveProductContract : Prop :=
  ∀ (a b out : Slice U64),
    a.val.length + b.val.length ≤ out.val.length →
    (∀ w ∈ out.val, w.val = 0) →
    ∃ r, fixed_exact.normalized.mul_active a b out = .ok r ∧
      r.val.length = out.val.length ∧ MulWords r.val = MulWords a.val * MulWords b.val

private theorem multiplyEight (hProduct : MulActiveProductContract)
    (a b out : Slice U64) (ha : a.val.length ≤ 4) (hb : b.val.length ≤ 4)
    (hout : out.val = List.replicate 8 0#u64) :
    ∃ r, fixed_exact.normalized.mul_active a b out = .ok r ∧
      r.val.length = 8 ∧ MulWords r.val = MulWords a.val * MulWords b.val := by
  have hlen : out.val.length = 8 := by rw [hout,List.length_replicate]
  have hzero : ∀ w ∈ out.val, w.val = 0 := by
    intro w hw
    rw [hout,List.mem_replicate] at hw
    rw [hw.2]
    rfl
  obtain ⟨r,hr,hlenr,hval⟩ := hProduct a b out (by omega) hzero
  exact ⟨r,hr,hlenr.trans hlen,hval⟩

theorem mulActiveExactArithmetic_of_product (hProduct : MulActiveProductContract) :
    Feelite.ExactDecimalArithmeticPremises.MulActivePremise fixed_exact.normalized.mul_active := by
  intro a b out ha hb hout
  exact multiplyEight hProduct a b out ha.1 hb.1 hout

theorem mulActiveExactArithmetic (hc : MulCarryContract) :
    Feelite.ExactDecimalArithmeticPremises.MulActivePremise fixed_exact.normalized.mul_active :=
  mulActiveExactArithmetic_of_product (mulActiveExact hc)

#print axioms mulActiveExactArithmetic
end feelite_decnum
