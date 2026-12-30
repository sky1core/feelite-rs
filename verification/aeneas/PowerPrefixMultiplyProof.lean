import PowerPrefixMultiplyOuter
import PowerPrefixMultiplyCarry

namespace Feelite.PowerPrefixMultiply

open Aeneas Aeneas.Std Result
open PowerPrefixMultiplySpec
open feelite_decnum.rounded_power

private theorem product_bounds {a b : Digits} (ha : Positive a) (hb : Positive b)
    {k : Nat} (hk : k = a.val.length + b.val.length - 1) :
    10 ^ (k - 1) ≤ value a * value b ∧ value a * value b < 10 ^ (k + 1) := by
  obtain ⟨la, ua⟩ := decimal_bounds ha
  obtain ⟨lb, ub⟩ := decimal_bounds hb
  have hla := ha.1
  have hlb := hb.1
  constructor
  · rw [show k - 1 = a.val.length - 1 + (b.val.length - 1) by omega, pow_add]
    exact Nat.mul_le_mul la lb
  · rw [show k + 1 = a.val.length + b.val.length by omega, pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ua.le)
      (Nat.mul_lt_mul_of_pos_left ub (Nat.pow_pos (by decide)))

private theorem nonempty {a : Digits} (h : Positive a) :
    core.slice.Slice.is_empty a = ok false := by
  have hn : a.length ≠ 0 := Nat.ne_of_gt h.1
  simp only [core.slice.Slice.is_empty, decide_eq_false hn]

theorem multiply_prefix_correct : PowerPrefixMultiplySpec.Statement := by
  intro a b ring h
  have ha := h.left.1
  have hb := h.right.1
  obtain ⟨size, hs, hv⟩ := result_ok (Usize.add_spec (x := a.len) (y := b.len)
    (by simpa using h.position))
  change size.val = a.val.length + b.val.length at hv
  obtain ⟨m, hm, hm', _⟩ := result_ok (Usize.sub_spec (x := size) (y := 1#usize)
    (by change 1 ≤ size.val; omega))
  have hdiag : m.val = a.val.length + b.val.length - 1 := by simp [hm', hv]
  obtain ⟨⟨xs, carry, lost, k⟩, houter, hk, low, hp, heq⟩ :=
    outer_correct h ring.len m (by simp) hdiag
  change k.val = m.val at hk
  have hw := h.position
  obtain ⟨hl, hu⟩ := product_bounds h.left h.right (hk.trans hdiag)
  obtain ⟨ys, flag, n, hfinal, hcorrect⟩ :=
    carry_correct (p := ring.len) (k := k) (carry := carry)
      (by simpa using h.space) hp (by omega) (by omega) heq hl hu
  refine ⟨n, flag, ys, ?_, by simpa using hcorrect⟩
  simp only [multiply_prefix, nonempty h.left, nonempty h.right, bind_ok, massert,
    Bool.false_eq_true, not_false_eq_true, ↓reduceIte, hs, hm, houter, uncurry_apply_pair, hfinal]

end Feelite.PowerPrefixMultiply

#print axioms Feelite.PowerPrefixMultiply.multiply_prefix_correct
