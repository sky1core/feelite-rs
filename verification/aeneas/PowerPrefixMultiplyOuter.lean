import PowerPrefixMultiplyInner
import PowerPrefixMultiplySteps
import PowerPrefixMultiplyMath
import PowerPrefixMultiplyRing

namespace Feelite.PowerPrefixMultiply

open Aeneas Aeneas.Std Result ControlFlow
open PowerPrefixMultiplySpec
open feelite_decnum.rounded_power

private theorem next_sum {a b : Digits} {k low c : Nat}
    (h : low + c * 10 ^ k = partialProduct a b k) :
    low + (c + diagonal a b k) % 10 * 10 ^ k +
      (c + diagonal a b k) / 10 * 10 ^ (k + 1) = partialProduct a b (k + 1) := by
  let t := c + diagonal a b k
  have hstep : t % 10 * 10 ^ k + t / 10 * 10 ^ (k + 1) = t * 10 ^ k := by
    rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm (t / 10) 10, ← Nat.add_mul, Nat.mod_add_div]
  rw [Nat.add_assoc, hstep]
  unfold t
  rw [Nat.add_mul, ← Nat.add_assoc, h, partialProduct, partialProduct, Finset.sum_range_succ]

theorem outer_correct {a b ring : Digits} (h : Inputs a b ring) (p m : Usize)
    (hp : p.val = ring.val.length) (hm : m.val = a.val.length + b.val.length - 1) :
    ∃ r, multiply_prefix_loop0 ⟨0#usize, m⟩ a b ring p 0#u64 false 0#usize = ok r ∧
      r.2.2.2.val = m.val ∧
      ∃ low, Packed p.val r.2.2.2.val low r.2.2.1 r.1 ∧
        low + r.2.1.val * 10 ^ r.2.2.2.val = value a * value b := by
  have hp' : 0 < p.val := hp.symm ▸ h.space
  let remaining (s : Iter × Digits × U64 × Bool × Usize) := m.val - s.2.2.2.2.val
  let inv (s : Iter × Digits × U64 × Bool × Usize) : Prop :=
    let (it, xs, carry, lost, k) := s
    it.start = k ∧ it.end = m ∧ k.val ≤ m.val ∧
    carry.val ≤ 9 * min a.val.length b.val.length ∧
    ∃ low, Packed p.val k.val low lost xs ∧
      low + carry.val * 10 ^ k.val = partialProduct a b k.val
  apply result_ok
  unfold multiply_prefix_loop0
  apply loop.spec_decr_nat remaining inv
  · rintro ⟨it, xs, carry, lost, k⟩ ⟨hstart, hend, hle, hc, low, hpack, hv⟩
    change multiply_prefix_loop0.body a b p it xs carry lost k ⦃ _ ⦄
    rcases hle.eq_or_lt with heq | hlt
    · rw [finish_step a b xs p it carry lost k (by rw [hend, hstart, heq]), WP.spec_ok]
      refine ⟨heq, low, hpack, hv.trans ?_⟩
      rw [heq, hm, product_eq h.left h.right]
    · obtain ⟨it', ys, hi, next, hf, hs, he, hn, hw, hhi⟩ :=
        diagonal_step h (inner_correct h) xs p it carry lost k hp hpack.size
          hstart (by rw [hend, hm]) (by rw [hend]; exact hlt) hc
      rw [hf, WP.spec_ok]
      refine ⟨⟨hs, he.trans hend, ?_, ?_,
        low + (carry.val + diagonal a b k.val) % 10 * 10 ^ k.val, ?_, ?_⟩, ?_⟩
      · omega
      · have hb := diagonal_bound h.left h.right k.val
        omega
      · rw [hn]
        exact packed_next hp' hpack (Nat.mod_lt _ (by decide)) hw
      · rw [hn, hhi]
        exact next_sum hv
      · change m.val - next.val < m.val - k.val
        omega
  · refine ⟨rfl, rfl, ?_, ?_, 0, ⟨hp.symm, ?_, ?_, ?_⟩, ?_⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.pow_pos (by decide)
    · intro i _ hi
      exact (Nat.not_lt_zero i hi).elim
    · simp
    · simp [partialProduct]

end Feelite.PowerPrefixMultiply
