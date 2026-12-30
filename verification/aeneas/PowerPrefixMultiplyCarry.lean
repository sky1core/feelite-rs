import PowerPrefixMultiplyStore
import PowerPrefixMultiplyRing

namespace Feelite.PowerPrefixMultiply

open Aeneas Aeneas.Std Result ControlFlow
open PowerPrefixMultiplySpec
open feelite_decnum.rounded_power

private theorem finish_zero (xs : Digits) (p : Usize) (lost : Bool) (k : Usize) :
    multiply_prefix_loop1 xs p 0#u64 lost k = ok (xs, lost, k) := by
  rw [multiply_prefix_loop1, loop.eq_1]
  simp only [multiply_prefix_loop1.body, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem finish_single {xs : Digits} {p : Usize} {lost : Bool} {k : Usize}
    {carry : U64} (hp : 0 < p.val) (hs : xs.val.length = p.val)
    (hk : k.val + 1 ≤ Usize.max) (hpos : 0 < carry.val) (hc : carry.val < 10) :
    ∃ (ys : Digits) (next : Usize),
      multiply_prefix_loop1 xs p carry lost k = ok (ys, dropFlag p.val k.val lost xs, next) ∧
      next.val = k.val + 1 ∧ Written xs ys (k.val % p.val) carry.val := by
  obtain ⟨idx, d, ys, hi, next, hf, hd, hm, hy, hi', hn, hwritten, hvhi, hn'⟩ :=
    store p k xs lost carry hp hs hk
  rw [Nat.mod_eq_of_lt hc] at hwritten
  have hzero : hi = 0#u64 := (UScalar.eq_equiv _ _).2 (hvhi.trans (Nat.div_eq_of_lt hc))
  have hne : carry ≠ 0#u64 := fun h => by simp [h] at hpos
  refine ⟨ys, next, ?_, hn', hwritten⟩
  have hbody : multiply_prefix_loop1.body p xs carry lost k =
      ok (cont (ys, hi, dropFlag p.val k.val lost xs, next)) := by
    unfold multiply_prefix_loop1.body
    rw [ite_eq_left (bne_iff_ne.mpr hne), hf, bind_ok, hd, bind_ok, hm, bind_ok, lift,
      bind_ok, hy, bind_ok, hi', bind_ok, hn, bind_ok]
  rw [multiply_prefix_loop1, loop.eq_1]
  simp only [hbody, bind_ok, hzero]
  exact finish_zero ys p _ next

theorem carry_correct {xs : Digits} {p : Usize} {lost : Bool} {k : Usize} {carry : U64}
    {low product : Nat} (hp : 0 < p.val) (h : Packed p.val k.val low lost xs)
    (hk : 0 < k.val) (hs : k.val + 1 ≤ Usize.max)
    (hv : low + carry.val * 10 ^ k.val = product)
    (hl : 10 ^ (k.val - 1) ≤ product) (hu : product < 10 ^ (k.val + 1)) :
    ∃ (out : Digits) (flag : Bool) (n : Usize),
      multiply_prefix_loop1 xs p carry lost k = ok (out, flag, n) ∧
      Correct product p.val n.val flag out := by
  by_cases hz : carry.val = 0
  · have hc : carry = 0#u64 := (UScalar.eq_equiv _ _).2 hz
    simp only [hz, Nat.zero_mul, Nat.add_zero] at hv
    rw [hc]
    exact ⟨xs, lost, k, finish_zero _ _ _ _, packed_correct hp (hv ▸ h) hk hl⟩
  · have hpos := Nat.pos_of_ne_zero hz
    have hsmall : carry.val < 10 := by
      rw [pow_succ, Nat.mul_comm (10 ^ k.val)] at hu
      exact Nat.lt_of_mul_lt_mul_right (show carry.val * 10 ^ k.val < 10 * 10 ^ k.val by omega)
    obtain ⟨ys, next, he, hn, hw⟩ := finish_single hp h.size hs hpos hsmall
    refine ⟨ys, _, next, he, ?_⟩
    rw [hn]
    apply packed_correct hp (hv ▸ packed_next hp h hsmall hw) (Nat.succ_pos _)
    rw [← hv]
    exact le_trans (Nat.le_mul_of_pos_left _ hpos) (Nat.le_add_left _ _)

end Feelite.PowerPrefixMultiply
