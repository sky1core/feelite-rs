import BandSplitProbe
import SumSpanRejectionProof
import LogIntervalKernelSpec
import DecimalSum

namespace Feelite.BandGuard

open Aeneas Aeneas.Std Result
open SumSpanRejectionSpec (Gap Lower PairCall WideCall)
open SumGroupsSpec (Group Decimal)
open DivisionProof (checked)
open DivisionSpec (FitsStorage)
open feelite_decnum
open wide (Wide)
open fixed_exact.normalized (separated_fixed_sum_cannot_fit separated_exact_sum_cannot_fit)
open BandSplitExtract.eval.builtin_aggregate (separated_sum_cannot_fit SumPurpose)

abbrev Abs := LogIntervalKernelSpec.UnsignedAbs feelite_decnum.core.num.I128.unsigned_abs

theorem distance (abs : Abs) {low high : I64} {k : U128} (g : Gap low high k) :
    ∃ d, wide.mean.exponent_gap high low = .ok d ∧
      feelite_decnum.core.num.I128.unsigned_abs d = .ok k := by
  obtain ⟨d, call, _, h⟩ := g.call
  obtain ⟨a, run, val⟩ := abs d
  rw [UScalar.eq_of_val_eq (val.trans h.symm)] at run
  exact ⟨d, call, run⟩

theorem first_two {T : Type} {s : Slice T} {x y : T} {rest : List T}
    (h : s.val = x :: y :: rest) :
    Slice.index_usize s 0#usize = .ok x ∧ Slice.index_usize s 1#usize = .ok y := by
  obtain ⟨a, ca, ha⟩ := checked (Slice.index_usize_spec s 0#usize (by simp [h]))
  obtain ⟨b, cb, hb⟩ := checked (Slice.index_usize_spec s 1#usize (by simp [h]))
  rw [ha] at ca
  rw [hb] at cb
  exact ⟨by simpa [h] using ca, by simpa [h] using cb⟩

private theorem width {a : Wide} {m p : U128} (lo : Lower a m p) :
    ∃ w d,
      lift (UScalar.cast .U128 a.words.slice.len) = .ok w ∧
      w * 20#u128 = ok d ∧ d + 1#u128 = ok m ∧ d - 1#u128 = ok p := by
  have len : a.words.slice.len.val = a.words.val.length := by rw [Slice.len_val]; rfl
  obtain ⟨pos, bound⟩ := lo.width
  have digits := lo.digits
  have padding := lo.padding
  obtain ⟨w, cast, eq⟩ := checked (UScalar.cast_inBounds_spec .U128 a.words.slice.len (by
    rw [len, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega))
  rw [len] at eq
  obtain ⟨d, times, dw⟩ := checked (U128.mul_spec (x := w) (y := 20#u128) (by
    change w.val * 20 ≤ U128.max
    rw [U128.max_eq]
    omega))
  change d.val = w.val * 20 at dw
  obtain ⟨u, add, uv⟩ := checked (U128.add_spec (x := d) (y := 1#u128) (by
    change d.val + 1 ≤ U128.max
    rw [U128.max_eq]
    omega))
  obtain ⟨v, sub, vv, _⟩ := checked (U128.sub_spec (x := d) (y := 1#u128) (by
    change 1 ≤ d.val
    omega))
  change u.val = d.val + 1 at uv
  change v.val = d.val - 1 at vv
  have um : u = m := UScalar.eq_of_val_eq (by omega)
  have vp : v = p := UScalar.eq_of_val_eq (by omega)
  exact ⟨w, d, cast, times, um ▸ add, vp ▸ sub⟩

theorem wide_test (abs : Abs) {q : ℚ} (s : Slice Wide) (wc : WideCall s.val q) :
    ∃ hit, separated_sum_cannot_fit s = .ok hit ∧ (hit = true → ¬ FitsStorage q) := by
  rw [separated_sum_cannot_fit]
  split
  · rename_i n
    change 2 ≤ s.len.val at n
    rw [Slice.len_val] at n
    obtain ⟨a, b, rest, eq⟩ : ∃ a b rest, s.val = a :: b :: rest := by
      rcases hs : s.val with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · simp [hs] at n
      · simp [hs] at n
      · exact ⟨x, y, ys, rfl⟩
    obtain ⟨first, second⟩ := first_two eq
    obtain ⟨k, m, p, hit, lo, hi, gap, lower, judge, _, impossible⟩ := wc a b rest eq
    obtain ⟨d, diff, magnitude⟩ := distance abs gap
    obtain ⟨w, z, cast, times, add, sub⟩ := width lower
    refine ⟨hit, ?_, impossible⟩
    simp only [first, second, Std.bind_ok, hi, lo, diff, lower.read, cast, times, magnitude, add, sub,
      judge]
  · exact ⟨false, rfl, by simp⟩

end Feelite.BandGuard
