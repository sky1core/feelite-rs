import PublicClassificationSpecIndependent
import DecimalPadding

namespace Feelite.NumberPadding

open Aeneas Aeneas.Std
open PublicClassificationSpecIndependent (Decimal coefficientValue limbsValue exactValue signedValue valueOf)
open feelite.feelite_decnum
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

abbrev AbsDiffFn := I64 → I64 → Result U64
abbrev FromU32Fn := U32 → Result I64

structure ContractsFor (removePadding : DecimalPadding.RemoveFn) (absDiff : AbsDiffFn)
    (fromU32 : FromU32Fn) : Prop where
  padding : DecimalPadding.RemovesZeros coefficientValue removePadding
  absDiffHolds : ∀ e,
    ∃ gap, absDiff core.num.I64.MAX e = .ok gap ∧
      gap.val = (core.num.I64.MAX.val - e.val).natAbs
  fromU32Holds : ∀ count, count.val ≤ 255 →
    ∃ increment, fromU32 count = .ok increment ∧ increment.val = (count.val : Int)

abbrev Contracts := ContractsFor decimal_factors.Uint256.remove_decimal_padding
  feelite.core.num.I64.abs_diff feelite.I64.Insts.CoreConvertFromU32.from

private theorem checked {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private abbrev radix : Nat := 2 ^ UScalarTy.U64.numBits

private theorem radix_pos : 0 < radix := by decide

private theorem limbsValue_lt (words : List U64) :
    limbsValue words < radix ^ words.length := by
  induction words with
  | nil => decide
  | cons w ws ih =>
    rw [List.length_cons, pow_succ']
    change w.val + radix * limbsValue ws < radix * radix ^ ws.length
    have hw : w.val < radix := U64.lt_succ_max w
    calc
      _ < radix * limbsValue ws + radix := by omega
      _ = radix * (limbsValue ws + 1) := (Nat.mul_succ ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ ih

private def encodeWords : Nat → Nat → List U64
  | 0, _ => []
  | length + 1, n =>
    U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos) :: encodeWords length (n / radix)

private theorem encodeWords_length (length n : Nat) : (encodeWords length n).length = length := by
  induction length generalizing n with
  | zero => rfl
  | succ length ih => simp [encodeWords, ih]

private theorem limbsValue_encode (length n : Nat) (bound : n < radix ^ length) :
    limbsValue (encodeWords length n) = n := by
  induction length generalizing n with
  | zero =>
    simp at bound
    change 0 = n
    omega
  | succ length ih =>
    have hq : n / radix < radix ^ length :=
      (Nat.div_lt_iff_lt_mul radix_pos).2 (by simpa [pow_succ] using bound)
    change (U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos)).val +
      radix * limbsValue (encodeWords length (n / radix)) = n
    rw [U64.ofNatCore_val_eq, ih _ hq, Nat.mod_add_div]

private def encode256 (n : Nat) : Uint256 :=
  Array.make 4#usize (encodeWords 4 n) (encodeWords_length 4 n)

private def absDiffModel : AbsDiffFn := fun a b =>
  .ok (U64.ofNatCore (a.val - b.val).natAbs (by
    have ha := a.hBounds
    have hb := b.hBounds
    change -9223372036854775808 ≤ a.val ∧ a.val < 9223372036854775808 at ha
    change -9223372036854775808 ≤ b.val ∧ b.val < 9223372036854775808 at hb
    change (a.val - b.val).natAbs < 18446744073709551616
    omega))

private def fromU32Model : FromU32Fn := fun count =>
  .ok (I64.ofIntCore count.val (by
    have hc := U32.lt_succ_max count
    change count.val < 4294967296 at hc
    change (-9223372036854775808 : Int) ≤ (count.val : Int) ∧
      (count.val : Int) < 9223372036854775808
    omega))

theorem premisesJointlySatisfiable : ∃ f g h, ContractsFor f g h := by
  refine ⟨DecimalPadding.model coefficientValue encode256, absDiffModel, fromU32Model, ⟨?_, ?_, ?_⟩⟩
  · apply DecimalPadding.model_removesZeros
    · intro a
      have fits := limbsValue_lt a.val
      rw [a.property] at fits
      exact fits
    · intro n fits
      exact limbsValue_encode 4 n fits
  · intro e
    exact ⟨_, rfl, U64.ofNatCore_val_eq _⟩
  · intro count _
    exact ⟨_, rfl, I64.ofInt_val_eq _⟩

theorem withoutPaddingReduced (c : Contracts) (d : Decimal) :
    ∃ n, FixedExactDecimal.without_padding d = .ok n ∧ signedValue n = signedValue d ∧
      (coefficientValue n.coefficient ≠ 0 → n.exponent.val ≠ 2 ^ 63 - 1 →
        ¬ 10 ∣ coefficientValue n.coefficient) := by
  unfold FixedExactDecimal.without_padding
  obtain ⟨gap, hg, hgap⟩ := c.absDiffHolds d.exponent
  obtain ⟨q, count, hr, hcount, small, hvalue, _, stopped⟩ := c.padding d.coefficient gap
  obtain ⟨increment, hi, hiv⟩ := c.fromU32Holds count (by omega)
  have he := d.exponent.hBounds
  change -9223372036854775808 ≤ d.exponent.val ∧
    d.exponent.val < 9223372036854775808 at he
  have hm : core.num.I64.MAX.val = 9223372036854775807 := by decide
  have hupper : d.exponent.val + increment.val ≤ core.num.I64.MAX.val := by omega
  obtain ⟨exponent, hadd, hexp⟩ := checked
    (I64.add_spec (x := d.exponent) (y := increment) (by scalar_tac) (by scalar_tac))
  rw [hg, Std.bind_ok, hr, Std.bind_ok]
  change ∃ n, Std.bind (feelite.I64.Insts.CoreConvertFromU32.from count)
    (fun delta => Std.bind (d.exponent + delta)
      (fun next => .ok ({ d with coefficient := q, exponent := next } : Decimal))) = .ok n ∧ _
  rw [hi, Std.bind_ok, hadd, Std.bind_ok]
  have hshift : exponent.val = d.exponent.val + (count.val : Int) := hexp.trans (by rw [hiv])
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [signedValue, exactValue, valueOf]
    rw [hshift, hvalue, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
    ring
  · intro nz room divides
    change exponent.val ≠ 2 ^ 63 - 1 at room
    have nonzero : coefficientValue d.coefficient ≠ 0 := by
      rw [hvalue]
      exact Nat.mul_ne_zero nz (by positivity)
    exact stopped nonzero (by omega) (Nat.mod_eq_zero_of_dvd divides)

theorem withoutPadding (c : Contracts) (d : Decimal) :
    ∃ n, FixedExactDecimal.without_padding d = .ok n ∧ signedValue n = signedValue d := by
  obtain ⟨n, run, eq, _⟩ := withoutPaddingReduced c d
  exact ⟨n, run, eq⟩

end Feelite.NumberPadding
