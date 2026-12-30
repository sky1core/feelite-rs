import CoreWorld.LimbDigitCount
import CoreWorld.DivisionQuantumScalarWidth
import CoreWorld.TrailingZeroScalar
import CoreWorld.DecimalQuantizationPremises
import PowerScaleWiden
import ExactDecimalRefFinalStatementTypes
import PublicClassificationSpec

namespace Feelite.NarrowPower

open Aeneas Aeneas.Std Result ControlFlow
open feelite.feelite_decnum.rounded_power
open feelite.Feelite

private theorem half (n : U32) :
    ∃ m, (n >>> 1#i32 : Result U32) = .ok m ∧ m.val = n.val / 2 := by
  let m : U32 := ⟨n.bv.ushiftRight 1⟩
  refine ⟨m, rfl, ?_⟩
  change (n.bv >>> (1 : Nat)).toNat = n.bv.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem low_bit_zero (n : U32) : n &&& 1#u32 = 0#u32 ↔ n.val % 2 = 0 := by
  have val : (n &&& 1#u32).val = n.val % 2 := by
    change (n.bv &&& (1 : BitVec 32)).toNat = n.bv.toNat % 2
    simp
  constructor
  · intro h
    rw [h] at val
    exact val.symm
  · intro h
    apply UScalar.eq_of_val_eq
    exact val.trans h

private def seedBody {ty : UScalarTy} (factor : UScalar ty) (n : U32) :
    Result (ControlFlow (UScalar ty × U32) (UScalar ty × U32)) := do
  if n &&& 1#u32 = 0#u32 then
    let square ← factor * factor
    let m ← n >>> 1#i32
    .ok (.cont (square, m))
  else .ok (.done (factor, n))

private def runBody {ty : UScalarTy} (factor : UScalar ty) (n : U32) (acc : UScalar ty) :
    Result (ControlFlow (UScalar ty × U32 × UScalar ty) (UScalar ty)) := do
  if n != 0#u32 then
    let square ← factor * factor
    let next ← if (n &&& 1#u32) != 0#u32 then acc * square else .ok acc
    let m ← n >>> 1#i32
    .ok (.cont (square, m, next))
  else .ok (.done acc)

private theorem mul_checked {ty : UScalarTy} {a b : UScalar ty}
    (bound : a.val * b.val ≤ UScalar.max ty) :
    ∃ c, (a * b : Result _) = .ok c ∧ c.val = a.val * b.val :=
  DivisionProof.checked (UScalar.mul_spec bound)

private theorem seed {ty : UScalarTy} (factor : UScalar ty) (n : U32)
    (pos : 0 < n.val) (bound : factor.val ^ n.val ≤ UScalar.max ty) :
    ∃ f m, loop (fun (f, m) => seedBody (ty := ty) f m) (factor, n) = .ok (f, m) ∧
      m.val % 2 = 1 ∧ f.val ^ m.val = factor.val ^ n.val := by
  induction hn : n.val using Nat.strong_induction_on generalizing factor n with
  | ind size ih =>
    rw [loop.eq_1]
    simp only [seedBody]
    by_cases even : n.val % 2 = 0
    · have ge : 2 ≤ n.val := by omega
      have squareBound : factor.val * factor.val ≤ UScalar.max ty := by
        by_cases hz : factor.val = 0
        · simp [hz]
        · rw [← pow_two]
          exact (Nat.pow_le_pow_right (by omega) ge).trans bound
      obtain ⟨f, square, hf⟩ := mul_checked squareBound
      obtain ⟨m, shifted, hm⟩ := half n
      have exp : f.val ^ m.val = factor.val ^ n.val := by
        rw [hf, ← pow_two, ← pow_mul, hm, show 2 * (n.val / 2) = n.val by omega]
      obtain ⟨out, rest, run, odd, value⟩ :=
        ih m.val (by omega) f m (by omega) (exp ▸ bound) rfl
      refine ⟨out, rest, ?_, odd, value.trans (exp.trans (congrArg (factor.val ^ ·) hn))⟩
      simp only [(low_bit_zero n).2 even, ite_true, square, shifted, Std.bind_ok]
      exact run
    · exact ⟨factor, n, by simp only [ite_eq_right (fun h => even ((low_bit_zero n).1 h)),
        Std.bind_ok], by omega, congrArg (factor.val ^ ·) hn⟩

private theorem accumulate {ty : UScalarTy} (factor : UScalar ty) (n : U32) (acc : UScalar ty)
    (fpos : 0 < factor.val) (apos : 0 < acc.val)
    (bound : acc.val * (factor.val * factor.val) ^ n.val ≤ UScalar.max ty) :
    ∃ out, loop (fun (f, m, a) => runBody f m a) (factor, n, acc) = .ok out ∧
      out.val = acc.val * (factor.val * factor.val) ^ n.val := by
  induction hn : n.val using Nat.strong_induction_on generalizing factor n acc with
  | ind size ih =>
    rw [loop.eq_1]
    simp only [runBody]
    by_cases zero : n.val = 0
    · have eq : n = 0#u32 := UScalar.eq_of_val_eq zero
      exact ⟨acc, by simp [eq, Std.bind_ok], by rw [← hn, zero, pow_zero, mul_one]⟩
    · have nz : n ≠ 0#u32 := fun h => zero (congrArg UScalar.val h)
      have pow_le : factor.val * factor.val ≤ (factor.val * factor.val) ^ n.val := by
        simpa only [pow_one] using
          (Nat.pow_le_pow_right (n := factor.val * factor.val) (by positivity) (show 1 ≤ n.val by omega))
      have product_le : acc.val * (factor.val * factor.val) ≤ UScalar.max ty :=
        (Nat.mul_le_mul_left _ pow_le).trans bound
      obtain ⟨square, rSquare, hsquare⟩ :=
        mul_checked ((Nat.le_mul_of_pos_left _ apos).trans product_le)
      obtain ⟨m, rShift, hm⟩ := half n
      have squarePos : 0 < square.val := by rw [hsquare]; positivity
      let r := n.val % 2
      have index : 2 * m.val + r = n.val := by dsimp [r]; omega
      have splitPow :
          (acc.val * square.val ^ r) * (square.val * square.val) ^ m.val =
            acc.val * (factor.val * factor.val) ^ n.val := by
        rw [← pow_two square.val, ← pow_mul, mul_assoc, ← pow_add, add_comm r, index, hsquare]
      have update : ∃ a, (if (n &&& 1#u32) != 0#u32 then acc * square else .ok acc) =
          .ok a ∧ a.val = acc.val * square.val ^ r := by
        by_cases odd : r = 0
        · have eq := (low_bit_zero n).2 odd
          exact ⟨acc, by simp [eq], by simp [odd]⟩
        · have eq : n &&& 1#u32 ≠ 0#u32 := fun h => odd ((low_bit_zero n).1 h)
          have r1 : r = 1 := by dsimp [r] at *; omega
          obtain ⟨a, ran, ha⟩ := mul_checked (a := acc) (b := square) (by rwa [hsquare])
          exact ⟨a, by simp [eq, ran], by simpa only [r1, pow_one] using ha⟩
      obtain ⟨a, ra, ha⟩ := update
      have aPos : 0 < a.val := by rw [ha]; positivity
      have stepBound : a.val * (square.val * square.val) ^ m.val ≤ UScalar.max ty := by
        rwa [ha, splitPow]
      obtain ⟨out, run, val⟩ := ih m.val (by omega) square m a squarePos aPos stepBound rfl
      refine ⟨out, ?_, val.trans (by rw [ha, splitPow, hn])⟩
      have nzBool : (n != 0#u32) = true := bne_iff_ne.mpr nz
      simp only [nzBool, ite_true, rSquare, ra, rShift, Std.bind_ok]
      exact run

private theorem scalarPower {ty : UScalarTy} (factor : UScalar ty) (n : U32)
    (fpos : 0 < factor.val) (npos : 0 < n.val)
    (bound : factor.val ^ n.val ≤ UScalar.max ty) :
    ∃ out, Std.bind (loop (fun (f, m) => seedBody (ty := ty) f m) (factor, n))
      (Std.uncurry fun f m => do
        let rest ← m >>> 1#i32
        loop (fun (f, m, a) => runBody (ty := ty) f m a) (f, rest, f)) = .ok out ∧
      out.val = factor.val ^ n.val := by
  obtain ⟨f, m, first, odd, val⟩ := seed factor n npos bound
  obtain ⟨rest, shifted, hrest⟩ := half m
  have fPositive : 0 < f.val := by
    by_contra! zero
    have zero := Nat.eq_zero_of_le_zero zero
    have mPositive : m.val ≠ 0 := by omega
    rw [zero, zero_pow mPositive] at val
    exact (pow_pos fpos n.val).ne' val.symm
  have equation : f.val * (f.val * f.val) ^ rest.val = factor.val ^ n.val := by
    rw [← pow_two f.val, ← pow_mul, ← pow_succ', hrest,
      show 2 * (m.val / 2) + 1 = m.val by omega, val]
  obtain ⟨out, ran, value⟩ := accumulate f rest f fPositive fPositive (equation ▸ bound)
  exact ⟨out, by simp only [first, Std.bind_ok, Std.uncurry_apply_pair, shifted, ran], value.trans equation⟩

theorem power64 (factor : U64) (n : U32) (hf : 0 < factor.val) (hn : 0 < n.val)
    (bound : factor.val ^ n.val ≤ U64.max) :
    ∃ out, power_u64 factor n = .ok out ∧ out.val = factor.val ^ n.val := by
  obtain ⟨out, run, val⟩ := scalarPower factor n hf hn (by scalar_tac)
  refine ⟨out, ?_, val⟩
  simpa only [power_u64, PowerExponent.get, power_u64_loop0, power_u64_loop1,
    power_u64_loop0.body, power_u64_loop1.body, seedBody, runBody, Std.lift, Std.bind_ok,
    Std.uncurry_apply_pair, bind_tc_eq, Std.uncurry] using run

theorem power128 (factor : U128) (n : U32) (hf : 0 < factor.val) (hn : 0 < n.val)
    (bound : factor.val ^ n.val ≤ U128.max) :
    ∃ out, power_u128 factor n = .ok out ∧ out.val = factor.val ^ n.val := by
  obtain ⟨out, run, val⟩ := scalarPower factor n hf hn (by scalar_tac)
  refine ⟨out, ?_, val⟩
  simpa only [power_u128, PowerExponent.get, power_u128_loop0, power_u128_loop1,
    power_u128_loop0.body, power_u128_loop1.body, seedBody, runBody, Std.lift, Std.bind_ok,
    Std.uncurry_apply_pair, bind_tc_eq, Std.uncurry] using run


open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef NarrowDecimal FixedExactError)
open feelite.Feelite.DivisionCorePremises (wordsValue)
open private narrow_width from CoreWorld.LimbDigitCount
open private power10_u128_correct from CoreWorld.IntegerProjectionDiscard

private theorem norm (trailing : feelite.Feelite.DecimalQuantizationPremises.TrailingZerosContract
    feelite.core.num.U64.trailing_zeros) (c : U128) (positive : 0 < c.val) :
    ∃ reduced removed, feelite.feelite_decnum.decimal_factors.strip_u128_trailing_zeros c core.num.U64.MAX =
      .ok (reduced, removed) ∧ c.val = reduced.val * 10 ^ removed.val ∧ reduced.val % 10 ≠ 0 := by
  let primitives : DecimalNormalizeExtract.ExternalFunctions := {
    fromU32 := fun _ => .fail .panic
    toI64 := fun _ => .fail .panic
    toU64 := fun _ => .fail .panic
    iteratorRPosition := fun _ _ _ _ _ _ => .fail .panic
    carryingMulAdd := fun _ _ _ _ => .fail .panic
    trailingZeros := feelite.core.num.U64.trailing_zeros
    mapOr := fun _ _ _ _ => .fail .panic
    sliceRPosition := fun _ _ _ _ _ => .fail .panic
    firstMut := fun _ => .fail .panic
    vecAsMutSlice := fun _ _ => .fail .panic
    divideSeparate := fun _ _ _ => .fail .panic
    divideInPlace := fun _ _ => .fail .panic }
  have same : @DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros primitives =
      feelite.feelite_decnum.decimal_factors.strip_u128_trailing_zeros := by
    with_unfolding_all rfl
  rw [← same]
  obtain ⟨reduced, removed, run, _, small, val, _, stopped⟩ :=
    @feelite.Feelite.TrailingZeros.strip_u128_correct primitives trailing c core.num.U64.MAX
  exact ⟨reduced, removed, run, val, stopped positive.ne'
    (small.trans_lt (by decide : 77 < core.num.U64.MAX.val))⟩

private theorem normalized_pow {c : ℕ} (normalized : c % 10 ≠ 0) (n : ℕ) :
    c ^ n % 10 ≠ 0 := by
  intro trailing
  have divides := Nat.dvd_of_mod_eq_zero trailing
  have two : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans divides)
  have five : 5 ∣ c := (by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans divides)
  exact normalized (Nat.mod_eq_zero_of_dvd ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd two five))

private theorem narrowed (coefficient : U128) (power : U32)
    (positive : 0 < coefficient.val) (nPositive : 0 < power.val)
    (bound : coefficient.val ^ power.val < 2 ^ 128) (small : Prop) [Decidable small]
    (fits : small → coefficient.val ^ power.val < 2 ^ 64) :
    ∃ value, (if small then Std.bind (power_u64 (UScalar.cast .U64 coefficient) power)
        (fun x => .ok (core.convert.num.FromU128U64.from x)) else power_u128 coefficient power) =
      .ok value ∧ value.val = coefficient.val ^ power.val := by
  split
  · rename_i admit64
    have p64 := fits admit64
    have hle : coefficient.val ≤ coefficient.val ^ power.val := by
      simpa only [pow_one] using Nat.pow_le_pow_right positive (show 1 ≤ power.val by omega)
    have cast : (UScalar.cast .U64 coefficient).val = coefficient.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (hle.trans_lt p64)
    obtain ⟨value, run, val⟩ := power64 (UScalar.cast .U64 coefficient) power
      (by rwa [cast]) nPositive (by rw [cast]; scalar_tac)
    refine ⟨core.convert.num.FromU128U64.from value, by rw [run, Std.bind_ok], ?_⟩
    rw [core.convert.num.FromU128U64.from_val_eq, val, cast]
  · exact power128 coefficient power positive nPositive (by scalar_tac)

private theorem pow_lt_word {c b n w : ℕ} (cBound : c < 2 ^ b)
    (power : 0 < n) (bound : b * n ≤ w) : c ^ n < 2 ^ w := by
  calc
    c ^ n < (2 ^ b) ^ n := Nat.pow_lt_pow_left cBound (by omega)
    _ = 2 ^ (b * n) := (pow_mul 2 b n).symm
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) bound

def Reports (c : ℕ) (e : ℤ) (negative : Bool) (n s : ℕ) :
    Option (core.result.Result NarrowDecimal FixedExactError) → Prop
  | none => True
  | some result =>
    ∃ d t : ℕ,
      let adjusted : ℤ := (e + (t : ℤ)) * (n : ℤ)
      let magnitude : ℚ := (d : ℚ) ^ n * (10 : ℚ) ^ adjusted
      c = d * 10 ^ t ∧ -(s : ℤ) ≤ adjusted ∧
        (match result with
         | .Err _ => (10 : ℚ) ^ 38 ≤ magnitude
         | .Ok out => out.coefficient.val = d ^ n ∧ out.exponent.val = adjusted ∧
             out.negative = (negative && decide (n % 2 = 1)) ∧
             out.coefficient.val % 10 ≠ 0 ∧ magnitude < (10 : ℚ) ^ 38)

private theorem overflowAt {c : ℕ} {e : ℤ} (positive : 0 < c) (large : 38 ≤ e) :
    (10 : ℚ) ^ 38 ≤ (c : ℚ) * (10 : ℚ) ^ e := by
  have lower : (10 : ℚ) ^ (38 : ℤ) ≤ (10 : ℚ) ^ e :=
    zpow_le_zpow_right₀ (by norm_num) large
  exact lower.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast positive))

private theorem negativeExponentFits {c : ℕ} {e : ℤ} (coefficient : c < 2 ^ 128)
    (negative : e < 0) : (c : ℚ) * (10 : ℚ) ^ e < (10 : ℚ) ^ 38 := by
  have power : (10 : ℚ) ^ e ≤ (10 : ℚ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have bound : (c : ℚ) < (2 : ℚ) ^ 128 := by exact_mod_cast coefficient
  refine ((mul_le_mul_of_nonneg_left power (by positivity : (0 : ℚ) ≤ c)).trans_lt
    (mul_lt_mul_of_pos_right bound (by norm_num))).trans_le ?_
  norm_num

private theorem nonnegativeExponentFits (c : ℕ) {e : ℤ} (high : e < 38) :
    (c : ℚ) * (10 : ℚ) ^ e < (10 : ℚ) ^ 38 ↔ c < 10 ^ (38 - e).toNat := by
  have shift : (10 : ℚ) ^ (38 - e).toNat * (10 : ℚ) ^ e = (10 : ℚ) ^ 38 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num),
      show 38 - e + e = 38 by omega]
    rfl
  rw [← shift, mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℚ) < (10 : ℚ) ^ e)]
  exact_mod_cast Iff.rfl

private theorem widen32 (x : U32) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  rw [UScalar.hcast_val_eq]
  have bound := U32.lt_succ_max x
  change x.val < 2 ^ 32 at bound
  change Int.bmod (x.val : ℤ) (2 ^ 128) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem signedExponent (e : I64) (t n : U32) :
    ∃ a p,
      (core.convert.num.FromI128I64.from e + UScalar.hcast .I128 t : Result I128) = .ok a ∧
      (a * UScalar.hcast .I128 n : Result I128) = .ok p ∧ p.val = (e.val + t.val) * n.val := by
  have hlo : -(2^63 : ℤ) ≤ e.val := by scalar_tac
  have hhi : e.val < (2^63 : ℤ) := by scalar_tac
  have tBound : t.val < 2^32 := t.hBounds
  have nBound : n.val < 2^32 := n.hBounds
  let x := core.convert.num.FromI128I64.from e
  let y := UScalar.hcast .I128 t
  have sumLo : I128.min ≤ x.val + y.val := by
    rw [core.convert.num.FromI128I64.from_val_eq, widen32]
    scalar_tac
  have sumHi : x.val + y.val ≤ I128.max := by
    rw [core.convert.num.FromI128I64.from_val_eq, widen32]
    scalar_tac
  obtain ⟨a, sum, ha⟩ := DivisionProof.checked (I128.add_spec sumLo sumHi)
  rw [core.convert.num.FromI128I64.from_val_eq, widen32] at ha
  have aLo : -(2^64 : ℤ) ≤ a.val := by omega
  have aHi : a.val ≤ (2^64 : ℤ) := by omega
  have pLo : 0 ≤ (n.val : ℤ) := by omega
  have pHi : (n.val : ℤ) ≤ 2^32 := by omega
  let u := UScalar.hcast .I128 n
  have productLo : I128.min ≤ a.val * u.val := by
    rw [widen32]
    calc
      I128.min ≤ -(2^64 : ℤ) * (2^32 : ℤ) := by scalar_tac
      _ ≤ -(2^64 : ℤ) * (n.val : ℤ) := mul_le_mul_of_nonpos_left pHi (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right aLo pLo
  have productHi : a.val * u.val ≤ I128.max := by
    rw [widen32]
    calc
      a.val * (n.val : ℤ) ≤ (2^64 : ℤ) * (n.val : ℤ) := mul_le_mul_of_nonneg_right aHi pLo
      _ ≤ (2^64 : ℤ) * (2^32 : ℤ) := mul_le_mul_of_nonneg_left pHi (by norm_num)
      _ ≤ I128.max := by scalar_tac
  obtain ⟨p, product, hp⟩ := DivisionProof.checked (I128.mul_spec productLo productHi)
  exact ⟨a, p, sum, product, by rw [hp, ha, widen32]⟩

private theorem powerWidth (c : U128) (n : U32) (hc : 0 < c.val) :
    ∃ bits bitBound,
      (128#u32 - core.num.U128.leading_zeros c : Result U32) = .ok bits ∧
      (core.convert.num.FromU64U32.from bits * core.convert.num.FromU64U32.from n : Result U64) =
        .ok bitBound ∧ c.val < 2 ^ bits.val ∧ bitBound.val = bits.val * n.val := by
  obtain ⟨bits, bitsRun, fits, hz, hbound⟩ := narrow_width c
  have positive : 0 < bits.val := Nat.pos_of_ne_zero (hz.not.mpr hc.ne')
  let x := core.convert.num.FromU64U32.from bits
  let y := core.convert.num.FromU64U32.from n
  have xbound : x.val ≤ 128 := by rwa [core.convert.num.FromU64U32.from_val_eq]
  have ybound : y.val ≤ 2^32 := by rw [core.convert.num.FromU64U32.from_val_eq]; exact n.hBounds.le
  have productFits : x.val * y.val ≤ U64.max :=
    (Nat.mul_le_mul xbound ybound).trans (by scalar_tac)
  obtain ⟨z, run, hz⟩ := DivisionProof.checked (U64.mul_spec productFits)
  refine ⟨bits, z, bitsRun, run, (hbound positive).2, ?_⟩
  rwa [core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq] at hz

private theorem read128 (words : Slice U64) (pos : 0 < words.val.length) (bound : words.val.length ≤ 2) :
    ∃ w, feelite.feelite_decnum.payload.read_u128 words = .ok w ∧ w.val = wordsValue words.val := by
  exact DivisionQuantumScalarWidth.read_u128_correct words pos bound

private theorem cutoffPower (e : I128) (lo : 0 ≤ e.val) (hi : e.val < 38) :
    ∃ d k, (38#i128 - e : Result I128) = .ok d ∧
      feelite.feelite_decnum.decimal_limb.power10_u128 (IScalar.hcast .U32 d) = .ok k ∧
      k.val = 10 ^ (38 - e.val).toNat := by
  obtain ⟨d, ran, val⟩ := DivisionProof.checked (I128.sub_spec (x := 38#i128) (y := e)
    (by scalar_tac) (by scalar_tac))
  change d.val = 38 - e.val at val
  have cast : (IScalar.hcast .U32 d).val = (38 - e.val).toNat := by
    rw [IScalar.hcast_val_eq]
    change (d.val % 2^32).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by omega), val]
  obtain ⟨k, obtained, value⟩ := power10_u128_correct (IScalar.hcast .U32 d) (by rw [cast]; omega)
  exact ⟨d, k, ran, obtained, value.trans (congrArg (10 ^ ·) cast)⟩

private theorem negativeScale (scale : I32) (valid : 0 ≤ scale.val) :
    ∃ neg, (-. core.convert.num.FromI128I32.from scale : Result I128) = .ok neg ∧ neg.val = -scale.val := by
  obtain ⟨neg, ran, val⟩ := DivisionProof.checked
    (IScalar.neg_step (core.convert.num.FromI128I32.from scale) (by
      intro h
      rw [core.convert.num.FromI128I32.from_val_eq] at h
      scalar_tac))
  exact ⟨neg, ran, val.trans (congrArg Neg.neg (core.convert.num.FromI128I32.from_val_eq scale))⟩

theorem narrow (trailing : feelite.Feelite.DecimalQuantizationPremises.TrailingZerosContract
      feelite.core.num.U64.trailing_zeros)
    (widen : RoundedPowerExtracted.WidenFor feelite.I32.Insts.CoreConvertFromU8.from)
    (base : ExactDecimalRef) (n : U32) (s : U8) (positive : 0 < n.val)
    (nonzero : base.coefficient.val ≠ [] → 0 < wordsValue base.coefficient.val) :
    ∃ out, narrow_positive_integer_power base n s = .ok out ∧
      Reports (wordsValue base.coefficient.val) base.exponent.val base.negative n.val s.val out := by
  by_cases len : base.coefficient.val.length = 1 ∨ base.coefficient.val.length = 2
  · have pos : 0 < base.coefficient.val.length := by omega
    have bound : base.coefficient.val.length ≤ 2 := by omega
    obtain ⟨c, read, actual⟩ := read128 base.coefficient pos bound
    have nonempty : base.coefficient.val ≠ [] := List.ne_nil_of_length_pos pos
    have cPositive : 0 < c.val := actual ▸ nonzero nonempty
    obtain ⟨d, removed, strip, split, normalized⟩ := norm trailing c cPositive
    have dPositive : 0 < d.val := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at split
      omega
    obtain ⟨adjusted, exponent, add, mul, expVal⟩ := signedExponent base.exponent removed n
    obtain ⟨scale, scaleRun, scaleVal⟩ := widen s
    obtain ⟨neg, negRun, negVal⟩ := negativeScale scale (by rw [scaleVal]; omega)
    obtain ⟨bits, bitBound, width, bitRun, cFits, bitVal⟩ :=
      powerWidth d n dPositive
    unfold narrow_positive_integer_power feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.parts
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Slice.len_val]
    rcases len with h | h <;> change base.coefficient.length = _ at h <;> rw [h] <;>
      simp only [read, strip, Std.lift, Std.bind_ok, Std.uncurry_apply_pair, PowerExponent.get,
        feelite.feelite_decnum.DecimalScale.get, add, mul, scaleRun, negRun]
    all_goals
      by_cases tooFine : exponent < neg
      · exact ⟨none, by rw [ite_eq_left tooFine], trivial⟩
      rw [ite_eq_right tooFine]
      have quantum : -(s.val : ℤ) ≤ exponent.val := by
        change ¬ exponent.val < neg.val at tooFine
        omega
      simp only [show core.num.U128.BITS = 128#u32 from rfl, width, bitRun, Std.bind_ok]
      by_cases tooWide : bitBound > 128#u64
      · exact ⟨none, by rw [ite_eq_left tooWide], trivial⟩
      rw [ite_eq_right tooWide]
      have fits : bits.val * n.val ≤ 128 := by
        change ¬ 128 < bitBound.val at tooWide
        omega
      by_cases tooHigh : exponent ≥ 38#i128
      · have big := overflowAt (c := d.val ^ n.val) (e := exponent.val)
          (pow_pos dPositive _) tooHigh
        refine ⟨some (.Err .Unrepresentable), by rw [ite_eq_left tooHigh],
          d.val, removed.val, actual.symm.trans split, ?_⟩
        simpa only [← expVal, Nat.cast_pow] using And.intro quantum big
      rw [ite_eq_right tooHigh]
      obtain ⟨cPower, ran, powerVal⟩ := narrowed d n dPositive positive
        (pow_lt_word cFits positive fits) (bitBound ≤ 64#u64)
        (fun h => pow_lt_word cFits positive (by change bitBound.val ≤ 64 at h; omega))
      rw [ran, Std.bind_ok]
      have less : exponent.val < 38 := lt_of_not_ge tooHigh
      have lower : -(2^63 : ℤ) ≤ exponent.val := by
        have sb : s.val < 256 := s.hBounds
        omega
      have valueCast : (IScalar.cast .I64 exponent).val = exponent.val := by
        rw [IScalar.cast_val_eq]
        change Int.bmod exponent.val (2^64) = _
        apply Int.bmod_eq_of_le_mul_two <;> omega
      have parity : (n &&& 1#u32 != 0#u32) = decide (n.val % 2 = 1) := by
        by_cases hz : n.val % 2 = 0
        · have no : ¬ n.val % 2 = 1 := by omega
          simp [(low_bit_zero n).2 hz, no]
        · exact (bne_iff_ne.mpr (fun h => hz ((low_bit_zero n).1 h))).trans (decide_eq_true (by omega)).symm
      have success (within : (cPower.val : ℚ) * (10 : ℚ) ^ exponent.val < (10 : ℚ) ^ 38) :
          Reports (wordsValue base.coefficient.val) base.exponent.val base.negative n.val s.val
            (some (.Ok ⟨cPower, IScalar.cast .I64 exponent, base.negative && decide (n.val % 2 = 1)⟩)) := by
        refine ⟨d.val, removed.val, actual.symm.trans split, ?_⟩
        simp only [← expVal]
        exact ⟨quantum, powerVal, valueCast, trivial,
          powerVal.symm ▸ normalized_pow normalized n.val, by simpa only [powerVal, Nat.cast_pow] using within⟩
      by_cases enonneg : exponent ≥ 0#i128
      · rw [ite_eq_left enonneg]
        obtain ⟨cut, lim, subtract, table, limit⟩ := cutoffPower exponent enonneg less
        simp only [subtract, Std.bind_ok, table]
        by_cases exceeds : cPower ≥ lim
        · rw [ite_eq_left exceeds]
          refine ⟨_, rfl, d.val, removed.val, actual.symm.trans split, ?_⟩
          have large := le_of_not_gt (fun h => not_lt_of_ge exceeds (show cPower.val < lim.val by
            rw [limit]; exact (nonnegativeExponentFits cPower.val less).mp h))
          simpa only [← expVal, powerVal, Nat.cast_pow] using And.intro quantum large
        · rw [ite_eq_right exceeds]
          have below : cPower.val < lim.val := lt_of_not_ge exceeds
          have within := (nonnegativeExponentFits cPower.val less).2 (limit ▸ below)
          refine ⟨_, ?_, success within⟩
          cases base.negative <;> simp [parity]
      · rw [ite_eq_right enonneg]
        refine ⟨_, ?_, success (negativeExponentFits cPower.hBounds (lt_of_not_ge enonneg))⟩
        cases base.negative <;> simp [parity]
  · unfold narrow_positive_integer_power feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.parts
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Slice.len_val]
    change ¬ (base.coefficient.length = 1 ∨ base.coefficient.length = 2) at len
    generalize base.coefficient.length = length at len ⊢
    match length with
    | 0 | k + 3 => exact ⟨none, rfl, trivial⟩
    | 1 => exact (len (Or.inl rfl)).elim
    | 2 => exact (len (Or.inr rfl)).elim

open RestatementView (operand)
open PublicClassificationSpec (FixedExactDecimal)
open private fromWords from ExactDecimalRefFinalStatementTypes

theorem operand_fields (search : Feelite.ExactComparisonPremiseModels.RPositionPremise
    Feelite.NumberMagnitude.extractedRPosition)
    (d : FixedExactDecimal) :
    ∃ r, operand d = .ok r ∧ r.exponent = d.exponent ∧ r.negative = d.negative ∧
      DivisionCorePremises.wordsValue r.coefficient.val = PublicClassificationSpec.coefficientValue d.coefficient ∧
      (r.coefficient.val = [] ↔ PublicClassificationSpec.coefficientValue d.coefficient = 0) := by
  let s := d.coefficient.to_slice
  have size : s.val.length ≤ 8 := by simp [s, d.coefficient.property]
  obtain ⟨index, last, r, run, exponent, negative, words⟩ :=
    fromWords search s size d.exponent d.negative
  have values : PublicClassificationSpec.coefficientValue d.coefficient =
      DivisionCorePremises.wordsValue s.val := by
    rw [show s.val = d.coefficient.val from Array.val_to_slice _]
    rfl
  refine ⟨r, ?_, exponent, negative, ?_, ?_⟩
  · simpa only [operand, ExactDecimalRef.from_wide, Std.lift, Std.bind_ok] using run
  · rw [values, words]
    cases index with
    | none =>
      have zeros := (DivisionProof.words_zero _).2
        (fun w mem => UScalar.eq_of_val_eq ((SliceSearch.val_zero_iff_bne_false w).mpr (last w mem)))
      simpa only [Option.elim, List.take_zero, DivisionProof.words_nil] using zeros.symm
    | some j =>
      obtain ⟨pre, word, post, shape, hi, _, zeros⟩ := last
      have hz := (DivisionProof.words_zero _).2
        (fun w mem => UScalar.eq_of_val_eq ((SliceSearch.val_zero_iff_bne_false w).mpr (zeros w mem)))
      simp only [Option.elim]
      rw [shape, hi]
      rw [show pre ++ word :: post = (pre ++ [word]) ++ post by simp]
      rw [show pre.length + 1 = (pre ++ [word]).length by simp, List.take_left,
        DivisionProof.words_append (pre ++ [word]) post, hz, Nat.mul_zero, Nat.add_zero]
  · rw [values, words, DivisionProof.words_zero]
    cases index with
    | none =>
      exact ⟨fun _ w mem => UScalar.eq_of_val_eq ((SliceSearch.val_zero_iff_bne_false w).mpr (last w mem)), fun _ => rfl⟩
    | some j =>
      obtain ⟨pre, word, post, shape, hi, nonzero, _⟩ := last
      simp only [Option.elim]
      rw [shape, hi]
      rw [show pre ++ word :: post = (pre ++ [word]) ++ post by simp]
      rw [show pre.length + 1 = (pre ++ [word]).length by simp, List.take_left]
      constructor
      · simp
      · intro zeros
        have wz := zeros word (by simp)
        have eq : (word != 0#u64) = false := (SliceSearch.val_zero_iff_bne_false word).mp
          (congrArg UScalar.val wz)
        exact Bool.noConfusion (eq.symm.trans nonzero)

end Feelite.NarrowPower
