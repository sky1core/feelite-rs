import DivisionQuantumModelNarrow
import Mathlib.Data.Nat.Factorization.Basic

namespace Feelite.QuantumModelNarrow

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open Feelite.QuantumModelArithmetic
open feelite_decnum feelite_decnum.fixed_division
open private scale_scalar power10_u128_correct from DivisionQuantumModelNarrow

private theorem exact_before_padding (n d steps : Nat) (hn : n ≠ 0) (hd : d ≠ 0)
    (exactDiv : d ∣ n * 10 ^ steps) :
    d ∣ n * 10 ^ min steps (max (d.factorization 2) (d.factorization 5)) := by
  let bound := max (d.factorization 2) (d.factorization 5)
  change d ∣ n * 10 ^ min steps bound
  by_cases small : steps ≤ bound
  · simpa only [Nat.min_eq_left small] using exactDiv
  rw [Nat.min_eq_right (Nat.le_of_not_ge small)]
  have tenFactors : (10 : Nat).factorization = Finsupp.single 2 1 + Finsupp.single 5 1 := by
    rw [show (10 : Nat) = 2 * 5 by decide,
      Nat.factorization_mul (by decide) (by decide), (by decide : Nat.Prime 2).factorization,
      (by decide : Nat.Prime 5).factorization]
  have full := (Nat.factorization_le_iff_dvd hd (mul_ne_zero hn (by positivity))).2 exactDiv
  rw [Nat.factorization_mul hn (by positivity), Nat.factorization_pow, tenFactors] at full
  apply (Nat.factorization_le_iff_dvd hd (mul_ne_zero hn (by positivity))).1
  rw [Nat.factorization_mul hn (by positivity), Nat.factorization_pow, tenFactors]
  intro p
  rcases eq_or_ne p 2 with rfl | two
  · simpa using (le_max_left (d.factorization 2) (d.factorization 5)).trans
      (Nat.le_add_left bound (n.factorization 2))
  rcases eq_or_ne p 5 with rfl | five
  · simpa using (le_max_right (d.factorization 2) (d.factorization 5)).trans
      (Nat.le_add_left bound (n.factorization 5))
  have h := full p
  simpa [Finsupp.single_apply, Ne.symm two, Ne.symm five] using h

private theorem twos_are_valuation {width n t : Nat} (hn : n ≠ 0)
    (trailing : TrailingZeros width n t) : t = n.factorization 2 := by
  have dvd := (trailing.2 hn).1
  have prime : Nat.Prime 2 := by decide
  exact (prime.pow_dvd_iff_le_factorization hn).mp dvd |>.antisymm
    ((trailing.2 hn).2 _ ((prime.pow_dvd_iff_le_factorization hn).mpr le_rfl))

private theorem five_loop {ty : UScalarTy} (limit : U32) (five : UScalar ty) (fiveVal : five.val = 5)
    (body : UScalar ty → U32 → Result (ControlFlow (UScalar ty × U32) (UScalar ty × U32)))
    (equation : ∀ coefficient count, body coefficient count =
      (do
        if count < limit then
          let divides ← UScalar.is_multiple_of coefficient five
          if divides then
            let next ← coefficient / five
            let count' ← count + 1#u32
            ok (.cont (next, count'))
          else ok (.done (coefficient, count))
        else ok (.done (coefficient, count))))
    (n : UScalar ty) (_positive : 0 < n.val) :
    ∃ r count, loop (fun (x, k) => body x k) (n, 0#u32) = .ok (r, count) ∧
      n.val = r.val * 5 ^ count.val ∧ count.val ≤ limit.val ∧
      (count.val = limit.val ∨ r.val % 5 ≠ 0) := by
  let inv (state : UScalar ty × U32) : Prop :=
    n.val = state.1.val * 5 ^ state.2.val ∧ state.2.val ≤ limit.val
  let post (state : UScalar ty × U32) : Prop :=
    n.val = state.1.val * 5 ^ state.2.val ∧ state.2.val ≤ limit.val ∧
      (state.2.val = limit.val ∨ state.1.val % 5 ≠ 0)
  have hloop : loop (fun (x, k) => body x k) (n, 0#u32) ⦃ post ⦄ := by
    apply loop.spec_decr_nat (fun state : UScalar ty × U32 => limit.val - state.2.val) inv post
    · rintro ⟨x, count⟩ ⟨value, bound⟩
      dsimp only [Prod.fst, Prod.snd] at *
      rw [equation]
      by_cases earlier : count < limit
      · rw [ite_eq_left earlier]
        have lt : count.val < limit.val := earlier
        by_cases mod : x.val % 5 = 0
        · obtain ⟨q, qRun, qVal⟩ := UScalar.div_spec x (y := five) (by rw [fiveVal]; decide)
          obtain ⟨next, nextRun, nextVal⟩ := checked (U32.add_spec (x := count) (y := 1#u32)
            (by scalar_tac))
          have product : x.val = q.val * 5 := by
            rw [qVal, fiveVal]
            have eq := Nat.mod_add_div x.val 5
            rw [mod, Nat.zero_add, Nat.mul_comm] at eq
            exact eq.symm
          simp only [UScalar.is_multiple_of, fiveVal, mod, beq_self_eq_true, ite_true,
            Std.bind_ok, qRun, nextRun, WP.spec_ok]
          change n.val = x.val * 5 ^ count.val at value
          change next.val = count.val + 1 at nextVal
          change (n.val = q.val * 5 ^ next.val ∧ next.val ≤ limit.val) ∧
            limit.val - next.val < limit.val - count.val
          refine ⟨⟨?_, by omega⟩, by omega⟩
          rw [value, product, nextVal, pow_succ]
          ring
        · simp [UScalar.is_multiple_of, fiveVal, mod, post, value, bound]
      · rw [ite_eq_right earlier, WP.spec_ok]
        change ¬ count.val < limit.val at earlier
        exact ⟨value, bound, Or.inl (show count.val = limit.val by omega)⟩
    · simp [inv]
  obtain ⟨⟨r, count⟩, run, result⟩ := checked hloop
  exact ⟨r, count, run, result⟩

private theorem fullFiveCount {n residual count width : Nat} (hn : 0 < n)
    (fits : n < 2 ^ width) (widthPositive : 0 < width)
    (value : n = residual * 5 ^ count)
    (halt : count = width - 1 ∨ residual % 5 ≠ 0) :
    count = n.factorization 5 := by
  have positive : 0 < residual := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at value; omega
  have clean : residual % 5 ≠ 0 := by
    rcases halt with endCount | nondivisible
    · intro mod
      have rl : 5 ≤ residual := Nat.le_of_dvd positive (Nat.dvd_of_mod_eq_zero mod)
      have exceeds := Nat.mul_le_mul_right (5 ^ count) rl
      have eq : width = count + 1 := by omega
      have twoFive : 2 ^ width ≤ 5 ^ width := Nat.pow_le_pow_left (by decide) _
      have product : 5 ^ width = 5 * 5 ^ count := by
        rw [eq, pow_succ, Nat.mul_comm]
      rw [value] at fits
      exact (not_lt_of_ge (twoFive.trans (product ▸ exceeds))) fits
    · exact nondivisible
  rw [value, Nat.factorization_mul positive.ne' (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 5), Nat.factorization_eq_zero_of_not_dvd
      (fun dvd => clean (Nat.mod_eq_zero_of_dvd dvd)), Nat.zero_add]

private theorem word_remove_fives (n : U64) (limit : U32) (positive : 0 < n.val) :
    ∃ r count, decimal_factors.remove_u64_factors n .Five limit = .ok (r, count) ∧
      n.val = r.val * 5 ^ count.val ∧ count.val ≤ limit.val ∧
      (count.val = limit.val ∨ r.val % 5 ≠ 0) := by
  obtain ⟨r, count, run, value, bound, stop⟩ := five_loop limit (5#u64) rfl
    (decimal_factors.remove_u64_factors_loop1.body limit) (fun _ _ => rfl) n positive
  exact ⟨r, count, by
    unfold decimal_factors.remove_u64_factors
    rw [ite_eq_right (by decide : ¬ core.num.U64.BITS > 64#u32)]
    exact run, value, bound, stop⟩

private theorem word_five_count (n : U64) (positive : 0 < n.val) :
    ∃ r count, U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation n .Five =
      .ok (r, count) ∧ count.val = n.val.factorization 5 := by
  obtain ⟨r, count, run, value, _, stop⟩ := word_remove_fives n 63#u32 positive
  have limit : (core.num.U64.BITS - 1#u32 : Result U32) = .ok 63#u32 := by
    obtain ⟨x, run, val, _⟩ := checked (U32.sub_spec (x := core.num.U64.BITS) (y := 1#u32) (by decide))
    rw [run]
    exact congrArg Result.ok (UScalar.eq_of_val_eq val)
  exact ⟨r, count, by
    simp only [U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation,
      U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor, limit, Std.bind_ok, run],
    fullFiveCount positive n.hBounds (by decide) value stop⟩

private theorem double_word_remove_fives (n : U128) (limit : U32) (positive : 0 < n.val) :
    ∃ r count, decimal_factors.remove_u128_factors n .Five limit = .ok (r, count) ∧
      n.val = r.val * 5 ^ count.val ∧ count.val ≤ limit.val ∧
      (count.val = limit.val ∨ r.val % 5 ≠ 0) := by
  unfold decimal_factors.remove_u128_factors
  rw [ite_eq_left (by decide : core.num.U128.BITS > 64#u32)]
  simp only [Std.lift, Std.bind_ok, core.convert.FromSame.from]
  let maxWord := core.convert.num.FromU128U64.from core.num.U64.MAX
  have maxVal : maxWord.val = 2 ^ 64 - 1 := by
    unfold maxWord
    decide +kernel
  by_cases fits : n.val ≤ 2 ^ 64 - 1
  · have within : n ≤ maxWord := by change n.val ≤ maxWord.val; rwa [maxVal]
    rw [ite_eq_left within]
    let low := UScalar.cast .U64 n
    have lowVal : low.val = n.val := by
      change (UScalar.cast .U64 n).val = n.val
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change n.val < 18446744073709551616; omega)
    obtain ⟨r, count, run, value, bound, stop⟩ := word_remove_fives low limit (lowVal.symm ▸ positive)
    let residual := UScalar.cast .U128 r
    have residualVal : residual.val = r.val := U64.cast_U128_val_eq r
    refine ⟨residual, count, ?_, ?_, bound, ?_⟩
    · simp only [← show low = UScalar.cast .U64 n from rfl, run, Std.bind_ok, residual,
        Std.uncurry_apply_pair]
    · rwa [residualVal, ← lowVal]
    · rwa [residualVal]
  · have outside : ¬ n ≤ maxWord := by change ¬ n.val ≤ maxWord.val; rwa [maxVal]
    rw [ite_eq_right outside]
    obtain ⟨r, count, run, value, bound, stop⟩ := five_loop limit (5#u128) rfl
      (decimal_factors.remove_u128_factors_loop0.body limit) (fun _ _ => rfl) n positive
    exact ⟨r, count, run, value, bound, stop⟩

private theorem double_word_five_count (n : U128) (positive : 0 < n.val) :
    ∃ r count, U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation n .Five =
      .ok (r, count) ∧ count.val = n.val.factorization 5 := by
  obtain ⟨r, count, run, value, _, stop⟩ := double_word_remove_fives n 127#u32 positive
  have limit : (core.num.U128.BITS - 1#u32 : Result U32) = .ok 127#u32 := by
    obtain ⟨x, run, val, _⟩ := checked (U32.sub_spec (x := core.num.U128.BITS) (y := 1#u32) (by decide))
    rw [run]
    exact congrArg Result.ok (UScalar.eq_of_val_eq val)
  exact ⟨r, count, by
    simp only [U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation,
      U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.remove_factor, limit, Std.bind_ok, run],
    fullFiveCount positive n.hBounds (by decide) value stop⟩

private theorem final_prefix_of_exact (n d i j : Nat) (hd : 0 < d) (before : i ≤ j)
    (exactDiv : quotientRemainder n d i = 0) :
    quotientPrefix n d j = quotientPrefix n d i * 10 ^ (j - i) := by
  obtain ⟨tail, rfl⟩ := Nat.exists_eq_add_of_le before
  obtain ⟨value, _⟩ := chunk_divmod n d i tail 0 0 hd hd
    (by simp [exactDiv])
  simpa using value

private theorem padded_quotient (n d steps : Nat) (hn : 0 < n) (hd : 0 < d)
    (exactDiv : quotientRemainder n d steps = 0) :
    let pad := steps - max (d.factorization 2) (d.factorization 5)
    quotientPrefix n d steps / 10 ^ pad =
      quotientPrefix n d (steps - pad) ∧ quotientRemainder n d (steps - pad) = 0 := by
  let pad := steps - max (d.factorization 2) (d.factorization 5)
  have kept : steps - pad = min steps (max (d.factorization 2) (d.factorization 5)) := by
    dsimp [pad]
    omega
  have keptExact : quotientRemainder n d (steps - pad) = 0 := by
    rw [kept]
    exact Nat.mod_eq_zero_of_dvd (exact_before_padding n d steps hn.ne' hd.ne'
      (Nat.dvd_of_mod_eq_zero exactDiv))
  change quotientPrefix n d steps / 10 ^ pad = quotientPrefix n d (steps - pad) ∧ _
  refine ⟨?_, keptExact⟩
  rw [final_prefix_of_exact n d (steps - pad) steps hd (Nat.sub_le ..) keptExact,
    show steps - (steps - pad) = pad by dsimp [pad]; omega]
  exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))

private theorem exact_tail {ty : UScalarTy} (width : Nat)
    (d q : UScalar ty) (shift : I128) (k : U32) (kVal : k.val = shift.val.toNat)
    (shiftRange : k.val ≤ width)
    (trail : Result U32) (two : ∃ t, trail = .ok t ∧ TrailingZeros ty.numBits d.val t.val)
    (valuation : Result (UScalar ty × U32))
    (five : ∃ r f, valuation = .ok (r, f) ∧ f.val = d.val.factorization 5)
    (pow : U32 → Result (UScalar ty))
    (powerCorrect : ∀ k : U32, k.val ≤ width → ∃ factor, pow k = .ok factor ∧ factor.val = 10 ^ k.val)
    (origin : U32 → Result I128)
    (converted : ∀ p, ∃ e, origin p = .ok e ∧ e.val = (p.val : Int))
    (nonzero : 0 < d.val) :
    ∃ reduced remaining, (do
      let twos ← trail
      let (_, fives) ← valuation
      let maxFactors := core.cmp.impls.OrdU32.max twos fives
      let padding := core.num.U32.saturating_sub k maxFactors
      let factor ← pow padding
      let reduced ← q / factor
      let remaining ← origin padding
      ok (reduced, remaining)) = .ok (reduced, remaining) ∧
      let pad := shift.val.toNat - max (d.val.factorization 2) (d.val.factorization 5)
      remaining.val = (pad : Int) ∧ reduced.val = q.val / 10 ^ pad := by
  obtain ⟨twos, tRun, tVal⟩ := two
  obtain ⟨rest, fives, fRun, fVal⟩ := five
  let maxFactors := core.cmp.impls.OrdU32.max twos fives
  let pad := core.num.U32.saturating_sub k maxFactors
  have maxVal : maxFactors.val = max twos.val fives.val := core.cmp.impls.OrdU32.max_val .. 
  have padVal : pad.val = shift.val.toNat - max (d.val.factorization 2) (d.val.factorization 5) := by
    have t := twos_are_valuation nonzero.ne' tVal
    change (BitVec.ofNat 32 (k.val - maxFactors.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k.val - maxFactors.val < 2 ^ 32 from (Nat.sub_le ..).trans_lt k.hBounds),
      kVal, maxVal, t, fVal]
  have padFits : pad.val ≤ width := by rw [padVal, ← kVal]; exact (Nat.sub_le ..).trans shiftRange
  obtain ⟨factor, factorRun, factorVal⟩ := powerCorrect pad padFits
  obtain ⟨reduced, reducedRun, reducedVal⟩ := UScalar.div_spec q (y := factor)
    (by rw [factorVal]; positivity)
  obtain ⟨remaining, remainingRun, remainingVal⟩ := converted pad
  refine ⟨reduced, remaining, ?_, ?_⟩
  · simp only [tRun, fRun, Std.bind_tc_eq, Std.bind_ok,
      ← show pad = core.num.U32.saturating_sub k (core.cmp.impls.OrdU32.max twos fives) from rfl,
      factorRun, reducedRun, remainingRun]
  · exact ⟨by rw [remainingVal, padVal], by rw [reducedVal, factorVal, padVal]⟩


private theorem scaled_word_exact (c : StandardLibraryContracts extracted) (n d : U64) (shift : I128)
    (positive : 0 < n.val) (divisor : 0 < d.val) (nonnegative : 0 ≤ shift.val)
    (fits : n.val * 10 ^ shift.val.toNat < 2 ^ 64)
    (exactDiv : quotientRemainder n.val d.val shift.val.toNat = 0)
    (shiftPositive : 0 < shift.val) :
    ∃ q r remaining, U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem
        n d shift = .ok (.Ok (q, r, remaining)) ∧ r.val = 0 ∧
      let pad := shift.val.toNat - max (d.val.factorization 2) (d.val.factorization 5)
      remaining.val = (pad : Int) ∧ q.val = quotientPrefix n.val d.val (shift.val.toNat - pad) := by
  have places : shift.val.toNat ≤ 19 := by
    by_contra! above
    have l := (Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) (show 20 ≤ shift.val.toNat from above)).trans
      (Nat.le_mul_of_pos_left _ positive)
    exact (not_le_of_gt (fits.trans (by decide : 2 ^ 64 < 10 ^ 20))) l
  obtain ⟨k, factor, kVal, rfl, powerRun, scaleVal⟩ := scale_scalar decimal_limb.small_power10
    Feelite.QuantumPrimitiveContracts.small_power10_correct n shift nonnegative places (by decide) fits
  let scaled := core.num.U64.wrapping_mul n factor
  obtain ⟨q, r, divRun, qVal, rVal⟩ := word_div_rem_correct scaled d divisor
  change scaled.val = _ at scaleVal
  rw [scaleVal] at qVal rVal
  have remainder : r.val = 0 := rVal.trans exactDiv
  have zeroRemainder : r = 0#u64 := UScalar.eq_of_val_eq remainder
  have nonzeroShift : shift ≠ 0#i128 := fun h => by rw [h] at shiftPositive; contradiction
  obtain ⟨twos, tRun, trailing⟩ := c.trailingZeros64 d
  obtain ⟨rest, fives, fRun, valuation⟩ := word_five_count d divisor
  obtain ⟨reduced, remaining, tail, restVal, reducedVal⟩ := exact_tail 19 d q shift
    (IScalar.hcast .U32 shift) kVal (kVal.symm ▸ places) (extracted.trailingZeros64 d)
    ⟨twos, tRun, trailing⟩
    (U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation d .Five)
    ⟨rest, fives, fRun, valuation⟩ decimal_limb.small_power10
    Feelite.QuantumPrimitiveContracts.small_power10_correct I128.Insts.CoreConvertFromU32.from c.fromU32 divisor
  refine ⟨reduced, r, remaining, ?_, remainder, restVal, ?_⟩
  · simp only [U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem,
      Std.lift, Std.bind_ok, powerRun, ← show scaled = core.num.U64.wrapping_mul n factor from rfl,
      divRun, core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair, zeroRemainder,
      bne_self_eq_false, Bool.false_eq_true, ite_false, nonzeroShift]
    let padComputation : Result (U64 × I128) := do
      let twos ← core.num.U64.trailing_zeros d
      let (_, fives) ← U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation d .Five
      let pad := core.num.U32.saturating_sub (IScalar.hcast .U32 shift)
        (core.cmp.impls.OrdU32.max twos fives)
      let factor ← decimal_limb.small_power10 pad
      let reduced ← q / factor
      let remaining ← I128.Insts.CoreConvertFromU32.from pad
      ok (reduced, remaining)
    have run := congrArg (fun computation => Std.bind computation
      (fun (q, left) => (Result.ok (.Ok (q, 0#u64, left)) :
        Result (core.result.Result (U64 × U64 × I128) CompactDivisionError))))
      (show padComputation = .ok (reduced, remaining) from tail)
    change core.num.U64.trailing_zeros d = .ok twos at tRun
    simp only [padComputation, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair,
      tRun, fRun] at run ⊢
    exact run
  · rw [reducedVal, qVal]
    exact (padded_quotient n.val d.val _ positive divisor exactDiv).1


private theorem scaled_double_word_exact (c : StandardLibraryContracts extracted) (n d : U128) (shift : I128)
    (positive : 0 < n.val) (divisor : 0 < d.val) (nonnegative : 0 ≤ shift.val)
    (fits : n.val * 10 ^ shift.val.toNat < 2 ^ 128)
    (exactDiv : quotientRemainder n.val d.val shift.val.toNat = 0)
    (shiftPositive : 0 < shift.val) :
    ∃ q r remaining, U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem
        n d shift = .ok (.Ok (q, r, remaining)) ∧ r.val = 0 ∧
      let pad := shift.val.toNat - max (d.val.factorization 2) (d.val.factorization 5)
      remaining.val = (pad : Int) ∧ q.val = quotientPrefix n.val d.val (shift.val.toNat - pad) := by
  have places : shift.val.toNat ≤ 38 := by
    by_contra! above
    have l := (Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) (show 39 ≤ shift.val.toNat from above)).trans
      (Nat.le_mul_of_pos_left _ positive)
    exact (not_le_of_gt (fits.trans (by decide : 2 ^ 128 < 10 ^ 39))) l
  obtain ⟨k, factor, kVal, rfl, powerRun, scaleVal⟩ := scale_scalar decimal_limb.power10_u128
    power10_u128_correct n shift nonnegative places (by decide) fits
  let scaled := core.num.U128.wrapping_mul n factor
  obtain ⟨q, r, divRun, qVal, rVal⟩ := double_word_div_rem_correct scaled d divisor
  change scaled.val = _ at scaleVal
  rw [scaleVal] at qVal rVal
  have remainder : r.val = 0 := rVal.trans exactDiv
  have zeroRemainder : r = 0#u128 := UScalar.eq_of_val_eq remainder
  have nonzeroShift : shift ≠ 0#i128 := fun h => by rw [h] at shiftPositive; contradiction
  obtain ⟨twos, tRun, trailing⟩ := c.trailingZeros128 d
  obtain ⟨rest, fives, fRun, valuation⟩ := double_word_five_count d divisor
  obtain ⟨reduced, remaining, tail, restVal, reducedVal⟩ := exact_tail 38 d q shift
    (IScalar.hcast .U32 shift) kVal (kVal.symm ▸ places) (extracted.trailingZeros128 d)
    ⟨twos, tRun, trailing⟩
    (U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation d .Five)
    ⟨rest, fives, fRun, valuation⟩ decimal_limb.power10_u128
    power10_u128_correct I128.Insts.CoreConvertFromU32.from c.fromU32 divisor
  refine ⟨reduced, r, remaining, ?_, remainder, restVal, ?_⟩
  · simp only [U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem,
      Std.lift, Std.bind_ok, powerRun, ← show scaled = core.num.U128.wrapping_mul n factor from rfl,
      divRun, core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair, zeroRemainder,
      bne_self_eq_false, Bool.false_eq_true, ite_false, nonzeroShift]
    let padComputation : Result (U128 × I128) := do
      let twos ← core.num.U128.trailing_zeros d
      let (_, fives) ← U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.valuation d .Five
      let pad := core.num.U32.saturating_sub (IScalar.hcast .U32 shift)
        (core.cmp.impls.OrdU32.max twos fives)
      let factor ← decimal_limb.power10_u128 pad
      let reduced ← q / factor
      let remaining ← I128.Insts.CoreConvertFromU32.from pad
      ok (reduced, remaining)
    have run := congrArg (fun computation => Std.bind computation
      (fun (q, left) => (Result.ok (.Ok (q, 0#u128, left)) :
        Result (core.result.Result (U128 × U128 × I128) CompactDivisionError))))
      (show padComputation = .ok (reduced, remaining) from tail)
    change core.num.U128.trailing_zeros d = .ok twos at tRun
    simp only [padComputation, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair,
      tRun, fRun] at run ⊢
    exact run
  · rw [reducedVal, qVal]
    exact (padded_quotient n.val d.val _ positive divisor exactDiv).1

open private hasStop from DivisionCorePremises

private theorem scalar_quantum_exact_positive {ty : UScalarTy}
    (inst : wide.DivisionCoefficient (UScalar ty)) (n d : UScalar ty) (delta quantum : I128)
    (domain : InScalarQuantumDomain ty.numBits n.val d.val delta.val quantum.val)
    (width : 2 ^ ty.numBits ≤ capacity) (positive : quantum.val < delta.val)
    (exactDiv : quotientRemainder n.val d.val (delta.val - quantum.val).toNat = 0)
    (scale : ∀ shift : I128, shift.val = delta.val - quantum.val →
      ∃ q r remaining, inst.scaled_div_rem n d shift = .ok (.Ok (q, r, remaining)) ∧
        r.val = 0 ∧
        let pad := shift.val.toNat - max (d.val.factorization 2) (d.val.factorization 5)
        remaining.val = (pad : Int) ∧
        q.val = quotientPrefix n.val d.val (shift.val.toNat - pad))
    (midpoint : ∀ r, r.val ≤ d.val → inst.midpoint r d = .ok (compare (2 * r.val) d.val))
    (isZero : ∀ r, inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst.is_zero
      r = .ok (decide (r.val = 0))) :
    ∃ result, wide.quantum_quotient inst n d delta quantum = .ok result ∧
      ScalarQuantumResultMatches (fun n : UScalar ty => n.val)
        (scalarQuantumFields ty.numBits n.val d.val delta.val quantum.val) result := by
  obtain ⟨hn, hd, dl, dh, ql, qh, _, scaled, _⟩ := domain
  let steps := (delta.val - quantum.val).toNat
  let pad := steps - max (d.val.factorization 2) (d.val.factorization 5)
  let kept := steps - pad
  have keptExact := (padded_quotient n.val d.val steps hn hd exactDiv).2
  let i := Nat.find (hasStop n.val d.val steps)
  have iKept : i ≤ kept := Nat.find_min' _ (Or.inr keptExact)
  have iLe : i ≤ steps := iKept.trans (Nat.sub_le ..)
  have atStop := Nat.find_spec (hasStop n.val d.val steps)
  have exactAtStop : quotientRemainder n.val d.val i = 0 := by
    rcases atStop with equal | zero
    · change i = steps at equal
      rw [equal]
      exact exactDiv
    · exact zero
  have past : ∀ j < i, quotientRemainder n.val d.val j ≠ 0 := by
    intro j before zero
    exact (Nat.not_lt_of_ge (Nat.find_min' (hasStop n.val d.val steps) (Or.inr zero))) before
  have prefixFit : quotientPrefix n.val d.val i < 2 ^ ty.numBits :=
    ((prefix_mono n.val d.val iLe).trans (Nat.div_le_self ..)).trans_lt scaled
  have fields := fields_at_fitting_stop n.val d.val i positive.le iLe (Or.inr exactAtStop)
    past (prefixFit.trans_le width)
  have bounds : I128.min ≤ delta.val - quantum.val ∧ delta.val - quantum.val ≤ I128.max := by
    rw [I128.min_eq, I128.max_eq]
    omega
  obtain ⟨shift, shiftRun, shiftVal⟩ := checked (I128.sub_spec (x := delta) (y := quantum) bounds.1 bounds.2)
  obtain ⟨q, r, remaining, call, remainder, rp⟩ := scale shift shiftVal
  dsimp at rp
  rw [shiftVal] at rp
  obtain ⟨remainVal, qVal⟩ := rp
  have padBound : pad ≤ steps := Nat.sub_le ..
  have stepVal : (steps : Int) = delta.val - quantum.val := Int.toNat_of_nonneg (by omega)
  have addition : I128.min ≤ quantum.val + remaining.val ∧ quantum.val + remaining.val ≤ I128.max := by
    change remaining.val = (pad : Int) at remainVal
    rw [I128.min_eq, I128.max_eq]
    omega
  obtain ⟨e, expRun, expVal⟩ := checked (I128.add_spec (x := quantum) (y := remaining) addition.1 addition.2)
  have known : q.val = quotientPrefix n.val d.val i * 10 ^ (kept - i) := by
    rw [qVal]
    exact final_prefix_of_exact n.val d.val i kept hd iKept exactAtStop
  have normalizedExp : e.val ≤ delta.val - (i : Int) := by
    change remaining.val = (pad : Int) at remainVal
    dsimp [kept] at iKept
    omega
  have places : (delta.val - (i : Int) - e.val).toNat = kept - i := by
    change remaining.val = (pad : Int) at remainVal
    dsimp [kept]
    omega
  refine ⟨.Ok ⟨q, e, compare 0 d.val, false⟩, ?_, ?_⟩
  · have active : ¬ shift < 0#i128 := by change ¬ shift.val < 0; omega
    have rLe : r.val ≤ d.val := by rw [remainder]; omega
    unfold wide.quantum_quotient
    simp only [shiftRun, Std.bind_ok, active, ite_false, call, core.result.Result.Insts.CoreOpsTry.branch,
      Std.uncurry_apply_pair, expRun, midpoint r rLe, isZero, remainder]
    rfl
  · rw [scalarQuantumFields, fields]
    simp only [Option.filter, prefixFit, decide_true, ite_true, ScalarQuantumResultMatches]
    rw [places, exactAtStop]
    exact ⟨normalizedExp, known, by simp, rfl, rfl⟩

theorem word_quantum_nonnegative (c : StandardLibraryContracts extracted) (n d : U64) (delta quantum : I128)
    (domain : InScalarQuantumDomain 64 n.val d.val delta.val quantum.val)
    (nonnegative : quantum.val ≤ delta.val) :
    ∃ result, wide.quantum_quotient U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n d delta quantum = .ok result ∧ ScalarQuantumResultMatches (fun n : U64 => n.val)
        (scalarQuantumFields 64 n.val d.val delta.val quantum.val) result := by
  by_cases keep : quotientRemainder n.val d.val (delta.val - quantum.val).toNat ≠ 0 ∨ delta.val = quantum.val
  · exact word_quantum_without_padding n d delta quantum domain nonnegative keep
  · push Not at keep
    have input := domain
    obtain ⟨hn, hd, _, _, _, _, _, cap, _⟩ := input
    apply scalar_quantum_exact_positive _ n d delta quantum domain (by decide) (by omega) keep.1
    · intro shift value
      exact scaled_word_exact c n d shift hn hd (by omega) (value.symm ▸ cap)
        (value.symm ▸ keep.1) (by omega)
    · exact fun r h => word_midpoint_correct r d h
    · intro r
      change Result.ok (decide (r = 0#u64)) = Result.ok (decide (r.val = 0))
      simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl]

theorem double_word_quantum_nonnegative (c : StandardLibraryContracts extracted) (n d : U128) (delta quantum : I128)
    (domain : InScalarQuantumDomain 128 n.val d.val delta.val quantum.val)
    (nonnegative : quantum.val ≤ delta.val) :
    ∃ result, wide.quantum_quotient U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n d delta quantum = .ok result ∧ ScalarQuantumResultMatches (fun n : U128 => n.val)
        (scalarQuantumFields 128 n.val d.val delta.val quantum.val) result := by
  by_cases keep : quotientRemainder n.val d.val (delta.val - quantum.val).toNat ≠ 0 ∨ delta.val = quantum.val
  · exact double_word_quantum_without_padding n d delta quantum domain nonnegative keep
  · push Not at keep
    have input := domain
    obtain ⟨hn, hd, _, _, _, _, _, cap, _⟩ := input
    apply scalar_quantum_exact_positive _ n d delta quantum domain (by decide) (by omega) keep.1
    · intro shift value
      exact scaled_double_word_exact c n d shift hn hd (by omega) (value.symm ▸ cap)
        (value.symm ▸ keep.1) (by omega)
    · exact fun r h => double_word_midpoint_correct r d h
    · intro r
      change Result.ok (decide (r = 0#u128)) = Result.ok (decide (r.val = 0))
      simp only [UScalar.eq_equiv, show (0#u128).val = 0 from rfl]

end Feelite.QuantumModelNarrow
