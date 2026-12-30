import DivisionLimbQuotientNarrow
import DivisionQuantumScalarWidth
import DivisionQuantumModelLoop
import DivisionQuantumModelFinish
import DivisionQuantumNegativeShift

namespace Feelite.QuantumModelNarrow
open Aeneas Aeneas.Std Result
open private subtract_exact compare_complement from DivisionQuantumModelFinish
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open Feelite.QuantumControl Feelite.QuantumModelArithmetic Feelite.QuantumModelInvariant Feelite.QuantumModelLoop
open Feelite.QuantumPrimitiveContracts
open Feelite.DivisionLimbQuotientNarrow
open feelite_decnum feelite_decnum.fixed_division

theorem quantum_model_contract
    (iterCmp : IterCmpPremise)
    (sub : CombinePremise radix_carry.combine_equal_width.byOp)
    (drop : AggregateDecimalDownshift.ContractsUpTo 4 8)
    (carry : CarryMulAdd)
    (first : FirstWordMut) (widen : WidenPlaces) :
    QuantumPremise (wide.quantum_quotient
      Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient) := by
  let division : Primitives :=
    ⟨iterCmp, fun it hi hs => drop.searchLast it hi (by rcases hs with h | h <;> omega), sub⟩
  have div : Feelite.QuantumNegativeShift.FixedDivisionPremise :=
    fixed_scaled_div_rem_correct_narrow division
  have cmp : QuantumModelFinish.ComparePremise := compare_correct_narrow division
  intro n d delta quantum domain
  by_cases hn : delta.val < quantum.val
  · have four : AggregateDecimalDownshift.ContractsUpTo 4 4 :=
      ⟨fun it start width => drop.searchLast it start (width.trans (by decide)),
        drop.usedLength, drop.division⟩
    exact Feelite.QuantumNegativeShift.quantumQuotient_negative div four n d delta quantum domain hn
  obtain ⟨_, hd, hlo, hhi, hqlo, hqhi⟩ := domain
  have hq := Int.le_of_not_gt hn
  have hlo' : I128.min ≤ delta.val - quantum.val := by
    rw [I128.min_eq]
    norm_num at hlo
    omega
  have hhi' : delta.val - quantum.val ≤ I128.max := by
    rw [I128.max_eq]
    norm_num at hhi
    omega
  obtain ⟨shift, hshift, hval⟩ := checked
    (I128.sub_spec (x := delta) (y := quantum) hlo' hhi')
  have hshift_nonnegative : ¬ shift < 0#i128 := by
    change ¬ shift.val < 0
    omega
  obtain ⟨q, r, hdiv, hr, he⟩ := div n d hd
  rw [Nat.mul_comm (coefficientValue q)] at he
  have hquo : coefficientValue q = coefficientValue n / coefficientValue d := by
    rw [he, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hrem : coefficientValue r = coefficientValue n % coefficientValue d := by
    rw [he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
  let initial : LoopState := ⟨q, r, shift⟩
  have hinit : LoopInv (coefficientValue n) (coefficientValue d) delta.val quantum initial := by
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
    · simpa [initial] using hval
    · simpa [initial, quotientPrefix] using hquo
    · simpa [initial, quotientRemainder] using hrem
    · intro j h
      omega
  obtain ⟨out, hrun, hpost⟩ := checked
    (loop_correct division carry first widen (coefficientValue n) d delta.val quantum hq hd initial hinit)
  have nonzero : coefficientValue (d : Uint256) ≠ 0 := Nat.ne_of_gt hd
  have scaled : Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem n d shift =
      .ok out := by
    simp only [Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem,
      wide.checked_divisor, NonzeroDivisor.new, is_zero_correct, nonzero, decide_false,
      Bool.false_eq_true, ite_false, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hdiv]
    exact hrun
  change ∃ result, wide.quantum_quotient Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n d delta quantum = .ok result ∧ _
  unfold wide.quantum_quotient
  simp only [hshift, Std.bind_ok, hshift_nonnegative, ite_false]
  rw [scaled, Std.bind_ok]
  cases out with
  | Err error =>
    cases error <;> try contradiction
    refine ⟨.Err .Unrepresentable, ?_, ?_⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      simp only [Std.bind_tc_eq, Std.bind_ok, core.convert.FromSame.from]
    · rw [show quantumFields _ _ _ _ = none from hpost]
      trivial
  | Ok state =>
    obtain ⟨a, b, places⟩ := state
    obtain ⟨i, inv, halt⟩ := hpost
    have place : places.val = delta.val - quantum.val - (i : Int) := inv.place
    have iLe := inv.index
    have steps : ((delta.val - quantum.val).toNat : Int) = delta.val - quantum.val :=
      Int.toNat_of_nonneg (by omega)
    have upper : quantum.val + places.val ≤ I128.max := by rw [I128.max_eq]; omega
    have lower : I128.min ≤ quantum.val + places.val := by rw [I128.min_eq]; omega
    obtain ⟨e, eRun, eVal⟩ := checked (I128.add_spec (x := quantum) (y := places) lower upper)
    have remainder : coefficientValue b = quotientRemainder (coefficientValue n) (coefficientValue d) i :=
      inv.remainder
    have remBound : coefficientValue b < coefficientValue d :=
      remainder.trans_lt (Nat.mod_lt _ hd)
    have cmpRun : Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.midpoint b d =
        .ok (compare (2 * coefficientValue b) (coefficientValue d)) := by
      unfold Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.midpoint
      obtain ⟨complement, run, value⟩ := subtract_exact sub d b remBound.le
      have cmpVal := cmp b.to_slice complement.to_slice (uint256_slice_length _) (uint256_slice_length _)
      rw [slice_array_val, slice_array_val, ← coefficient_words, ← coefficient_words,
        value, compare_complement _ _ remBound.le] at cmpVal
      simp only [run, Std.bind_ok, Std.lift]
      exact cmpVal
    let packet := wide.QuantumQuotient.mk a e (compare (2 * coefficientValue b) (coefficientValue d))
      (coefficientValue b != 0)
    refine ⟨.Ok packet, ?_, ?_⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      change (do
        let exp ← quantum + places
        let midpoint ← Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.midpoint b d
        let zero ← Uint256.is_zero b
        ok (core.result.Result.Ok (wide.QuantumQuotient.mk a exp midpoint (!zero)))) =
          .ok (.Ok packet)
      by_cases zero : coefficientValue b = 0 <;>
        simp [eRun, Std.bind_tc_eq, cmpRun, is_zero_correct, zero, packet]
    · have fit : quotientPrefix (coefficientValue n) (coefficientValue d) i < capacity :=
        inv.coefficient.symm ▸ coefficientValue_lt a
      have halted : i = (delta.val - quantum.val).toNat ∨
          quotientRemainder (coefficientValue n) (coefficientValue d) i = 0 := by
        simpa only [← remainder] using halt
      rw [fields_at_fitting_stop _ _ _ hq inv.index halted inv.past fit]
      exact ⟨inv.coefficient, show e.val = delta.val - (i : Int) by omega,
        congrArg (fun r => compare (2 * r) (coefficientValue d)) remainder,
        congrArg (· != 0) remainder⟩

private theorem scalar_div_rem {ty : UScalarTy} (n d : UScalar ty) (positive : 0 < d.val) :
    ∃ q r, (do
      let q ← n / d
      let multiple ← q * d
      let r ← n - multiple
      ok (.Ok (q, r)) : Result (core.result.Result (UScalar ty × UScalar ty) CompactDivisionError)) =
        .ok (.Ok (q, r)) ∧ q.val = n.val / d.val ∧ r.val = n.val % d.val := by
  obtain ⟨q, qRun, qVal⟩ := UScalar.div_spec n positive.ne'
  have pBound : q.val * d.val ≤ n.val := by rw [qVal]; exact Nat.div_mul_le_self n.val d.val
  have fit : n.val ≤ UScalar.max ty := by
    rw [UScalar.max_def]
    have := n.hBounds
    omega
  obtain ⟨multiple, mulRun, mulVal⟩ := checked (UScalar.mul_spec (x := q) (y := d) (pBound.trans fit))
  obtain ⟨r, subRun, subVal, _⟩ := checked (UScalar.sub_spec (x := n) (y := multiple) (mulVal.symm ▸ pBound))
  refine ⟨q, r, by simp only [qRun, mulRun, subRun, Std.bind_ok], qVal, ?_⟩
  rw [subVal, mulVal, qVal, Nat.mul_comm]
  have balance := Nat.mod_add_div n.val d.val
  omega

theorem word_div_rem_correct (n d : U64) (positive : 0 < d.val) :
    ∃ q r, U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.div_rem n d =
      .ok (.Ok (q, r)) ∧ q.val = n.val / d.val ∧ r.val = n.val % d.val :=
  scalar_div_rem n d positive

theorem double_word_div_rem_correct (n d : U128) (positive : 0 < d.val) :
    ∃ q r, U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.div_rem n d =
      .ok (.Ok (q, r)) ∧ q.val = n.val / d.val ∧ r.val = n.val % d.val :=
  scalar_div_rem n d positive

private theorem scalar_midpoint {ty : UScalarTy} (r d : UScalar ty) (bound : r.val ≤ d.val) :
    ∃ complement, (d - r : Result (UScalar ty)) = .ok complement ∧
      compare r.val complement.val = compare (2 * r.val) d.val := by
  obtain ⟨complement, run, value, _⟩ := checked (UScalar.sub_spec (x := d) (y := r) bound)
  exact ⟨complement, run, by rw [value]; exact compare_complement _ _ bound⟩

theorem word_midpoint_correct (r d : U64) (bound : r.val ≤ d.val) :
    U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.midpoint r d =
      .ok (compare (2 * r.val) d.val) := by
  obtain ⟨complement, run, expected⟩ := scalar_midpoint r d bound
  simp only [U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.midpoint, run, Std.bind_ok,
    core.cmp.impls.OrdU64.cmp, expected]

theorem double_word_midpoint_correct (r d : U128) (bound : r.val ≤ d.val) :
    U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.midpoint r d =
      .ok (compare (2 * r.val) d.val) := by
  obtain ⟨complement, run, expected⟩ := scalar_midpoint r d bound
  simp only [U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.midpoint, run, Std.bind_ok,
    core.cmp.impls.OrdU128.cmp, expected]

private theorem power10_u128_correct (places : U32) (bound : places.val ≤ 38) :
    ∃ divisor, decimal_limb.power10_u128 places = .ok divisor ∧ divisor.val = 10 ^ places.val := by
  obtain ⟨table, run, rows⟩ := Feelite.DivisionQuantumScalarWidth.powers10_correct
  let i := UScalar.cast .Usize places
  have iVal : i.val = places.val := U32.cast_Usize_val_eq places
  obtain ⟨row, read, rowVal⟩ := checked
    (Array.index_usize_spec table i (by
      change i.val < table.val.length
      rw [Array.length_eq]
      change i.val < 78
      rw [iVal]
      omega))
  obtain ⟨low, high, a, b, words⟩ := four_words row.val row.property
  obtain ⟨divisor, packed, value⟩ := Feelite.DivisionQuantumScalarWidth.coefficient_u128_correct low high
  refine ⟨divisor, ?_, ?_⟩
  · unfold decimal_limb.power10_u128
    rw [run, Std.bind_ok]
    simp only [Std.lift, Std.bind_ok]
    rw [read, Std.bind_ok]
    simpa only [Array.index_usize, Array.getElem?_Usize_eq, words,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok] using packed
  · have rowValue : wordsValue row.val = 10 ^ places.val := by
      rw [rowVal]
      simpa only [iVal] using rows i.val (by rw [iVal]; exact bound.trans_lt (by decide))
    have below : (10 : Nat) ^ places.val < radix ^ 2 :=
      (Nat.pow_le_pow_right (by decide) bound).trans_lt (by decide)
    rw [words] at rowValue
    change low.val + radix * (high.val + radix * (a.val + radix * b.val)) = _ at rowValue
    rw [value, ← rowValue]
    change low.val + 18446744073709551616 * high.val =
      low.val + 18446744073709551616 *
        (high.val + 18446744073709551616 * (a.val + 18446744073709551616 * b.val))
    change 10 ^ places.val < 340282366920938463463374607431768211456 at below
    change low.val + 18446744073709551616 *
      (high.val + 18446744073709551616 * (a.val + 18446744073709551616 * b.val)) = _ at rowValue
    omega

private theorem scale_scalar {ty : UScalarTy} {places : Nat}
    (power : U32 → Result (UScalar ty))
    (powerCorrect : ∀ k : U32, k.val ≤ places → ∃ factor, power k = .ok factor ∧ factor.val = 10 ^ k.val)
    (n : UScalar ty) (shift : I128) (shiftNonnegative : 0 ≤ shift.val)
    (shiftBound : shift.val.toNat ≤ places) (placesBound : places < 2 ^ 32)
    (fits : n.val * 10 ^ shift.val.toNat < 2 ^ ty.numBits) :
    ∃ k factor, (IScalar.hcast .U32 shift).val = shift.val.toNat ∧
      k = IScalar.hcast .U32 shift ∧ power k = .ok factor ∧
      (UScalar.wrapping_mul n factor).val = n.val * 10 ^ shift.val.toNat := by
  let k := IScalar.hcast .U32 shift
  have kVal : k.val = shift.val.toNat := by
    have cast := (WP.spec_ok k).mp (IScalar.hcast_inBounds_spec .U32 shift (by
      have hi : shift.val.toNat < 4294967296 := shiftBound.trans_lt placesBound
      have max : (UScalar.max .U32 : Int) = 4294967295 := by rw [UScalar.max_def]; decide
      omega))
    omega
  obtain ⟨factor, run, value⟩ := powerCorrect k (kVal.symm ▸ shiftBound)
  exact ⟨k, factor, kVal, rfl, run, by
    rw [UScalar.wrapping_mul_val_eq, UScalar.size_def, value, kVal, Nat.mod_eq_of_lt fits]⟩

theorem scaled_word_without_padding (n d : U64) (shift : I128)
    (positive : 0 < n.val) (divisor : 0 < d.val) (nonnegative : 0 ≤ shift.val)
    (fits : n.val * 10 ^ shift.val.toNat < 2 ^ 64)
    (unreduced : (n.val * 10 ^ shift.val.toNat) % d.val ≠ 0 ∨ shift.val = 0) :
    ∃ q r, U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem n d shift =
      .ok (.Ok (q, r, 0#i128)) ∧
      q.val = n.val * 10 ^ shift.val.toNat / d.val ∧
      r.val = n.val * 10 ^ shift.val.toNat % d.val := by
  have places : shift.val.toNat ≤ 19 := by
    by_contra! above
    have l := (Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) (show 20 ≤ shift.val.toNat from above)).trans
      (Nat.le_mul_of_pos_left _ positive)
    exact (not_le_of_gt (fits.trans (by decide : 2 ^ 64 < 10 ^ 20))) l
  obtain ⟨k, factor, _, rfl, powerRun, scaleVal⟩ := scale_scalar decimal_limb.small_power10
    Feelite.QuantumPrimitiveContracts.small_power10_correct n shift nonnegative places (by decide) fits
  let scaled := core.num.U64.wrapping_mul n factor
  obtain ⟨q, r, divRun, qVal, rVal⟩ := word_div_rem_correct scaled d divisor
  change scaled.val = _ at scaleVal
  rw [scaleVal] at qVal rVal
  refine ⟨q, r, ?_, qVal, rVal⟩
  simp only [U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem,
    Std.lift, Std.bind_ok, powerRun, ← show scaled = core.num.U64.wrapping_mul n factor from rfl,
    divRun, core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair]
  rcases unreduced with nonzero | zero
  · have rv : r ≠ 0#u64 := fun equal => nonzero (by rw [equal] at rVal; exact rVal.symm)
    simp [rv]
  · have sv : shift = 0#i128 := IScalar.eq_of_val_eq zero
    simp [sv]

theorem scaled_double_word_without_padding (n d : U128) (shift : I128)
    (positive : 0 < n.val) (divisor : 0 < d.val) (nonnegative : 0 ≤ shift.val)
    (fits : n.val * 10 ^ shift.val.toNat < 2 ^ 128)
    (unreduced : (n.val * 10 ^ shift.val.toNat) % d.val ≠ 0 ∨ shift.val = 0) :
    ∃ q r, U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem n d shift =
      .ok (.Ok (q, r, 0#i128)) ∧
      q.val = n.val * 10 ^ shift.val.toNat / d.val ∧
      r.val = n.val * 10 ^ shift.val.toNat % d.val := by
  have places : shift.val.toNat ≤ 38 := by
    by_contra! above
    have l := (Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) (show 39 ≤ shift.val.toNat from above)).trans
      (Nat.le_mul_of_pos_left _ positive)
    exact (not_le_of_gt (fits.trans (by decide : 2 ^ 128 < 10 ^ 39))) l
  obtain ⟨k, factor, _, rfl, powerRun, scaleVal⟩ := scale_scalar decimal_limb.power10_u128
    power10_u128_correct n shift nonnegative places (by decide) fits
  let scaled := core.num.U128.wrapping_mul n factor
  obtain ⟨q, r, divRun, qVal, rVal⟩ := double_word_div_rem_correct scaled d divisor
  change scaled.val = _ at scaleVal
  rw [scaleVal] at qVal rVal
  refine ⟨q, r, ?_, qVal, rVal⟩
  simp only [U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.scaled_div_rem,
    Std.lift, Std.bind_ok, powerRun, ← show scaled = core.num.U128.wrapping_mul n factor from rfl,
    divRun, core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair]
  rcases unreduced with nonzero | zero
  · have rv : r ≠ 0#u128 := fun equal => nonzero (by rw [equal] at rVal; exact rVal.symm)
    simp [rv]
  · have sv : shift = 0#i128 := IScalar.eq_of_val_eq zero
    simp [sv]

private theorem scalar_quantum_without_padding {ty : UScalarTy}
    (inst : wide.DivisionCoefficient (UScalar ty)) (n d : UScalar ty) (delta quantum : I128)
    (domain : InScalarQuantumDomain ty.numBits n.val d.val delta.val quantum.val)
    (width : 2 ^ ty.numBits ≤ capacity) (nonnegative : quantum.val ≤ delta.val)
    (unreduced : quotientRemainder n.val d.val (delta.val - quantum.val).toNat ≠ 0 ∨ delta.val = quantum.val)
    (scale : ∀ shift : I128, shift.val = delta.val - quantum.val →
      ∃ q r, inst.scaled_div_rem n d shift = .ok (.Ok (q, r, 0#i128)) ∧
        q.val = quotientPrefix n.val d.val shift.val.toNat ∧
        r.val = quotientRemainder n.val d.val shift.val.toNat)
    (midpoint : ∀ r, r.val ≤ d.val → inst.midpoint r d = .ok (compare (2 * r.val) d.val))
    (isZero : ∀ r, inst.decimal_discardDiscardCoefficientInst.fixed_exactnormalizedCoefficientInst.NormalizationInst.is_zero
      r = .ok (decide (r.val = 0))) :
    ∃ result, wide.quantum_quotient inst n d delta quantum = .ok result ∧
      ScalarQuantumResultMatches (fun n : UScalar ty => n.val)
        (scalarQuantumFields ty.numBits n.val d.val delta.val quantum.val) result := by
  obtain ⟨_, hd, dl, dh, ql, qh, _, scaled, _⟩ := domain
  let steps := (delta.val - quantum.val).toNat
  have past : ∀ i < steps, quotientRemainder n.val d.val i ≠ 0 := by
    intro i prior zero
    rcases unreduced with final | equal
    · exact final (exact_chunk_stays_exact prior.le zero)
    · dsimp [steps] at prior
      omega
  have bounds : I128.min ≤ delta.val - quantum.val ∧ delta.val - quantum.val ≤ I128.max := by
    rw [I128.min_eq, I128.max_eq]
    omega
  obtain ⟨shift, shiftRun, shiftVal⟩ := checked (I128.sub_spec (x := delta) (y := quantum) bounds.1 bounds.2)
  have active : ¬ shift < 0#i128 := by change ¬ shift.val < 0; omega
  obtain ⟨q, r, call, qVal, rVal⟩ := scale shift shiftVal
  rw [shiftVal] at qVal rVal
  have rLe : r.val ≤ d.val := by rw [rVal]; exact (Nat.mod_lt _ hd).le
  have exp : (quantum + 0#i128 : Result I128) = .ok quantum := by
    obtain ⟨value, run, val⟩ := checked (I128.add_spec (x := quantum) (y := 0#i128)
      (by rw [I128.min_eq]; simpa using quantum.hBounds.1) (by rw [I128.max_eq]; scalar_tac))
    rw [run]
    exact congrArg Result.ok (IScalar.eq_of_val_eq (by simpa using val))
  let packet := wide.QuantumQuotient.mk q quantum (compare (2 * r.val) d.val) (r.val != 0)
  refine ⟨.Ok packet, ?_, ?_⟩
  · unfold wide.quantum_quotient
    simp only [shiftRun, Std.bind_ok, active, ite_false, call, core.result.Result.Insts.CoreOpsTry.branch,
      Std.uncurry_apply_pair, exp, midpoint r rLe, isZero, decide_not, Bool.decide_eq_true, packet]
    by_cases zero : r.val = 0 <;> simp [zero]
  · have cap : quotientPrefix n.val d.val steps < 2 ^ ty.numBits := (Nat.div_le_self ..).trans_lt scaled
    have fields := fields_at_fitting_stop n.val d.val steps nonnegative (Nat.le_refl _)
      (Or.inl rfl) past (cap.trans_le width)
    simp [scalarQuantumFields, Option.filter, fields, cap, packet,
      ScalarQuantumResultMatches, qVal, rVal, steps, max_eq_left (Int.sub_nonneg.mpr nonnegative)]

theorem word_quantum_without_padding (n d : U64) (delta quantum : I128)
    (domain : InScalarQuantumDomain 64 n.val d.val delta.val quantum.val)
    (nonnegative : quantum.val ≤ delta.val)
    (unreduced : quotientRemainder n.val d.val (delta.val - quantum.val).toNat ≠ 0 ∨ delta.val = quantum.val) :
    ∃ result, wide.quantum_quotient U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n d delta quantum = .ok result ∧
      ScalarQuantumResultMatches (fun n : U64 => n.val)
        (scalarQuantumFields 64 n.val d.val delta.val quantum.val) result := by
  apply scalar_quantum_without_padding _ n d delta quantum domain (by decide) nonnegative unreduced
  · intro shift value
    exact scaled_word_without_padding n d shift domain.1 domain.2.1 (by omega)
      (value.symm ▸ domain.2.2.2.2.2.2.2.1)
      (by simpa [quotientRemainder, value, sub_eq_zero] using unreduced)
  · exact fun r h => word_midpoint_correct r d h
  · intro r
    change Result.ok (decide (r = 0#u64)) = Result.ok (decide (r.val = 0))
    simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl]

theorem double_word_quantum_without_padding (n d : U128) (delta quantum : I128)
    (domain : InScalarQuantumDomain 128 n.val d.val delta.val quantum.val)
    (nonnegative : quantum.val ≤ delta.val)
    (unreduced : quotientRemainder n.val d.val (delta.val - quantum.val).toNat ≠ 0 ∨ delta.val = quantum.val) :
    ∃ result, wide.quantum_quotient U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
      n d delta quantum = .ok result ∧
      ScalarQuantumResultMatches (fun n : U128 => n.val)
        (scalarQuantumFields 128 n.val d.val delta.val quantum.val) result := by
  apply scalar_quantum_without_padding _ n d delta quantum domain (by decide) nonnegative unreduced
  · intro shift value
    exact scaled_double_word_without_padding n d shift domain.1 domain.2.1 (by omega)
      (value.symm ▸ domain.2.2.2.2.2.2.2.1)
      (by simpa [quotientRemainder, value, sub_eq_zero] using unreduced)
  · exact fun r h => double_word_midpoint_correct r d h
  · intro r
    change Result.ok (decide (r = 0#u128)) = Result.ok (decide (r.val = 0))
    simp only [UScalar.eq_equiv, show (0#u128).val = 0 from rfl]

#print axioms quantum_model_contract
end Feelite.QuantumModelNarrow
