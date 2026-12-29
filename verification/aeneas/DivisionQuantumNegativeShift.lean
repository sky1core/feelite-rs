import DivisionQuantumControl
import AggregateDecimalDownshiftDiscard
import AggregateDecimalDownshiftMid

namespace Feelite.QuantumNegativeShift
open Aeneas Aeneas.Std Result
open feelite_decnum feelite_decnum.fixed_division
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.QuantumControl

/-- Composition of ordinary division and decimal discard. -/
theorem two_divisions (n d q r p u k : Nat)
    (eq : n = q * d + r) (hr : r < d)
    (discard : q = p * 10 ^ k + u) (hu : u < 10 ^ k) :
    n / (d * 10 ^ k) = p ∧ n % (d * 10 ^ k) = d * u + r := by
  have hd : 0 < d := by omega
  have denpos : 0 < d * 10 ^ k := Nat.mul_pos hd (Nat.pow_pos (by decide))
  apply (Nat.div_mod_unique denpos).2
  constructor
  · rw [eq, discard]
    ring
  · have h := Nat.mul_le_mul_left d (show u+1 ≤ 10^k by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega

theorem negativeShift_correct (c : AggregateDecimalDownshift.ContractsUpTo 4 4) (q r : Uint256)
    (shift quantum : I128) (n d : Nat)
    (hneg : shift.val < 0) (hmin : I128.min < shift.val)
    (heq : n = coefficientValue q * d + coefficientValue r) (hr : coefficientValue r < d) :
    ∃ result, negativeShift q r shift quantum = .ok result ∧
      QuantumResultMatches
        (some ⟨n / (d * 10 ^ (-shift.val).toNat), quantum.val,
          compare (2 * (n % (d * 10 ^ (-shift.val).toNat))) (d * 10 ^ (-shift.val).toNat),
          (n % (d * 10 ^ (-shift.val).toNat)) != 0⟩) result := by
  have hne : shift.val ≠ IScalar.min .I128 := by
    rw [IScalar.min_IScalarTy_I128_eq]
    omega
  obtain ⟨magnitude, hm, hmv⟩ := checked (IScalar.neg_step shift hne)
  let p := IScalar.hcast .U128 magnitude
  have hp : p.val = (-shift.val).toNat := by
    have hspec := IScalar.hcast_inBounds_spec .U128 magnitude (by
      constructor
      · omega
      · scalar_tac)
    have hcast := (WP.spec_ok p).mp hspec
    omega
  have hp1 : 1 ≤ p.val := by omega
  obtain ⟨out, rest, hrun, hlen, _, u, hvalue, hu, hleading⟩ :=
    AggregateDecimalDownshift.discard_bounded c q.to_slice (by rw [uint256_slice_length]) p hp1
  have hc : coefficientValue q = wordsValue rest.val * 10 ^ p.val + u := by
    simpa only [slice_array_val, ← coefficient_words] using hvalue
  obtain ⟨hQ, hR⟩ := two_divisions n d (coefficientValue q) (coefficientValue r)
    (wordsValue rest.val) u p.val heq hr hc hu
  have hmid := AggregateDecimalDownshift.midpoint out p.val u d (coefficientValue r) hp1 hu hr hleading
  have hnonzero := AggregateDecimalDownshift.nonzeroFromLeading hleading
  have hb : (!decide (coefficientValue r = 0)) = decide (coefficientValue r ≠ 0) := by
    simp
  have hinexact : (if decide (u ≠ 0) then true else !decide (coefficientValue r = 0)) =
      ((d * u + coefficientValue r) != 0) := by
    have hd : d ≠ 0 := by omega
    by_cases hu0 : u = 0 <;> by_cases hr0 : coefficientValue r = 0 <;>
      simp [hu0, hr0, hd, Nat.add_eq_zero_iff]
  let coefficient := Array.from_slice q rest
  let result : QuantumResult := .Ok ⟨coefficient, quantum,
    compare (2 * (d * u + coefficientValue r)) (d * 10 ^ p.val),
    ((d * u + coefficientValue r) != 0)⟩
  refine ⟨result, ?_, ?_⟩
  · unfold negativeShift
    change Std.bind (IScalar.neg shift) _ = _
    rw [hm, Std.bind_ok]
    have discRun : Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard q p =
        .ok (coefficient, out) := by
      unfold Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard
      simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
      change Std.bind (decimal_discard.discard q.to_slice p) _ = _
      rw [hrun, Std.bind_ok]
      rfl
    simp only [Std.lift, Std.bind_ok]
    change Std.bind (Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard q p) _ = _
    rw [discRun, Std.bind_ok]
    simp only [is_zero_correct, Std.bind_ok]
    have hmid' : out.midpoint (!decide (coefficientValue r = 0)) =
        .ok (compare (2 * (d * u + coefficientValue r)) (d * 10 ^ p.val)) := hb.symm ▸ hmid
    change (do
      let mid ← out.midpoint (!decide (coefficientValue r = 0))
      let nz ← out.nonzero
      if nz = true then
        ok (core.result.Result.Ok (wide.QuantumQuotient.mk coefficient quantum mid true))
      else
        ok (core.result.Result.Ok
          (wide.QuantumQuotient.mk coefficient quantum mid (!decide (coefficientValue r = 0)))) :
      Result QuantumResult) = .ok result
    rw [hmid', Std.bind_ok, hnonzero, Std.bind_ok]
    unfold result coefficient
    rw [← hinexact]
    by_cases h : decide (u ≠ 0) = true <;> simp only [h, Bool.false_eq_true, ite_true, ite_false]

  · change coefficientValue coefficient = _ ∧ quantum.val = _ ∧ _ ∧ _
    have he : coefficientValue coefficient = wordsValue rest.val := by
      rw [coefficient_words, Array.from_slice_val q rest (hlen.trans (uint256_slice_length q))]
    rw [← hp, hQ, hR]
    exact ⟨he, rfl, rfl, rfl⟩

def FixedDivisionPremise : Prop :=
  ∀ n d : Uint256, 0 < coefficientValue d →
    ∃ q r, fixed_scaled_div_rem n d = .ok (q, r) ∧ coefficientValue r < coefficientValue d ∧
      coefficientValue n = coefficientValue q * coefficientValue d + coefficientValue r

theorem quantumQuotient_negative (cdiv : FixedDivisionPremise) (cdrop : AggregateDecimalDownshift.ContractsUpTo 4 4)
    (n : Uint256) (d : NonzeroDivisor) (delta quantum : I128)
    (dom : InQuantumDomain n d delta.val quantum.val)
    (hneg : delta.val < quantum.val) :
    ∃ result, wide.quantum_quotient Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n d delta quantum = .ok result ∧
      QuantumResultMatches (quantumFields (coefficientValue n) (coefficientValue d)
        delta.val quantum.val) result := by
  obtain ⟨_, hD, hLo, hHi, hqLo, hqHi⟩ := dom
  have hLo' : I128.min < delta.val - quantum.val := by
    rw [I128.min_eq]
    norm_num at hLo
    omega
  have hHi' : delta.val - quantum.val ≤ I128.max := by
    rw [I128.max_eq]
    norm_num at hHi
    omega
  obtain ⟨shift, hs, hsv⟩ := checked
    (I128.sub_spec (x := delta) (y := quantum) (le_of_lt hLo') hHi')
  obtain ⟨q, r, hrun, hrem, heq⟩ := cdiv n (d : Uint256) hD
  obtain ⟨result, hres, hmatch⟩ := negativeShift_correct cdrop q r shift quantum
    (coefficientValue n) (coefficientValue d) (by omega) (by omega) heq hrem
  refine ⟨result, ?_, ?_⟩
  · unfold wide.quantum_quotient
    rw [hs, Std.bind_ok]
    have hb : shift < 0#i128 := by
      change shift.val < 0
      omega
    rw [ite_eq_left hb]
    have nonzero : coefficientValue (d : Uint256) ≠ 0 := Nat.ne_of_gt hD
    simp only [Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.div_rem,
      wide.checked_divisor, NonzeroDivisor.new, is_zero_correct, nonzero,
      decide_false, Bool.false_eq_true, ite_false, Std.bind_ok, hrun,
      core.result.Result.Insts.CoreOpsTry.branch,
      Std.uncurry_apply_pair, decide_not, Bool.decide_eq_true]
    unfold negativeShift at hres
    with_unfolding_all exact hres
  · have hshift : -shift.val = quantum.val - delta.val := by omega
    simpa only [quantumFields, hneg, ite_true, hshift] using hmatch

#print axioms quantumQuotient_negative
#print axioms negativeShift_correct

end Feelite.QuantumNegativeShift
