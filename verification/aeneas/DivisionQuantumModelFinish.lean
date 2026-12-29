import DivisionQuantumModelInvariant

namespace Feelite.QuantumModelFinish
open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open Feelite.QuantumControl Feelite.QuantumModelArithmetic
open Feelite.QuantumModelInvariant
open feelite_decnum feelite_decnum.fixed_division
open feelite_decnum.fixed_division.wide (QuantumQuotient)

def ComparePremise : Prop :=
  ∀ (a b : Slice U64), a.val.length = 4 → b.val.length = 4 →
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val))

private theorem subtract_exact (c : CombinePremise radix_carry.combine_equal_width.byOp)
    (a b : Uint256) (hle : coefficientValue b ≤ coefficientValue a) :
    ∃ z, Uint256.wrapping_sub a b = .ok z ∧
      coefficientValue z = coefficientValue a - coefficientValue b := by
  have hfit : coefficientValue a - coefficientValue b < capacity :=
    (Nat.sub_le _ _).trans_lt (coefficientValue_lt _)
  obtain ⟨carry, low, hrun, hlen, hv, _⟩ :=
    c a.to_slice b.to_slice (uint256_slice_length a) (uint256_slice_length b)
  refine ⟨Array.from_slice a low, ?_, ?_⟩
  · simp only [Uint256.wrapping_sub, radix_carry.combine, Array.to_slice_mut,
      Std.lift, Std.bind_ok]
    change Std.bind (Std.bind (radix_carry.combine_equal_width.byOp a.to_slice b.to_slice .Subtract)
      (fun (carry, low) => .ok (Array.from_slice a low, carry)))
      (fun (low, _) => .ok low) = _
    rw [hrun, Std.bind_ok, Std.bind_ok]
  · rw [coefficient_words, Array.from_slice_val _ _ hlen]
    rw [slice_array_val, slice_array_val, ← coefficient_words, ← coefficient_words] at hv
    rw [hv]
    have hi : ((coefficientValue a : Int) - coefficientValue b) =
        ((coefficientValue a - coefficientValue b : Nat) : Int) :=
      (Int.ofNat_sub hle).symm
    rw [hi, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hfit), Int.toNat_natCast]

private theorem compare_complement (r d : Nat) (hr : r ≤ d) :
    compare r (d-r) = compare (2*r) d := by
  cases h : compare r (d-r) with
  | lt =>
    have hl := Nat.compare_eq_lt.mp h
    exact (Nat.compare_eq_lt.mpr (by omega)).symm
  | eq =>
    have he := Nat.compare_eq_eq.mp h
    exact (Nat.compare_eq_eq.mpr (by omega)).symm
  | gt =>
    have hg := Nat.compare_eq_gt.mp h
    exact (Nat.compare_eq_gt.mpr (by omega)).symm

theorem halt_value (cmp : ComparePremise)
    (sub : CombinePremise radix_carry.combine_equal_width.byOp)
    (divisor : Uint256) (s : LoopState)
    (hr : coefficientValue s.2.1 ≤ coefficientValue divisor) :
    (do
      let complement ← Uint256.wrapping_sub divisor s.2.1
      let a ← lift (Array.to_slice s.2.1)
      let b ← lift (Array.to_slice complement)
      let midpoint ← payload.compare_equal_width core.cmp.OrdU64 a b
      let z ← Uint256.is_zero s.2.1
      ok (done (.Ok ⟨s.1, s.2.2, midpoint, !z⟩)) :
        Result (ControlFlow LoopState QuantumResult)) =
      .ok (.done (.Ok ⟨s.1, s.2.2, compare (2 * coefficientValue s.2.1)
        (coefficientValue divisor), coefficientValue s.2.1 != 0⟩)) := by
  obtain ⟨complement, run, value⟩ := subtract_exact sub divisor s.2.1 hr
  have hc := cmp s.2.1.to_slice complement.to_slice
    (uint256_slice_length _) (uint256_slice_length _)
  rw [slice_array_val, slice_array_val, ← coefficient_words, ← coefficient_words,
      value, compare_complement _ _ hr] at hc
  by_cases hz : coefficientValue s.2.1 = 0 <;>
    simp [run, Std.lift, hc, is_zero_correct, Std.bind_ok, hz]

theorem finish_fields {n d i : Nat} {delta quantum : Int} {s : LoopState}
    (hq : quantum ≤ delta) (inv : InvAt n d (delta-quantum).toNat i delta s)
    (halt : i = (delta-quantum).toNat ∨ coefficientValue s.2.1 = 0) :
    QuantumResultMatches (quantumFields n d delta quantum)
      (.Ok ⟨s.1, s.2.2, compare (2 * coefficientValue s.2.1) d,
        coefficientValue s.2.1 != 0⟩) := by
  have hhalt := halt
  rw [inv.remainder] at hhalt
  have hfit : quotientPrefix n d i < capacity := by
    rw [← inv.coefficient]
    exact coefficientValue_lt _
  rw [fields_at_fitting_stop n d i hq inv.index hhalt inv.past hfit]
  exact ⟨inv.coefficient, inv.place, by rw [inv.remainder], by rw [inv.remainder]⟩

#print axioms halt_value
#print axioms finish_fields
end Feelite.QuantumModelFinish
