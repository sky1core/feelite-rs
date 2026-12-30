import ExactProductSpec
import NormalizeFromLeaves
import DivisionExtractedWords.ActiveLimbMultiplyOuter
import DivisionWordOperations
import ProductDecimalFactorsProof

namespace Feelite.ExactProduct

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue radix capacity)
open DivisionSpec (coefficientValue)
open DivisionProof (checked coefficient_words slice_array_val uint256_length Trimmed array_prefix
  multiply_add_correct)
open ExactProductSpec (ArithmeticPremises)
open ExactProductControl (restore)
open feelite_decnum
open feelite_decnum.fixed_exact.product.FactoredProduct.Insts
  (Feelite_decnumFixed_exactProductProductWorkspace.finish_loop
   Feelite_decnumFixed_exactProductProductWorkspace.finish_loop.body)

private theorem mul_add_contract (p : ArithmeticPremises) :
    AggregateDigitStreamSpec.MulAdd core.num.U64.carrying_mul_add := by
  intro a b c
  obtain ⟨low, high, run, value⟩ := p.multiply a b c 0#u64
  exact ⟨low, high, run, by
    change low.val + high.val * (2 ^ 64 : Nat) = a.val * b.val + c.val
    rw [Nat.mul_comm high.val]
    simpa using value⟩

theorem drop_contract (p : ArithmeticPremises) : AggregateDecimalDownshiftSpec.Contracts := by
  refine ⟨p.search, ⟨rfl, fun _ _ => rfl⟩, ?_⟩
  intro words d _ ⟨k, _, _, power⟩
  exact p.divide words d (by rw [power]; positivity)

theorem leaves (p : ArithmeticPremises) : NormalizeFromLeaves.Leaves :=
  ⟨p.search, mul_add_contract p, p.zeros, p.divide,
    fun _ words out d some _ power room => p.separate words out d some power room, p.firstMut⟩

/-- `product_coefficient_words` returns the eight words of the product. -/
theorem product_words (p : ArithmeticPremises) (a b : Uint256) :
    ∃ out, fixed_exact.normalized.product_coefficient_words a b = .ok out ∧
      wordsValue out.val = coefficientValue a * coefficientValue b := by
  have drop := drop_contract p
  obtain ⟨al, hal, hla⟩ := AggregateDecimalDownshift.used_correct drop a.to_slice
  obtain ⟨bl, hbl, hlb⟩ := AggregateDecimalDownshift.used_correct drop b.to_slice
  rw [slice_array_val] at hla hlb
  obtain ⟨ap, ha, hpa⟩ := array_prefix a al hla.1
  obtain ⟨bp, hb, hpb⟩ := array_prefix b bl hlb.1
  let out := Array.repeat 8#usize 0#u64
  have space : ap.val.length + bp.val.length ≤ out.to_slice.val.length := by
    rw [hpa, hpb, List.length_take, List.length_take, uint256_length, uint256_length]
    change _ ≤ 8
    omega
  obtain ⟨r, hr, hlen, hv⟩ := mulActiveExact p.multiply ap bp out.to_slice space (by
    intro w hw
    have : w = 0#u64 := by
      simpa [out, Array.repeat, Array.to_slice] using hw
    rw [this]; rfl)
  simp only [fixed_exact.normalized.product_coefficient_words,
    ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.product, Array.to_slice_mut,
    Std.lift, Std.bind_ok, hal, hbl, ha, hb]
  change ∃ q, Std.bind (fixed_exact.normalized.mul_active ap bp out.to_slice)
    (fun s => .ok (Array.from_slice out s)) = .ok q ∧ _
  rw [hr, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [Array.from_slice_val _ _ hlen]
  rw [show wordsValue r.val = wordsValue ap.val * wordsValue bp.val from hv, hpa, hpb,
    hla.value, hlb.value]
  rfl

/-- `mul_word` returns the low four words and whether the product fits them. -/
theorem mul_word_value (p : ArithmeticPremises) (n : Uint256) (factor : U64) :
    ∃ low fits, decimal_limb.Uint256.mul_word n factor = .ok (low, fits) ∧
      (fits = true → coefficientValue low = coefficientValue n * factor.val) ∧
      (fits = false → capacity ≤ coefficientValue n * factor.val) := by
  obtain ⟨carry, low, hr, hl, hv⟩ :=
    multiply_add_correct (mul_add_contract p) n.to_slice factor 0#u64
  have hl' : low.val.length = 4 := hl.trans (DivisionProof.uint256_slice_length n)
  have val : coefficientValue (Array.from_slice n low) + carry.val * capacity =
      coefficientValue n * factor.val := by
    rw [coefficient_words, Array.from_slice_val _ _ hl']
    change wordsValue low.val + carry.val * radix ^ 4 = _
    simpa only [DivisionProof.uint256_slice_length, slice_array_val, uint256_length, ← coefficient_words,
      show (0#u64).val = 0 from rfl, Nat.add_zero] using hv
  unfold decimal_limb.Uint256.mul_word decimal_limb.Uint256.mul_word_with_carry
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change ∃ q fits, Std.bind (Std.bind (radix_carry.multiply_add n.to_slice factor 0#u64)
    (fun (carry, low) => .ok (Array.from_slice n low, carry)))
    (fun (low, carry) => .ok (low, decide (carry = 0#u64))) = .ok (q, fits) ∧ _
  rw [hr, Std.bind_ok, Std.bind_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · intro fits
    have zero : carry = 0#u64 := of_decide_eq_true fits
    simpa [zero] using val
  · intro fits
    have nonzero : carry ≠ 0#u64 := of_decide_eq_false fits
    have pos : 1 ≤ carry.val := by
      have hn : carry.val ≠ 0 := fun he => nonzero ((UScalar.eq_equiv ..).mpr he)
      omega
    have hmul := Nat.mul_le_mul_right capacity pos
    simp only [Nat.one_mul] at hmul
    omega

/-- The loop over `0..excess` multiplies by `factor ^ count`, or stops when a
product does not fit four words. -/
theorem restore_value (p : ArithmeticPremises) (factor : U64) (positive : 0 < factor.val) (count : Nat)
    (n : Uint256) :
    ∃ out, restore factor count n = .ok out ∧
      match out with
      | some q => coefficientValue q = coefficientValue n * factor.val ^ count
      | none => capacity ≤ coefficientValue n * factor.val ^ count := by
  induction count generalizing n with
  | zero => exact ⟨some n, rfl, by simp⟩
  | succ count ih =>
    obtain ⟨low, fits, run, value, wide⟩ := mul_word_value p n factor
    unfold restore
    rw [run, Std.bind_ok]
    cases fits with
    | true =>
      obtain ⟨out, rest, correct⟩ := ih low
      refine ⟨out, by simpa using rest, ?_⟩
      rw [value rfl] at correct
      cases out with
      | some q => simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm] using correct
      | none => simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm] using correct
    | false =>
      refine ⟨none, by simp, ?_⟩
      have step := wide rfl
      have one : 1 ≤ factor.val ^ count := Nat.one_le_pow _ _ positive
      calc capacity ≤ coefficientValue n * factor.val := step
        _ ≤ coefficientValue n * factor.val * factor.val ^ count := Nat.le_mul_of_pos_right _ one
        _ = coefficientValue n * factor.val ^ (count + 1) := by rw [pow_succ]; ring

theorem factored_finish_loop_eq (r : core.ops.range.Range U128) (coefficient : Uint256)
    (exponent : I128) (negative : Bool) (factor : U64) :
    Feelite_decnumFixed_exactProductProductWorkspace.finish_loop r negative coefficient exponent factor =
      (do
        let restored ← restore factor (r.end.val - r.start.val) coefficient
        match restored with
        | none => ok (.Err .Unrepresentable)
        | some next =>
          fixed_exact.normalized.normalize
            Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization next exponent negative) := by
  generalize len : r.end.val - r.start.val = n
  induction n generalizing r coefficient with
  | zero =>
    obtain ⟨⟨opt, tail⟩, run, item, _⟩ := checked
      (core.iter.range.IteratorRange.next_U128_none_spec r (by omega))
    rw [Feelite_decnumFixed_exactProductProductWorkspace.finish_loop, loop.eq_1, restore]
    simp only [Feelite_decnumFixed_exactProductProductWorkspace.finish_loop.body,
      Std.uncurry_apply_pair, run, item, Std.bind_ok, Std.bind_assoc, Std.bind_pure]
  | succ n ih =>
    obtain ⟨⟨opt, tail⟩, run, item, start, finish⟩ := checked
      (core.iter.range.IteratorRange.next_U128_some_spec r (by omega))
    have less : tail.end.val - tail.start.val = n := by rw [start, finish]; omega
    rw [Feelite_decnumFixed_exactProductProductWorkspace.finish_loop, loop.eq_1, restore]
    simp only [Feelite_decnumFixed_exactProductProductWorkspace.finish_loop.body,
      Std.uncurry_apply_pair, run, item, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext pair
    rcases pair with ⟨next, fits⟩
    cases fits
    · simp
    · simpa only [Std.uncurry_apply_pair, Std.bind_ok, ↓reduceIte,
        Feelite_decnumFixed_exactProductProductWorkspace.finish_loop.body,
        Feelite_decnumFixed_exactProductProductWorkspace.finish_loop] using ih tail next less

end Feelite.ExactProduct
