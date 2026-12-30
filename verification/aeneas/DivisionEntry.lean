import DivisionNormalize

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionSpec
open feelite_decnum feelite_decnum.fixed_division

theorem operand_correct (c : Contracts) (d : FixedExactDecimal) :
    ∃ x, operand d = .ok x ∧
      x.exponent = d.exponent ∧ x.negative = d.negative ∧
      ∃ used, Trimmed d.coefficient.val used ∧ x.coefficient.val = d.coefficient.val.take used := by
  let words := d.coefficient.to_slice
  obtain ⟨used, run, trim⟩ := integer_words_correct c words (Or.inl (uint256_slice_length _))
  obtain ⟨slice, hr, contents, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ words trim.1)
  refine ⟨⟨slice, d.exponent, d.negative⟩, ?_, rfl, rfl, used.val, ?_, ?_⟩
  · unfold operand fixed_exact.normalized.ExactDecimalRef.from_wide
      fixed_exact.normalized.ExactDecimalRef.from_words
    change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
      words ⟨used⟩ = ok slice at hr
    rw [show Aeneas.Std.lift (Array.to_slice d.coefficient) = ok words from rfl,
      Std.bind_ok, run, Std.bind_ok, hr, Std.bind_ok]
  · simpa only [words, slice_array_val] using trim
  · simpa only [List.slice_zero_j, words, slice_array_val] using contents

private theorem trimmed_empty_iff {xs : List U64} {used : Nat} (trim : Trimmed xs used) :
    (xs.take used).length = 0 ↔ wordsValue xs = 0 := by
  rw [← trim.value, List.length_eq_zero_iff]
  constructor
  · intro empty
    rw [empty, words_nil]
  · intro zero
    cases last : (xs.take used).getLast? with
    | none => exact List.getLast?_eq_none_iff.mp last
    | some w =>
      have mem : w ∈ xs.take used := List.mem_of_getLast? last
      exact (trim.2.2 w last (congrArg (fun v : U64 => v.val) ((words_zero _).mp zero w mem))).elim

theorem operand_is_zero {d : FixedExactDecimal} {x : fixed_exact.normalized.ExactDecimalRef}
    {used : Nat} (trim : Trimmed d.coefficient.val used)
    (contents : x.coefficient.val = d.coefficient.val.take used) :
    x.is_zero = .ok (decide (exactValue d = 0)) := by
  unfold fixed_exact.normalized.ExactDecimalRef.is_zero core.slice.Slice.is_empty
  rw [Slice.length, contents]
  simp only [(trimmed_empty_iff trim).trans (exactValue_zero_iff d).symm]

theorem divide_fixed_by_zero (c : Contracts) (a b : FixedExactDecimal) (kind : CompactDivisionKind)
    (hb : exactValue b = 0) :
    run a b kind = .ok (.Err .ZeroDivisor) ∧ AllowedResult a b kind (.Err .ZeroDivisor) := by
  obtain ⟨x, hx, _, _, u, trim, contents⟩ := operand_correct c b
  obtain ⟨y, hy, _, _, _, _, _⟩ := operand_correct c a
  refine ⟨?_, hb⟩
  simp only [run, withOperands, hy, hx, Std.bind_ok, wide.divide_fixed,
    operand_is_zero trim contents, hb, decide_true, ite_true]

theorem requiredValue_zero (kind : CompactDivisionKind) : requiredValue kind 0 = 0 := by
  cases kind with
  | Exact => rfl
  | Floor => decide +kernel
  | Ceil => decide +kernel
  | HalfEven scale =>
    have h : roundHalfEven 0 = 0 := by decide +kernel
    simp only [requiredValue, zero_div, h, Int.cast_zero, zero_mul]

theorem divide_fixed_zero_dividend (c : Contracts) (a b : FixedExactDecimal)
    (kind : CompactDivisionKind) (ha : exactValue a = 0) (hb : exactValue b ≠ 0) :
    ∃ stored, run a b kind = .ok (.Ok stored) ∧
      AllowedResult a b kind (.Ok (toFixed stored)) := by
  obtain ⟨x, hx, _, _, _, trimA, contentsA⟩ := operand_correct c a
  obtain ⟨y, hy, _, _, _, trimB, contentsB⟩ := operand_correct c b
  refine ⟨fixed_exact.normalized.ExactDecimal.ZERO, ?_, hb, ?_, ?_⟩
  · simp only [run, withOperands, hx, hy, Std.bind_ok, wide.divide_fixed,
      operand_is_zero trimA contentsA, operand_is_zero trimB contentsB, ha, hb,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  · rw [ha, zero_div]
    cases kind with
    | Exact =>
      change (0 : ℚ).den ∣ 10 ^ (0 : ℚ).den.log2
      decide +kernel
    | _ => trivial
  · rw [HasRequiredValue, ha, zero_div, requiredValue_zero]
    with_unfolding_all rfl

theorem delta_checked (a b : I64) :
    ∃ d : I128,
      ((core.convert.num.FromI128I64.from a : I128) -
        (core.convert.num.FromI128I64.from b : I128) : Result I128) = .ok d ∧
      d.val = a.val - b.val ∧ -(2 ^ 64 - 1 : Int) ≤ d.val ∧ d.val ≤ 2 ^ 64 - 1 := by
  let av := core.convert.num.FromI128I64.from a
  let bv := core.convert.num.FromI128I64.from b
  have ha : av.val = a.val := by scalar_tac
  have hb : bv.val = b.val := by scalar_tac
  have h := a.hBounds
  have h' := b.hBounds
  have bound : I128.min ≤ av.val - bv.val ∧ av.val - bv.val ≤ I128.max := by
    scalar_tac
  obtain ⟨d, hd, hv⟩ := checked (I128.sub_spec (x := av) (y := bv) bound.1 bound.2)
  have hv' : d.val = a.val - b.val := by rw [hv, ha, hb]
  refine ⟨d, hd, hv', ?_, ?_⟩
  · rw [hv']; scalar_tac
  · rw [hv']; scalar_tac

end Feelite.DivisionProof
