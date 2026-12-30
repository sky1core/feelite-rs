import VarianceFold

namespace Feelite.VarianceFinish

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionCorePremises (radix wordsValue)
open SumDecimalAlignmentSpec (Clean Words)
open SampleVarianceMomentSpec (Basis Profile nonzero aligned folded samples slot difference outputExp variance)
open DivisionProof (checked)
open VarianceWords VarianceFold
open feelite_decnum
open RootCall.feelite_decnum.wide.mean.limb_workspace
open RootCall.eval.builtin_aggregate.variance (Plan Slot VarianceNumerator)

abbrev countWord (n : U64) := (Array.make 1#usize [n]).to_slice

def Read (words : Words) (u : Usize) (s : Words) : Prop :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
    words { «end» := u } = .ok s

private theorem portion {words : Words} {used : Usize} {x : ℕ}
    (h : Clean words.val used.val x) :
    ∃ s, Read words used s ∧ s.val.length = used.val ∧ wordsValue s.val = x ∧ SignedSumAccumulatorSpec.Normal s.val := by
  obtain ⟨s, call, eq⟩ := readPrefix words used h.1
  exact ⟨s, call, eq ▸ List.length_take_of_le h.1, by rw [eq, h.2.1], eq ▸ h.2.2.2⟩

private theorem difference_eq {n : ℕ} {st : ℤ × ℤ}
    (nonneg : 0 ≤ st.2) (order : st.1 ^ 2 ≤ n * st.2) :
    st.1.natAbs * st.1.natAbs ≤ n * st.2.natAbs ∧
    n * st.2.natAbs - st.1.natAbs * st.1.natAbs = (difference n st).toNat := by
  have left : (↑(n * st.2.natAbs) : ℤ) = n * st.2 := by
    rw [Int.natCast_mul, Int.natCast_natAbs, abs_of_nonneg nonneg]
  have right : (↑(st.1.natAbs * st.1.natAbs) : ℤ) = st.1 ^ 2 := by
    rw [← pow_two, ← Int.natAbs_pow, Int.natCast_natAbs, abs_of_nonneg (sq_nonneg _)]
  unfold difference
  omega

theorem numerator (a : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (combine : Combine combine_ordered) {st : ℤ × ℤ} {w : ℕ} (n : U64)
    (bounded : SampleVarianceMomentSpec.Bounds n.val w st) (order : st.1 ^ 2 ≤ n.val * st.2)
    {r s t v : Words} {u z : Usize} (h : Holds w st r s t u v z)
    (dest : Words) (sizeDest : dest.val.length = slot w) :
    ∃ vs ts left row right square big small used result,
      Read v z vs ∧ multiply_into (countWord n) vs r = .ok (left, row) ∧
      Read t u ts ∧ multiply_into ts ts s = .ok (right, square) ∧
      Read row left big ∧ Read square right small ∧
      subtract_ordered_magnitudes big small dest = .ok (used, result) ∧
      row.val.length = slot w ∧ square.val.length = slot w ∧ result.val.length = slot w ∧
      Clean result.val used.val (difference n.val st).toNat := by
  obtain ⟨vs, vRun, vlen, vval, _⟩ := portion h.squaresValue
  obtain ⟨ts, tRun, tlen, tval, _⟩ := portion h.sumValue
  have lenN : (countWord n).val.length = 1 := by rw [countWord, Array.val_to_slice]; rfl
  have valueN : wordsValue (countWord n).val = n.val := by
    rw [countWord, Array.val_to_slice]
    change wordsValue [n] = n.val
    simp [DivisionProof.words_cons, DivisionProof.words_nil]
  have boundZ := size h.squaresValue bounded.sumSquares.2
  have boundU := size h.sumValue bounded.sum
  obtain ⟨left, row, mulL, lenRow, cleanL⟩ := multiply a mac (countWord n) vs r (by
    rw [h.rowLen]; unfold slot; omega)
  obtain ⟨right, square, mulR, lenSquare, cleanR⟩ := multiply a mac ts ts s (by
    rw [h.squareLen]; unfold slot; omega)
  rw [valueN, vval] at cleanL
  rw [tval] at cleanR
  obtain ⟨big, bigRun, bigLen, bigVal, _⟩ := portion cleanL
  obtain ⟨small, smallRun, _, smallVal, normal⟩ := portion cleanR
  obtain ⟨le, eq⟩ := difference_eq bounded.sumSquares.1 order
  obtain ⟨used, result, sub, len, clean⟩ := subtract combine big small dest normal
    (by rw [bigVal, smallVal]; exact le) (by
      rw [bigLen, sizeDest, ← h.rowLen, ← lenRow]
      exact cleanL.1)
  rw [bigVal, smallVal, eq] at clean
  exact ⟨vs, ts, left, row, right, square, big, small, used, result,
    vRun, mulL, tRun, mulR, bigRun, smallRun, sub, lenRow.trans h.rowLen,
    lenSquare.trans h.squareLen, len.trans sizeDest, clean⟩

end Feelite.VarianceFinish
