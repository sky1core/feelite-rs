import NumberParts
import NumberContracts

namespace Feelite.NumberComparison
open Aeneas Aeneas.Std Result
open feelite.feelite_decnum
open NumberCompareTarget (toStored expectedSign)
open OrderRestatementView

theorem number_compare_correct (h : NumberMagnitude.Contracts) : NumberCompareTarget.Target := by
  intro a b reads
  by_cases both : IsNarrow a ∧ IsNarrow b
  · cases a with
    | Wide p => exact both.1.elim
    | Narrow x =>
      cases b with
      | Wide p => exact both.2.elim
      | Narrow y =>
        rw [NumberParts.number_compare_narrow_path x y]
        obtain ⟨out, run, value⟩ := NumberMagnitude.narrow_order h x.coefficient y.coefficient
          x.exponent y.exponent (narrowNegative x.flags) (narrowNegative y.flags)
        refine ⟨out, run, ?_⟩
        rw [← NumberParts.comparisonSign_expected]
        have coeff (n : feelite.number.NarrowNumber) :
            NumberCompareTarget.coefficientValue (stored (.Narrow n)).1.coefficient.val =
              NumberCompareTarget.coefficientValue n.coefficient.val := by
          change NumberCompareTarget.coefficientValue
            (Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64])).val = _
          rw [Array.make_val _ _ (by simp [n.coefficient.property]), NumberParts.coefficientValue_append]
          rfl
        rw [coeff x, coeff y]
        exact value
  · obtain ⟨x, runX, expX, signX, widthX, valueX, zeroX⟩ :=
      NumberParts.exact_operand_ref_correct h (reads both) a
    obtain ⟨y, runY, expY, signY, widthY, valueY, zeroY⟩ :=
      NumberParts.exact_operand_ref_correct h (reads both) b
    obtain ⟨out, run, value⟩ := NumberMagnitude.exact_order h x y widthX widthY
      (zeroX.trans (by rw [valueX])) (zeroY.trans (by rw [valueY]))
    refine ⟨out, ?_, ?_⟩
    · rw [NumberParts.number_compare_general_path a b both]
      simp only [runX, runY, Std.bind_ok, run]
    · rw [← NumberParts.comparisonSign_expected]
      simpa only [expX, signX, valueX, expY, signY, valueY] using value

#print axioms number_compare_correct

end Feelite.NumberComparison
