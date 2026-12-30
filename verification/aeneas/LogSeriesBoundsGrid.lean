import LogSeriesBoundsBuilder
import LogSeriesBoundsLimits

namespace Feelite.LogSeriesBounds

open LogSeriesBoundsSpec DivisionCorePremises
open feelite_decnum.fixed_exp_log (interval_const GRID LN2 LN10)

private theorem directed (w : Words) (x : ℝ) (l h : ℕ)
    (bounds : Bracket (Real.log x) l h) (small : wordsValue w.val + 1 < radix ^ 7)
    (lo : wordsValue w.val * scale < l * wordsValue GRID.val)
    (hi : h * wordsValue GRID.val < (wordsValue w.val + 1) * scale) :
    Directed interval_const w x := by
  obtain ⟨i, run, lowerEq, upperEq⟩ := build_interval w small
  refine ⟨i, run, lowerEq, upperEq, ?_⟩
  rw [lowerEq, upperEq]
  exact bounds.inside _ _ _ lo hi

theorem grid_correct : GridStatement := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact directed LN2 2 _ _ two_bracket (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact directed LN10 10 _ _ ten_bracket (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

#print axioms grid_correct

end Feelite.LogSeriesBounds
