import DivisionCorePremises
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Feelite.LogSeriesBoundsSpec

open DivisionCorePremises (wordsValue)
open feelite_decnum.fixed_exp_log (Interval interval_const GRID GRID_DIGITS LN2 LN10 LOG_TERMS EXP_TERMS)
open Aeneas.Std (U64 Result)
open Finset (range)

abbrev Words := Aeneas.Std.Array U64 7#usize
abbrev Builder := Words → Result Interval

def Directed (build : Builder) (w : Words) (x : ℝ) : Prop :=
  ∃ i, build w = .ok i ∧ i.lo = w ∧ wordsValue i.hi.val = wordsValue w.val + 1 ∧
    (wordsValue i.lo.val : ℝ) < Real.log x * wordsValue GRID.val ∧
    Real.log x * wordsValue GRID.val < (wordsValue i.hi.val : ℝ)

def LogConstants (build : Builder) : Prop :=
  0 < GRID_DIGITS.val ∧ wordsValue GRID.val = 10 ^ GRID_DIGITS.val.toNat ∧
    Directed build LN2 2 ∧ Directed build LN10 10

def GridStatement : Prop := LogConstants interval_const

noncomputable def logPartial (z : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ j ∈ range n, z ^ (2 * j + 1) / (2 * (j : ℝ) + 1)

def LogSeries : Prop :=
  ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
    let n := LOG_TERMS.val
    let y := Real.log ((1 + z) / (1 - z))
    logPartial z n ≤ y ∧ y ≤ logPartial z n + 4 * z ^ (2 * n + 1)

noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / n.factorial

def ExpSeries : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 3 →
    let n := EXP_TERMS.val + 1
    let p := ∑ j ∈ range n, expTerm x j
    p ≤ Real.exp x ∧ Real.exp x ≤ p + 2 * expTerm x n

end Feelite.LogSeriesBoundsSpec
