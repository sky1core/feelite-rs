import SampleVarianceMomentSpec

namespace Feelite.SampleVarianceMoment

open Aeneas.Std
open SampleVarianceMomentSpec
open DivisionSpec (FixedExactDecimal decimalValue exactValue)
open DivisionCorePremises (radix)

theorem exact_encoding (pair_identity : PairStatement) (fold_correct : FoldStatement)
    (exact_moments : ExactStatement) (bounds : BoundsStatement) (encoding : EncodingStatement)
    (contracts : Contracts) (xs : List FixedExactDecimal) (b : I64) (w : Nat)
    (hw : Profile xs b w) (small : xs.length < radix) :
    let st := folded (samples xs b)
    let a := (difference xs.length st).toNat
    Exact xs b st ∧ Bounds xs.length w st ∧ Encoding a w := by
  let st := folded (samples xs b)
  let a := (difference xs.length st).toNat
  have represented : ∀ x ∈ nonzero xs, decimalValue (aligned b x) b.val = exactValue x := by
    intro x hx
    obtain ⟨_, row, _⟩ := hw.1 x hx
    exact row.value
  obtain ⟨sum, sumSquares⟩ := fold_correct xs b represented
  have exactResult := exact_moments pair_identity xs b st sum sumSquares
  have shorter : (samples xs b).length ≤ xs.length := by
    rw [samples, List.length_map]
    exact List.length_filter_le ..
  have widths : Bounds xs.length w st := by
    apply bounds (samples xs b) _ w shorter small
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, row, le⟩ := hw.1 x hx
    exact lt_of_lt_of_le row.bound (Nat.pow_le_pow_right (by decide : 0 < radix) le)
  exact ⟨exactResult, widths, encoding contracts.2.2.1 a w widths.result⟩

theorem composed (basis : BasisStatement) (profile : ProfileStatement)
    (pair_identity : PairStatement) (fold_correct : FoldStatement)
    (exact_moments : ExactStatement) (bounds : BoundsStatement)
    (denominator : DenominatorStatement) (encoding : EncodingStatement)
    (ready : ReadyStatement) : Statement := by
  intro contracts xs lower upper
  obtain ⟨b, hb⟩ := basis xs
  obtain ⟨w, hw⟩ := profile contracts xs b hb
  obtain ⟨small, d, positive, den⟩ := denominator xs.length lower upper
  refine ⟨b, w, d, hb, hw, positive, den, ?_⟩
  let st := folded (samples xs b)
  let a := (difference xs.length st).toNat
  obtain ⟨exactResult, widths, enc⟩ :=
    exact_encoding pair_identity fold_correct exact_moments bounds encoding contracts xs b w hw small
  have quotient : decimalValue (a : Int) (outputExp a b) = variance xs * d.val := by
    have nz : (d.val : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
    rw [variance, ← den, div_mul_cancel₀ _ nz, exactResult.pairwise]
    exact exactResult.numerator
  exact ⟨exactResult, widths, enc,
    quotient, ready contracts.2 _ _ _ _ positive quotient⟩

end Feelite.SampleVarianceMoment
