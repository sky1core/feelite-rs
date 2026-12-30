import CorePadding
import CoreWorld.NormalizeArithmeticPrimitives

namespace Feelite.CoreNormalization

open Aeneas Aeneas.Std
open feelite.Feelite
open feelite.Feelite.DecimalNormalization
open feelite.Feelite.NormalizeExtractedBridge (exactPrimitives)
open feelite.feelite_decnum.fixed_exact.normalized

theorem quotient
    (small : NormalizeSignedCast) (large : NormalizeUnsignedCast)
    (widen : @U32ToI128Contract exactPrimitives)
    (trailing : @TrailingZerosContract exactPrimitives)
    (search : SliceSearch.LastIndex DivisionWordSearch.find)
    (mul : ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite.core.num.U64.carrying_mul_add)
    (first : ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut) :
    DivisionCorePremises.NormalizePremise DivisionSpec.coefficientValue
      (feelite.feelite_decnum.fixed_exact.normalized.normalize
        feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization) := by
  apply normalize_correct small large
  intro c
  constructor
  · exact DivisionProof.is_zero_correct c
  · exact fun places _ => ArithmeticNormalizePadding.pad_wide_correct mul (fun s _ => first s) c places
  · intro limit nonnegative positive
    let capped := IScalar.hcast .U64 (core.cmp.impls.OrdI128.min limit
      (UScalar.hcast .I128 core.num.U64.MAX))
    have capVal : (capped.val : Int) = min limit.val (2 ^ 64 - 1) :=
      ArithmeticNormalizePadding.scalarLimit limit nonnegative
    obtain ⟨out, removed, run, bound, _, value, _, stopped⟩ :=
      CorePadding.padding trailing widen search c capped
    obtain ⟨i, cast, iVal⟩ := widen removed
    change feelite.I128.Insts.CoreConvertFromU32.from removed = .ok i at cast
    obtain ⟨v, store, mag, width⟩ := ArithmeticNormalizePadding.from_wide_correct out
    refine ⟨.Ok (v, i), DivisionSpec.coefficientValue out, removed.val, ?_, value, by omega,
      fun below => stopped (Nat.ne_of_gt positive) (by omega), mag, iVal, width⟩
    change feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip c limit = _
    simp only [feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
      feelite.I128.Insts.CoreConvertFromU64.from, Std.lift, Std.bind_ok,
      ← show capped = IScalar.hcast .U64
        (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) from rfl,
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
      run, Std.uncurry_apply_pair, cast, store]

theorem arithmetic
    (small : NormalizeSignedCast) (large : NormalizeUnsignedCast)
    (widen : @U32ToI128Contract exactPrimitives)
    (trailing : @TrailingZerosContract exactPrimitives)
    (search : SliceSearch.LastIndex DivisionWordSearch.find)
    (mul : ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite.core.num.U64.carrying_mul_add)
    (first : ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut) :
    ExactDecimalArithmeticPremises.NormalizePremise feelite.U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun c : U64 => c.val) (fun _ => True) ∧
    ExactDecimalArithmeticPremises.NormalizePremise feelite.U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun c : U128 => c.val) (fun _ => True) ∧
    ExactDecimalArithmeticPremises.NormalizePremise ExactDecimalArithmeticPremises.normalizeWorkspace
      ExactDecimalArithmeticPremises.workspaceMagnitude ExactDecimalArithmeticPremises.WorkspaceDomain := by
  have first4 : ExactDecimalArithmeticPremises.FirstMutPremise feelite.core.slice.Slice.first_mut :=
    fun s _ => first s
  exact ⟨ArithmeticNormalizePadding.normalizeWordHoldsWithContracts widen small large mul first4,
    ArithmeticNormalizePadding.normalizeDoubleWordHoldsWithContracts widen small large trailing mul first4,
    NormalizeArithmeticContract.actualNormalization_withCasts small large trailing widen
      CorePadding.separate CorePadding.inPlace
      (@NormalizeWordSearch.premiseFor exactPrimitives search 8) ⟨rfl, fun _ _ => rfl⟩ mul first4⟩

end Feelite.CoreNormalization

#print axioms Feelite.CoreNormalization.arithmetic
#print axioms Feelite.CoreNormalization.quotient
