import NormalizeTerminal
import NormalizeInstances

namespace Feelite.DecimalNormalization

open Aeneas Aeneas.Std
open Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec
open feelite_decnum.fixed_exact.normalized
open Feelite.NormalizeExtractedBridge (exactPrimitives)
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise IntrinsicPremise)

theorem normalize_empty_result (words : alloc.vec.Vec U64) (e : I128) (negative : Bool) :
    normalize_words words 0#usize e negative =
      .ok (.Ok ⟨Array.repeat 4#usize 0#u64, 0#i64, false⟩) := by
  unfold normalize_words feelite_decnum.fixed_exact.normalized.normalize
  simp only [WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization,
    WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.is_zero,
    Std.bind_ok, decide_true, ite_true, core.result.Result.map,
    feelite_decnum.P.Insts.CoreOpsFunctionFnOnceTupleExactDecimalFixedExactDecimal.call_once,
    Feelite.DivisionEquiv.into_fixed_eq_toFixed, Std.bind_tc_ok]
  with_unfolding_all rfl

theorem finish_normalization_in {D : Int → Prop} (domain : ExponentDomain D) {W : Nat}
    (outer : @OuterContractsFor exactPrimitives W)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (width : used.val ≤ W)
    (trim : NonzeroEnd (words.val.take used.val)) (range : D e.val) :
    NormalizeWordsObservation words used e negative :=
  normalize_words_observes_bounded outer mul first words used view inside width trim e negative
    (domain.floor _ range)

#print axioms normalize_empty_result
#print axioms finish_normalization_in
end Feelite.DecimalNormalization
