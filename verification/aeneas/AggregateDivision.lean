import SampleRatioLeaves
import MeanFinish
import SeparateTraversal
import DivisionWordSearch

namespace Feelite.AggregateDivision

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue)
open MeanQuotientRunSpec (NonZeroFor BufferFor)
open NormalizeExtractedBridge (exactPrimitives)
open SampleRatioLeaves (extractedMeanOperations)
open feelite_decnum

theorem separate_positive (words out : Slice U64) (d : U64) (positive : 0 < d.val)
    (room : words.val.length ≤ out.val.length) :
    ∃ r written, div_word.div_word words d out = .ok (r, written) ∧
      written.val.length = out.val.length ∧
      wordsValue words.val = wordsValue (written.val.take words.val.length) * d.val + r.val ∧
      r.val < d.val := by
  obtain ⟨r, q, run, len, value, bound, _⟩ :=
    SeparateTraversal.euclidean words out d positive room
  exact ⟨r, q, run, len, value, bound⟩

theorem separate (words out : Slice U64) (d : U64) (_ : 0 < words.val.length)
    (power : ∃ k : Nat, 0 < k ∧ k ≤ 19 ∧ d.val = 10 ^ k)
    (room : words.val.length ≤ out.val.length) :
    ∃ r written, div_word.div_word words d out = .ok (r, written) ∧
      written.val.length = out.val.length ∧
      wordsValue words.val = wordsValue (written.val.take words.val.length) * d.val + r.val ∧
      r.val < d.val := by
  obtain ⟨k, _, _, eq⟩ := power
  exact separate_positive words out d (by rw [eq]; positivity) room

structure Common : Prop where
  search : SliceSearch.LastIndex DivisionWordSearch.find
  zeros : @DecimalNormalization.TrailingZerosContract exactPrimitives
  first : feelite.Feelite.ExactComparisonPremiseModels.FirstMutPremise.{0} core.slice.Slice.first_mut

structure Calls : Prop extends Common where
  distance : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧ z.val = (x.val - y.val).natAbs
  widen : ∀ x : U32, ∃ z, I64.Insts.CoreConvertFromU32.from x = .ok z ∧ z.val = (x.val : Int)
  multiply : AggregateDigitStreamSpec.MulAdd core.num.U64.carrying_mul_add
  nonzero : let m := extractedMeanOperations
    NonZeroFor m.get m.new
  buffer : let m := extractedMeanOperations
    BufferFor m.reserve m.truncate m.first
  greater : ∀ o, core.cmp.Ordering.is_gt o = .ok (decide (o = .gt))
  equal : ∀ o, core.cmp.Ordering.is_eq o = .ok (decide (o = .eq))

theorem contracts (c : Calls) : MeanKernelSpec.Extracted :=
  ⟨DivisionWordSearch.premise c.search, c.distance, c.widen, c.multiply, c.nonzero, c.buffer,
    c.greater, c.equal, c.zeros, WordDivisionTraversal.divide, separate, c.first⟩

def Statement : Prop :=
  Calls → MeanFinish.Scratch →
    IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default →
    MeanKernel.RangeResult

theorem calculate : Statement :=
  fun c scratch iterator => MeanKernel.statement (MeanFinish.premises (contracts c)) scratch
    (DivisionWordOrder.premise iterator (SignedSumAccumulator.reference core.cmp.OrdU64))

end Feelite.AggregateDivision

#print axioms Feelite.AggregateDivision.separate
#print axioms Feelite.AggregateDivision.separate_positive
#print axioms Feelite.AggregateDivision.contracts
#print axioms Feelite.AggregateDivision.calculate
