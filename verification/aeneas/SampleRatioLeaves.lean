import DecimalSqrtProof
import SampleRatioCombine
import MeanGrouping

namespace Feelite.SampleRatioLeaves

open Aeneas Aeneas.Std Result
open DivisionCorePremises (WordIter RevWordIter DivWordFn cmpRevWords)
open MeanQuotientRunSpec (Buffer Divisor word)
open DivisionSpec (FixedExactDecimal)
open private extractedMapOr extractedIterCmp extractedRPosition from DivisionCorePremises
open feelite_decnum

structure MeanOperations (N : Type) where
  search : WordIter → Result (Option Usize × WordIter)
  absDiff : I64 → I64 → Result U64
  fromU32 : U32 → Result I64
  multiply : AggregateDigitStreamSpec.MulAddFn
  get : N → Result U64
  new : U64 → Result (Option N)
  reserve : Buffer → Usize → Result Buffer
  truncate : Buffer → Usize → Result Buffer
  first : Slice U64 → Result (Option U64)
  isGt : Ordering → Result Bool
  isEq : Ordering → Result Bool
  zeros : U64 → Result U32
  divide : DivWordFn
  separate : Slice U64 → U64 → Slice U64 → Result (U64 × Slice U64)
  firstMut : ∀ {T : Type}, Slice T → Result (Option T × (Option T → Slice T))

abbrev MeanOperations.Holds {N : Type} (m : MeanOperations N) : Prop :=
  MeanKernelSpec.ContractsFor m.search m.absDiff m.fromU32 m.multiply
    m.get m.new m.reserve m.truncate m.first m.isGt m.isEq
    m.zeros m.divide m.separate m.firstMut

noncomputable def extractedMeanOperations : MeanOperations Divisor :=
  ⟨extractedRPosition, core.num.I64.abs_diff, I64.Insts.CoreConvertFromU32.from,
    core.num.U64.carrying_mul_add, core.num.nonzero.NonZero.get word,
    core.num.nonzero.NonZero.new word,
    alloc.vec.Vec.reserve_exact alloc.alloc.Global, alloc.vec.Vec.truncate alloc.alloc.Global,
    core.slice.Slice.first, core.cmp.Ordering.is_gt, core.cmp.Ordering.is_eq, core.num.U64.trailing_zeros,
    div_word.div_word_in_place, div_word.div_word, core.slice.Slice.first_mut⟩

structure ArithmeticFor {N W : Type} (mean : MeanOperations N)
    (carryFn borrowFn : U64 → U64 → Bool → Result (U64 × Bool))
    (intoIterFn : Slice U64 → Result (core.slice.iter.IterMut U64 × (core.slice.iter.IterMut U64 → Slice U64)))
    (iterCmpFn : RevWordIter → RevWordIter → Result Ordering)
    (orderingEqFn : Ordering → Ordering → Result Bool)
    (viewFn : DivisionExtractedWordProof.WordsSliceFn)
    (wideGet : W → Result U128) (wideNew : U128 → Result (Option W)) : Prop where
  shared : mean.Holds
  carry : RadixCombineChecked.CarryWord carryFn
  borrow : RadixCombineChecked.BorrowWord borrowFn
  intoIter : ∀ s : Slice U64,
    intoIterFn s =
      core.slice.Slice.iter_mut s
  iterCmp : ∀ a b : WordIter, a.i = 0 → b.i = 0 →
    a.slice.val.length = b.slice.val.length → iterCmpFn ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩
  orderingEq : ∀ a b : Ordering,
    orderingEqFn a b = ok (decide (a = b))
  view : DivisionExtractedWordProof.WordsViewFor viewFn
  nonzero : SampleRatioCompose.NonZeroFor wideGet wideNew

abbrev Arithmetic : Prop :=
  ArithmeticFor extractedMeanOperations core.num.U64.carrying_add core.num.U64.borrowing_sub
    MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter extractedIterCmp
    core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
    (alloc.vec.Vec.as_mut_slice alloc.alloc.Global)
    (core.num.nonzero.NonZero.get SampleRatioCompose.divisorWord)
    (core.num.nonzero.NonZero.new SampleRatioCompose.divisorWord)

/-- The contracts of `combine_equal_width` and `normalize_words` in the
premises of `sample_ratio` follow from the contracts of the operations they
reach. The loop of `combine_equal_width` is the extraction in which
`repair-exact-arithmetic.py` replaces the `Zip` and `IterMut` steps of the
standard library by `Feelite.MutableSliceZip`; no field of `Arithmetic` states
that replacement. -/
theorem premises (l : Arithmetic) : SampleRatio.Premises := by
  obtain ⟨drop, store, multiply⟩ := MeanKernel.contracts l.shared l.view
  have combine := EqualWidthFromWords.combineFromWords l.carry l.borrow
  have index : extractedMapOr none = ok 0#usize ∧
      ∀ i : Usize, i.val < Usize.max → extractedMapOr (some i) = DivisionCorePremises.mapOrModel (some i) :=
    ⟨rfl, fun _ _ => rfl⟩
  have restore : RestoringSquareRootSpec.ContractsFor RestoringSquareRootSpec.extracted :=
    ⟨l.shared.search, index, l.intoIter, l.iterCmp, l.orderingEq,
      fun a b lengths order => SampleRatioCombine.subtract combine a b lengths order⟩
  exact ⟨MeanKernel.run_premises l.shared, ⟨⟨restore, store⟩, drop, multiply⟩, l.nonzero, l.carry, l.borrow⟩

theorem sample_ratio (l : Arithmetic) :
    SampleRatioCompose.targetAtScale fixed_sqrt.sample_ratio.sample_ratio :=
  SampleRatio.statement (premises l)

theorem decimal_sqrt (l : Arithmetic) : DecimalSqrt.targetAtScale fixed_sqrt.decimal_sqrt :=
  DecimalSqrt.statement (premises l)

theorem boundary (l : Arithmetic)
    (thenSome : ∀ (b : Bool) (v : FixedExactDecimal),
      core.bool.Bool.then_some b v = ok (if b then some v else none)) :
    DecimalSqrt.boundaryAtScale :=
  DecimalSqrt.boundary ⟨premises l, MeanGrouping.padding l.shared, thenSome⟩

#print axioms sample_ratio
#print axioms boundary

end Feelite.SampleRatioLeaves
