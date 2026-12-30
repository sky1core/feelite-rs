import DivisionExchange
import DivisionRegisteredProof

namespace Feelite.DivisionExtractedWordProof

open Aeneas Aeneas.Std
open DivisionCorePremises DivisionSpec NormalizeExtractedBridge DecimalNormalization
open private canonical_unique from DivisionCorePremises
open RadixCombineChecked (BorrowWord)
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise IntrinsicPremise)
open feelite_decnum.fixed_exact.normalized (FixedExactError)

theorem paddingDerived {W : Nat} (wide : 4 ≤ W) (outer : @OuterContractsFor exactPrimitives W) :
    PaddingPremise feelite_decnum.decimal_factors.Uint256.remove_decimal_padding := by
  intro a limit
  rw [← removeDecimalPaddingSame]
  exact @TrailingZeros.remove_decimal_padding_correct exactPrimitives W wide outer a limit

theorem actualBranch :
    ∀ value, extracted.branch value = branchModel value := by
  intro value
  cases value <;> rfl

private theorem actualRefCmp : ∀ a b, extracted.refCmp a b = core.cmp.OrdU64.cmp a b := by
  intro a b
  rfl

theorem actualFromU32 (x : U32) :
    ∃ y, feelite_decnum.I128.Insts.CoreConvertFromU32.from x = .ok y ∧ y.val = (x.val : Int) := by
  refine ⟨UScalar.hcast .I128 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U32.lt_succ_max x
  change Int.bmod (x.val : Int) (2^128) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

private theorem actualFromU8 :
    ∀ x, ∃ y, feelite_decnum.I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : Int) := by
  intro x
  refine ⟨UScalar.hcast .I32 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U8.lt_succ_max x
  change x.val < 256 at h
  change Int.bmod (x.val : Int) (2^32) = _
  rw [Int.bmod_eq_of_le] <;> omega

private theorem actualMapOr :
    extracted.mapOr none = .ok 0#usize ∧
      ∀ i, i.val < 8 → extracted.mapOr (some i) = mapOrModel (some i) :=
  ⟨DivisionMapOrDischarged.mapOrHolds none, fun i _ => DivisionMapOrDischarged.mapOrHolds (some i)⟩

private theorem actualRPosition (search : SliceSearch.LastIndex DivisionWordSearch.find) :
    RPositionPremise extracted.rPosition := by
  intro it fresh _ i rest run
  exact DivisionWordSearch.premise search it fresh i rest run

structure RemainingPremisesFor (d : Dependencies)
    (sub : U64 → U64 → Bool → Result (U64 × Bool))
    (first : ∀ {T : Type}, Slice T → Result (Option T × (Option T → Slice T)))
    (find : SliceSearch.Find U64) : Prop where
  carryingMulAdd : ∀ x factor carry, ∃ low high, d.carryingMulAdd x factor carry 0#u64 =
    .ok (low, high) ∧ low.val + high.val * radix = x.val * factor.val + carry.val
  pow : ∀ base exp, base.val ^ exp.val < radix →
    ∃ y, d.pow base exp = .ok y ∧ y.val = base.val ^ exp.val
  bitWidth64 : ∀ x : U64, ∃ b, d.bitWidth64 x = .ok b ∧
    b.val = if x.val = 0 then 0 else Nat.log 2 x.val + 1
  trailingZeros64 : ∀ x, ∃ z, d.trailingZeros64 x = .ok z ∧ TrailingZeros 64 x.val z.val
  trailingZeros128 : ∀ x, ∃ z, d.trailingZeros128 x = .ok z ∧ TrailingZeros 128 x.val z.val
  wrappingPow64 : ∀ x n, ∃ y, d.wrappingPow64 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 64
  wrappingPow128 : ∀ x n, ∃ y, d.wrappingPow128 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 128
  iterCmp : ∀ (a b : WordIter), a.i = 0 → b.i = 0 →
    a.slice.val.length = 4 → b.slice.val.length = 4 →
    d.iterCmp ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩
  fromResidual : d.fromResidual none = .ok none
  borrow : BorrowWord sub
  first : FirstMutPremise first
  search : SliceSearch.LastIndex find

abbrev RemainingPremises :=
  RemainingPremisesFor extracted feelite_decnum.core.num.U64.borrowing_sub
    feelite_decnum.core.slice.Slice.first_mut DivisionWordSearch.find

theorem RemainingPremisesFor.ofStandard {d sub first find}
    (p : DivisionStandardPremisesFor d sub first find) :
    RemainingPremisesFor d sub first find :=
  ⟨p.standard.carryingMulAdd, p.standard.pow, p.standard.bitWidth64,
    p.standard.trailingZeros64, p.standard.trailingZeros128,
    p.standard.wrappingPow64, p.standard.wrappingPow128, p.standard.iterCmp,
    p.standard.fromResidual, p.borrow, p.first, p.search⟩

theorem RemainingPremises.toStandard (p : RemainingPremises) : DivisionStandardPremises where
  standard :=
    { fromU32 := actualFromU32
      fromU8 := actualFromU8
      carryingMulAdd := p.carryingMulAdd
      pow := p.pow
      bitWidth64 := p.bitWidth64
      trailingZeros64 := p.trailingZeros64
      trailingZeros128 := p.trailingZeros128
      wrappingPow64 := p.wrappingPow64
      wrappingPow128 := p.wrappingPow128
      refCmp := actualRefCmp
      iterCmp := p.iterCmp
      mapOr := actualMapOr
      rPosition := actualRPosition p.search
      branch := actualBranch
      fromResidual := p.fromResidual }
  borrow := p.borrow
  first := p.first
  search := p.search

theorem divide (p : RemainingPremises) : DivisionProof.divisionWithRoundingRange DivisionSpec.run :=
  divideFixed_holds p.toStandard

theorem cohort (p : RemainingPremises) : DivisionSpec.CohortTarget DivisionSpec.run :=
  divideFixedCohort_holds p.toStandard

theorem independentTarget (p : RemainingPremises) : DivisionSpecIndependent.TargetFor DivisionSpec.run :=
  divideFixedIndependent_holds p.toStandard

open NormalizeExchange (Swap Exchanges)

abbrev DivisionKernel := feelite_decnum.fixed_exact.normalized.ExactDecimalRef →
  feelite_decnum.fixed_exact.normalized.ExactDecimalRef →
  feelite_decnum.fixed_division.CompactDivisionKind →
  Result (core.result.Result feelite_decnum.fixed_exact.normalized.ExactDecimal
    feelite_decnum.fixed_division.CompactDivisionError)

abbrev WordsNormalizer :=
  alloc.vec.Vec U64 → Usize → I128 → Bool →
    Result (core.result.Result FixedExactDecimal FixedExactError)

def WordsDomain (words : alloc.vec.Vec U64) (used : Usize) (exp : I128) : Prop :=
  used.val ≤ words.val.length ∧
    NonzeroEnd (words.val.take used.val) ∧ InNormalizeDomain exp

def wordsInputValue (words : alloc.vec.Vec U64) (used : Usize) (exp : I128)
    (negative : Bool) : ℚ :=
  normalizeInputValue (wordsValue (words.val.take used.val)) exp negative

structure WordsNormalizePremise (f : WordsNormalizer) : Prop where
  valueOrUnrepresentable :
    ∀ words used exp negative, WordsDomain words used exp →
      ∃ r, f words used exp negative = .ok r ∧
        match r with
        | .Ok d => exactValue d = wordsInputValue words used exp negative ∧ Canonical d
        | .Err .Unrepresentable => ¬ ∃ d, exactValue d = wordsInputValue words used exp negative
  result_eq_of_value_eq :
    ∀ {words used exp negative words' used' exp' negative' r r'},
      WordsDomain words used exp → WordsDomain words' used' exp' →
      wordsInputValue words used exp negative = wordsInputValue words' used' exp' negative' →
      f words used exp negative = .ok r → f words' used' exp' negative' = .ok r' → r = r'

abbrev WordsSliceFn :=
  alloc.vec.Vec U64 → Result (Slice U64 × (Slice U64 → alloc.vec.Vec U64))

def WordsViewFor (f : WordsSliceFn) : Prop :=
  ∀ words, ∃ back, f words = .ok (words.slice, back)

abbrev WordsView := WordsViewFor (feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global)

theorem normalizeDerived
    (zeros : @TrailingZerosContract exactPrimitives)
    (search : SliceSearch.LastIndex DivisionWordSearch.find)
    (mul : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : WordsView) :
    WordsNormalizePremise feelite_decnum.fixed_exact.normalized.normalize_words := by
  have observe : ∀ words used exp negative, WordsDomain words used exp →
      ∃ r, feelite_decnum.fixed_exact.normalized.normalize_words words used exp negative = .ok r ∧
        match r with
        | .Ok d => exactValue d = wordsInputValue words used exp negative ∧ Canonical d
        | .Err .Unrepresentable => ¬ ∃ d, exactValue d = wordsInputValue words used exp negative := by
    intro words used exp negative ⟨inside, trim, domain⟩
    have distance : DistanceFits exp.val := by
      have lower := domain.1
      unfold DistanceFits MaxExponent
      omega
    obtain ⟨result, raw, run, _, relation, observation, _⟩ :=
      normalize_words_observes zeros search mul first words used
        view inside trim exp negative distance
    refine ⟨result, run, ?_⟩
    subst result
    cases raw with
    | Ok _ => exact observation
    | Err error => cases error; exact observation
  refine ⟨observe, ?_⟩
  intro w u e n w' u' e' n' r r' h h' values run run'
  obtain ⟨stored, returned, hasValue⟩ := observe w u e n h
  obtain ⟨stored', returned', hasValue'⟩ := observe w' u' e' n' h'
  rw [← Result.ok_injective (returned.symm.trans run),
    ← Result.ok_injective (returned'.symm.trans run')]
  cases stored with
  | Ok left =>
    cases stored' with
    | Ok right =>
      exact congrArg core.result.Result.Ok
        (canonical_unique hasValue.2 hasValue'.2
          (hasValue.1.trans (values.trans hasValue'.1.symm)))
    | Err error =>
      cases error
      exact False.elim (hasValue' ⟨left, hasValue.1.trans values⟩)
  | Err error =>
    cases error
    cases stored' with
    | Ok right => exact False.elim (hasValue ⟨right, hasValue'.1.trans values.symm⟩)
    | Err error' => cases error'; rfl

theorem divide_with_exchange (swap : Swap) (exchange : Exchanges swap) (p : RemainingPremises)
    :
    let f : DivisionKernel := @feelite_decnum.WithExchange.fixed_division.wide.divide_fixed ⟨swap⟩
    ((WordsView → WordsNormalizePremise (@feelite_decnum.WithExchange.fixed_exact.normalized.normalize_words ⟨swap⟩)) ∧
      NormalizePremise (fun n => n.val) extracted.normalize64 ∧
      NormalizePremise (fun n => n.val) extracted.normalize128 ∧
      NormalizePremise coefficientValue extracted.normalize) ∧
    f = feelite_decnum.fixed_division.wide.divide_fixed ∧
    DivisionProof.divisionWithRoundingRange DivisionSpec.run ∧ DivisionSpec.CohortTarget DivisionSpec.run ∧
    DivisionSpecIndependent.TargetFor DivisionSpec.run := by
  dsimp only
  rw [feelite_decnum.WithExchange.normalization swap exchange,
    feelite_decnum.WithExchange.kernel swap exchange]
  have standard := p.toStandard
  have normalizers := (DivisionProof.contracts_from_standard standard).2
  exact ⟨⟨normalizeDerived (DivisionProof.normalizationZeros standard.standard) p.search
      p.carryingMulAdd p.first,
      normalizers.normalize64, normalizers.normalize128, normalizers.normalize⟩,
    rfl, divide p, cohort p, independentTarget p⟩

#print axioms actualFromU32
#print axioms actualFromU8
#print axioms actualBranch
#print axioms actualRefCmp
#print axioms actualMapOr
#print axioms actualRPosition
#print axioms RemainingPremises.toStandard
#print axioms normalizeDerived
#print axioms paddingDerived
end Feelite.DivisionExtractedWordProof

#print axioms Feelite.RadixCombineChecked.subtractDerived
