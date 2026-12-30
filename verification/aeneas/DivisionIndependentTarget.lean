import DivisionProof
import DivisionRelations
import DivisionNormalizeCanonical
import NormalizeModel
import DivisionArithmeticScale
import DivisionWordSearch
import WordDivisionTraversal
import DivisionExtractedWords.ExactCombineModular

theorem Feelite.DivisionProof.independent_target_of_contracts :
    Feelite.DivisionCorePremises.Contracts → Feelite.DivisionSpecIndependent.TargetFor Feelite.DivisionSpec.run :=
  fun c => (Feelite.DivisionEquiv.divisionWithRoundingRange_iff_targetFor _).mp
    (Feelite.DivisionProof.checked_all c)

#print axioms Feelite.DivisionProof.independent_target_of_contracts

namespace Feelite.DivisionMapOrDischarged
open Aeneas Aeneas.Std

open Feelite.DivisionCorePremises

structure RemainingPremises : Prop where
  fromU32 : ∀ x, ∃ y, extracted.fromU32 x = .ok y ∧ y.val = x.val
  fromU8 : ∀ x, ∃ y, extracted.fromU8 x = .ok y ∧ y.val = x.val
  carryingMulAdd : ∀ x factor carry, ∃ lo hi, extracted.carryingMulAdd x factor carry 0#u64 = .ok (lo, hi) ∧ lo.val + hi.val * radix = x.val * factor.val + carry.val
  pow : ∀ base exp, base.val ^ exp.val < radix → ∃ y, extracted.pow base exp = .ok y ∧ y.val = base.val ^ exp.val
  bitWidth64 : ∀ x : U64, ∃ b, extracted.bitWidth64 x = .ok b ∧
    b.val = if x.val = 0 then 0 else Nat.log 2 x.val + 1
  trailingZeros64 : ∀ x, ∃ z, extracted.trailingZeros64 x = .ok z ∧ TrailingZeros 64 x.val z.val
  trailingZeros128 : ∀ x, ∃ z, extracted.trailingZeros128 x = .ok z ∧ TrailingZeros 128 x.val z.val
  wrappingPow64 : ∀ x n, ∃ y, extracted.wrappingPow64 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 64
  wrappingPow128 : ∀ x n, ∃ y, extracted.wrappingPow128 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 128
  refCmp : ∀ a b, extracted.refCmp a b = core.cmp.OrdU64.cmp a b
  iterCmp : ∀ (a b : WordIter), a.i = 0 → b.i = 0 → a.slice.val.length = 4 → b.slice.val.length = 4 → extracted.iterCmp ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩
  rPosition : RPositionPremise extracted.rPosition
  branch : ∀ value, extracted.branch value = branchModel value
  fromResidual : extracted.fromResidual none = .ok none
  product : ProductContracts extracted

theorem mapOrHolds (index : Option Usize) :
    feelite_decnum.core.option.Option.map_or
      feelite_decnum.payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
      index 0#usize () = mapOrModel index := by
  cases index <;> rfl

theorem complete (p : RemainingPremises) : Contracts := by
  refine ⟨?_, p.product⟩
  exact ⟨p.fromU32, p.fromU8, p.carryingMulAdd, p.pow, p.bitWidth64, p.trailingZeros64,
    p.trailingZeros128, p.wrappingPow64, p.wrappingPow128, p.refCmp, p.iterCmp,
    ⟨mapOrHolds none, fun i _ => mapOrHolds (some i)⟩, p.rPosition,
    p.branch, p.fromResidual⟩

theorem remaining_iff_contracts : RemainingPremises ↔ Contracts :=
  ⟨complete, fun c =>
    ⟨c.1.fromU32,
      c.1.fromU8,
      c.1.carryingMulAdd,
      c.1.pow,
      c.1.bitWidth64,
      c.1.trailingZeros64,
      c.1.trailingZeros128,
      c.1.wrappingPow64,
      c.1.wrappingPow128,
      c.1.refCmp,
      c.1.iterCmp,
      c.1.rPosition,
      c.1.branch,
      c.1.fromResidual,
      c.2⟩⟩

theorem divideFixed (p : RemainingPremises) :
    Feelite.DivisionProof.divisionWithRoundingRange Feelite.DivisionSpec.run :=
  DivisionProof.checked_all (complete p)

#print axioms divideFixed

theorem divideFixedCohort (p : RemainingPremises) :
    Feelite.DivisionSpec.CohortTarget Feelite.DivisionSpec.run :=
  DivisionProof.cohort_holds (complete p)

#print axioms divideFixedCohort

theorem divideFixedIndependent (p : RemainingPremises) :
    Feelite.DivisionSpecIndependent.TargetFor Feelite.DivisionSpec.run :=
  DivisionProof.independent_target_of_contracts (complete p)

#print axioms divideFixedIndependent

#print axioms mapOrHolds

end Feelite.DivisionMapOrDischarged

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std
open DivisionCorePremises DivisionSpec DivisionNormalizeCanonical DecimalNormalization
open feelite_decnum feelite_decnum.fixed_exact.normalized
open private successful_bind from DivisionExactArithmetic

private theorem stored_decimal_width {s : StoredCoefficient} {e : I64} {negative : Bool}
    (width : storedWidth s) {r : ExactDecimal} (run : s.decimal e negative = .ok r) :
    WidthCanonical (.Ok r) := by
  cases s with
  | Narrow n =>
    simp only [StoredCoefficient.decimal] at run
    split at run <;> cases Result.ok_injective run
    · simp only [ExactDecimal.ZERO, WidthCanonical]
    · exact True.intro
  | Wide n =>
    cases Result.ok_injective run
    exact width

private theorem normalize_width_of_leaves {C : Type} {inst : Normalization C}
    {c : C} {magnitude : Nat} (leaves : NormalizationLeaves inst c magnitude)
    (e : I128) (negative : Bool) (r : ExactDecimal)
    (run : fixed_exact.normalized.normalize inst c e negative = .ok (.Ok r)) : WidthCanonical (.Ok r) := by
  unfold fixed_exact.normalized.normalize at run
  rw [leaves.zero, Std.bind_ok] at run
  by_cases zero : magnitude = 0
  · simp only [decide_eq_true zero, ite_true] at run
    cases Result.ok_injective run
    simp only [ExactDecimal.ZERO, WidthCanonical]
  simp only [decide_eq_false zero, Bool.false_eq_true, ↓reduceIte, Std.lift, Std.bind_ok] at run
  split at run
  · obtain ⟨distance, _, run⟩ := successful_bind run
    obtain ⟨cast, _, run⟩ := successful_bind run
    cases cast with
    | Err err =>
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        fixed_exact.normalized.normalize.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Std.bind_tc_ok, Std.bind_ok] at run
    | Ok places =>
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        Std.bind_ok] at run
      obtain ⟨padded, hp, observation⟩ := leaves.pad places (Nat.pos_of_ne_zero zero)
      rw [hp, Std.bind_ok] at run
      cases padded with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          Std.bind_ok] at run
      | Ok stored =>
        simp only [Std.bind_ok] at run
        obtain ⟨d, hd, same⟩ := successful_bind run
        cases Result.ok_injective same
        exact stored_decimal_width observation.2 hd
  · rename_i notHigh
    obtain ⟨limit, subtraction, run⟩ := successful_bind run
    let max := core.convert.num.FromI128I64.from core.num.I64.MAX
    change (max - e : Result I128) = Result.ok limit at subtraction
    have spec := IScalar.sub_equiv max e
    rw [subtraction] at spec
    have value : limit.val = max.val - e.val := spec.2.1
    have leMax : e.val ≤ max.val := le_of_not_gt notHigh
    have nonnegative : 0 ≤ limit.val := by rw [value]; exact sub_nonneg.mpr leMax
    obtain ⟨stripped, _, _, hs, _, _, _, observation⟩ :=
      leaves.strip limit nonnegative (Nat.pos_of_ne_zero zero)
    rw [hs, Std.bind_ok] at run
    cases stripped with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Std.bind_ok] at run
    | Ok pair =>
      obtain ⟨stored, removed⟩ := pair
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨_, _, run⟩ := successful_bind run
      obtain ⟨cast, _, run⟩ := successful_bind run
      cases cast with
      | Err err =>
        simp [core.result.Result.map_err,
          fixed_exact.normalized.normalize.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          Std.bind_tc_ok, Std.bind_ok] at run
      | Ok exponent =>
        simp only [core.result.Result.map_err,
          Std.bind_ok] at run
        obtain ⟨d, hd, same⟩ := successful_bind run
        cases Result.ok_injective same
        exact stored_decimal_width observation.2.2 hd

theorem exact_quotient_widthCanonical_of_leaves {W : Type}
    (inst : feelite_decnum.fixed_division.wide.DivisionCoefficient W)
    (n d : W) (delta : I128) (negative : Bool)
    (word : ∀ c : U64, NormalizationLeaves
      U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization c c.val)
    (double : ∀ c : U128, NormalizationLeaves
      U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization c c.val)
    (wide : ∀ c : feelite_decnum.Uint256, NormalizationLeaves
      feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization c (coefficientValue c))
    {r : ExactDecimal}
    (run : feelite_decnum.fixed_division.wide.exact_quotient inst n d delta negative = .ok (.Ok r)) :
    WidthCanonical (.Ok r) :=
  exact_quotient_widthCanonical inst n d delta negative
    (fun c => normalize_width_of_leaves (word c))
    (fun c => normalize_width_of_leaves (double c))
    (fun c => normalize_width_of_leaves (wide c)) run

private theorem singleRun_of_leaves {C : Type} {inst : Normalization C} {magnitude : C → Nat}
    (leaves : ∀ c, NormalizationLeaves inst c (magnitude c)) :
    SingleRunContract magnitude (fixed_exact.normalized.normalize inst) := by
  intro c e negative domain
  refine normalize_observes ?_ ?_ (leaves c) e negative domain
  · intro x
    obtain ⟨fits, outside⟩ := DivisionOperandScale.toI64 x
    exact ⟨fits, fun h => ⟨(), outside h⟩⟩
  · intro x lo hi
    exact (DivisionOperandScale.toU64 x).1 ⟨lo, hi⟩

theorem contracts_from_normalization
    (standard : StandardLibraryContracts extracted)
    (borrow : RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub)
    (first : QuantumPrimitiveContracts.FirstWordMut)
    (search : SliceSearch.LastIndex DivisionWordSearch.find)
    (padding64 : ScalarPaddingPremise (fun n => n.val) extracted.padding64)
    (padding128 : ScalarPaddingPremise (fun n => n.val) extracted.padding128)
    (padding : PaddingPremise extracted.padding)
    (word : NormalizePremise (fun n => n.val) extracted.normalize64)
    (double : NormalizePremise (fun n => n.val) extracted.normalize128)
    (wide : NormalizePremise coefficientValue extracted.normalize) :
    Contracts := by
  have division : DivWordPremise extracted.divWord := by
    intro words divisor length allowed
    obtain ⟨r, q, call, size, value, remainder⟩ :=
      WordDivisionTraversal.divide words divisor (by rcases allowed with h | h <;> omega)
    exact ⟨r, q, call, size.trans length, value, remainder⟩
  have combination : CombinePremise extracted.combine := RadixCombineChecked.subtractDerived borrow
  have drop : AggregateDecimalDownshift.ContractsUpTo 4 8 := by
    refine ⟨fun i h _ => DivisionWordSearch.premise search i h, ⟨rfl, fun _ _ => rfl⟩, ?_⟩
    intro words divisor _ _ ⟨k, _, _, power⟩
    exact WordDivisionTraversal.divide words divisor (by rw [power]; positivity)
  have quantum := QuantumModelNarrow.quantum_model_contract standard.iterCmp combination
    drop standard.carryingMulAdd first standard.fromU32
  exact ⟨standard, ⟨division, padding64, padding128, padding, combination,
    QuantumModelNarrow.word_quantum_contract standard,
    QuantumModelNarrow.double_word_quantum_contract standard, quantum, word, double, wide⟩⟩

theorem divideFixed_from_normalization
    (standard : StandardLibraryContracts extracted)
    (borrow : RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub)
    (first : QuantumPrimitiveContracts.FirstWordMut)
    (search : SliceSearch.LastIndex DivisionWordSearch.find)
    (padding64 : ScalarPaddingPremise (fun n => n.val) extracted.padding64)
    (padding128 : ScalarPaddingPremise (fun n => n.val) extracted.padding128)
    (padding : PaddingPremise extracted.padding)
    (word : ∀ c : U64, NormalizationLeaves
      U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization c c.val)
    (double : ∀ c : U128, NormalizationLeaves
      U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization c c.val)
    (wide : ∀ c : Uint256, NormalizationLeaves
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization c (coefficientValue c)) :
    divisionWithRoundingRange run ∧ CohortTarget run ∧ DivisionSpecIndependent.TargetFor run := by
  have contracts := contracts_from_normalization standard borrow first search padding64 padding128 padding
    (normalizePremise_of_singleRun (singleRun_of_leaves word))
    (normalizePremise_of_singleRun (singleRun_of_leaves double))
    (normalizePremise_of_singleRun (singleRun_of_leaves wide))
  exact ⟨checked_all contracts, cohort_holds contracts, independent_target_of_contracts contracts⟩

end Feelite.DivisionProof
