import BoundaryDivisionProof
import CoreDivision
import CoreWorld.NormalizeArithmeticPrimitives
import CoreWorld.ExactCombineModular
import CoreWorld.DivisionQuantumModelNarrow
import CoreWorld.DivisionQuantumScalarDiscard
import DecimalClassificationProved
import DecimalQuantize
import DirectArithmetic
import ExactArithmeticStd

namespace Feelite.DivisionStorage

open Aeneas Aeneas.Std
open feelite.Feelite
open feelite.Feelite.DecimalNormalization
open feelite.Feelite.NormalizeExtractedBridge (exactPrimitives)
open feelite.feelite_decnum.fixed_exact.normalized

private theorem signedCast : NormalizeSignedCast := by
  intro e
  obtain ⟨fits, outside⟩ := ExactArithmeticStd.toI64 e
  exact ⟨fits, fun h => ⟨(), outside h⟩⟩

private theorem unsignedCast : NormalizeUnsignedCast :=
  fun e lo hi => (ExactArithmeticStd.toU64 e).1 ⟨lo, hi⟩

theorem normalize (outer : @OuterContractsFor exactPrimitives 8)
    (scale : @ScaleModelContract exactPrimitives) :
    DivisionCorePremises.NormalizePremise DivisionSpec.coefficientValue DivisionCorePremises.extracted.normalize := by
  apply normalize_correct signedCast unsignedCast
  intro c
  refine ⟨DivisionProof.is_zero_correct c, ?_, ?_⟩
  · intro places _
    obtain ⟨scaled, fits, run, range, mag⟩ := scale c places
    rw [NormalizeExtractedBridge.scaleSame] at run
    cases fits with
    | false =>
      refine ⟨.Err .Unrepresentable, ?_, Nat.le_of_not_gt (fun h => Bool.false_ne_true (range.mpr h))⟩
      change feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad c places = _
      simp only [feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad,
        StoredCoefficient.pad_wide, run, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | true =>
      obtain ⟨out, store, value, width⟩ := ArithmeticNormalizePadding.from_wide_correct scaled
      refine ⟨.Ok out, ?_, value.trans (mag rfl), width⟩
      change feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad c places = _
      simp only [feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad,
        StoredCoefficient.pad_wide, run, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, store]
  · intro limit nonnegative positive
    let capped := IScalar.hcast .U64 (core.cmp.impls.OrdI128.min limit
      (UScalar.hcast .I128 core.num.U64.MAX))
    have capVal : (capped.val : Int) = min limit.val (2 ^ 64 - 1) :=
      ArithmeticNormalizePadding.scalarLimit limit nonnegative
    obtain ⟨out, removed, run, bound, small, value, _, stopped⟩ :=
      feelite.Feelite.PaddingRemoval.padding outer c capped
    obtain ⟨i, cast, iVal⟩ := @OuterContractsFor.convert exactPrimitives 8 outer removed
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

open feelite.Feelite.RadixCombineChecked (BorrowWord)

namespace Core
open feelite.Feelite.DivisionCorePremises

structure Calls : Prop where
  first : feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut
  subtract : BorrowWord feelite.core.num.U64.borrowing_sub
  fromU8 : ∀ x, ∃ y, extracted.fromU8 x = .ok y ∧ y.val = (x.val : Int)
  carry : feelite.Feelite.QuantumPrimitiveContracts.CarryMulAdd
  pow : ∀ base exp, base.val ^ exp.val < radix →
    ∃ y, extracted.pow base exp = .ok y ∧ y.val = base.val ^ exp.val
  branch : ∀ value, extracted.branch value = branchModel value
  residual : extracted.fromResidual none = .ok none
  trailingZeros128 : ∀ x, ∃ z, extracted.trailingZeros128 x = .ok z ∧ TrailingZeros 128 x.val z.val
  wrappingPow64 : ∀ x n, ∃ y, extracted.wrappingPow64 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 64
  wrappingPow128 : ∀ x n, ∃ y, extracted.wrappingPow128 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 128
  digits : DecimalClassificationProved.Calls

theorem comparison (c : Calls) : feelite.Feelite.DivisionLimbQuotientNarrow.IterCmpPremise :=
  feelite.Feelite.DivisionWordOrder.premise c.digits.iteratorCmp c.digits.referenceOrd

private theorem standard (c : Calls) : StandardLibraryContracts extracted := by
  have zeros : ∀ x, ∃ z, extracted.trailingZeros64 x = .ok z ∧ TrailingZeros 64 x.val z.val := by
    intro x
    obtain ⟨z, run, bound, divisibility⟩ := c.digits.trailing x
    refine ⟨z, run, ?_, ?_⟩
    · intro zero
      exact le_antisymm bound ((divisibility 64 (by decide)).mp (zero ▸ dvd_zero _))
    · intro nonzero
      refine ⟨(divisibility z.val bound).mpr le_rfl, fun k hk => ?_⟩
      have fit : x.val < 2 ^ 64 := x.hBounds
      have small : k ≤ 64 := by
        by_contra! large
        exact (not_le_of_gt fit) ((Nat.pow_le_pow_right (by decide) large.le).trans
          (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) hk))
      exact (divisibility k small).mp hk
  refine {
    exponentCast := signedCast
    fromU32 := c.digits.widening
    fromU8 := c.fromU8
    carryingMulAdd := c.carry
    pow := c.pow
    bitWidth64 := c.digits.bitWidth
    trailingZeros64 := zeros
    trailingZeros128 := c.trailingZeros128
    wrappingPow64 := c.wrappingPow64
    wrappingPow128 := c.wrappingPow128
    refCmp := c.digits.referenceOrd
    iterCmp := comparison c
    mapOr := ⟨rfl, fun _ _ => rfl⟩
    rPosition := fun it start _ => feelite.Feelite.DivisionWordSearch.premise c.digits.search it start
    branch := c.branch
    fromResidual := c.residual }

private theorem scalarNormalize {C : Type} {inst : Normalization C} {magnitude : C → Nat}
    (zero : ∀ n, inst.is_zero n = .ok (decide (magnitude n = 0)))
    (pad : ∀ n places, 0 < magnitude n → ∃ r, inst.pad n places = .ok r ∧
      match r with
      | .Ok v => DecimalNormalization.storedMagnitude v = magnitude n * 10 ^ places.val ∧
          DecimalNormalization.storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ magnitude n * 10 ^ places.val)
    (strip : ∀ n limit, 0 ≤ limit.val → 0 < magnitude n →
      ∃ r, inst.strip n limit = .ok r ∧ NormalizeArithmeticContract.StripObservation (magnitude n) limit r) :
    NormalizePremise magnitude (feelite.feelite_decnum.fixed_exact.normalized.normalize inst) := by
  apply normalize_correct signedCast unsignedCast
  intro n
  refine ⟨zero n, pad n, ?_⟩
  intro limit nonnegative positive
  obtain ⟨r, run, q, k, value, bound, stopped, result⟩ := strip n limit nonnegative positive
  rw [max_eq_left nonnegative] at bound stopped
  exact ⟨r, q, k, run, value, bound, stopped, by
    cases r with
    | Ok pair =>
      obtain ⟨v, i⟩ := pair
      cases v <;> exact result
    | Err error => cases error; exact result⟩

private theorem scalarZero {ty : UScalarTy} (n : UScalar ty) (zero : UScalar ty)
    (zeroVal : zero.val = 0) :
    decide (n = zero) = decide (n.val = 0) :=
  decide_eq_decide.mpr ⟨fun equal => equal ▸ zeroVal,
    fun equal => UScalar.eq_of_val_eq (equal.trans zeroVal.symm)⟩

theorem contracts (c : Calls) : Contracts := by
  let std := standard c
  have position := feelite.Feelite.DivisionWordSearch.premise c.digits.search
  have drop : feelite.Feelite.AggregateDecimalDownshift.ContractsUpTo 4 8 :=
    ⟨fun i hi _ => position i hi, ⟨rfl, fun _ _ => rfl⟩, CoreDivision.quantize⟩
  have sub : CombinePremise extracted.combine :=
    feelite.Feelite.RadixCombineChecked.subtractDerived c.subtract
  have firstWord : feelite.Feelite.QuantumPrimitiveContracts.FirstWordMut := by
    intro s x xs _ shape
    obtain ⟨write, run, written⟩ := c.first s
    simp only [shape, List.head?_cons] at run written
    refine ⟨write, run, fun y => ?_⟩
    rw [written]
    simp [Slice.setAtNat, shape]
  have quantum := feelite.Feelite.QuantumModelNarrow.quantum_model_contract
    (comparison c) sub drop c.carry firstWord c.digits.widening
  obtain ⟨outer, scale⟩ := feelite.Feelite.NormalizeArithmeticContract.primitiveContracts
    c.digits.trailing c.digits.widening CorePadding.separate CorePadding.inPlace
    (@feelite.Feelite.NormalizeWordSearch.premiseFor exactPrimitives c.digits.search 8)
    ⟨rfl, fun _ _ => rfl⟩ c.carry (fun words _ => c.first words)
  refine ⟨std, {
    divWord := CoreDivision.quotient
    padding64 := ArithmeticNormalizePadding.stripWordHolds
    padding128 := ArithmeticNormalizePadding.stripDoubleWordHolds c.digits.trailing
    padding := CorePadding.padding c.digits.trailing c.digits.widening c.digits.search
    combine := sub
    quantum64 := feelite.Feelite.QuantumModelNarrow.word_quantum_contract std
    quantum128 := feelite.Feelite.QuantumModelNarrow.double_word_quantum_contract std
    quantum := quantum
    normalize64 := ?_
    normalize128 := ?_
    normalize := normalize outer scale }⟩
  · apply scalarNormalize
    · intro n
      exact congrArg Result.ok (scalarZero n 0#u64 rfl)
    · exact fun n places _ =>
        ArithmeticNormalizePadding.pad64_correct c.carry (fun words _ => c.first words) n places
    · exact ArithmeticNormalizePadding.strip64_correctWithWiden c.digits.widening
  · apply scalarNormalize
    · intro n
      exact congrArg Result.ok (scalarZero n 0#u128 rfl)
    · exact fun n places _ =>
        ArithmeticNormalizePadding.pad128_correct c.carry (fun words _ => c.first words) n places
    · exact ArithmeticNormalizePadding.strip128_correctWithWiden c.digits.widening c.digits.trailing

end Core

open BoundarySpec BoundaryDivisionProof DecimalStorage
open RestatementView (stored WideReads IsNarrow SelectsNarrow toFixed StoreValue Run ValidSlots)
open private scale_iff bind_division from BoundaryDivisionProof
open private storage_return from DecimalQuantize

def Statement : Prop :=
  Core.Calls →
  NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  ∀ slots span operation (a b : Number) (kind : DivisionKind),
    KindValid kind →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    let y := value (stored b)
    let q := value (stored a) / y
    let run := feelite.eval.builtin_scalar.fixed_division slots span operation
      (Array.make 2#usize [a, b]) kind
    let project := Aeneas.Std.bind run (fun (answer, _) => .ok answer)
    (y = 0 → ZeroDivisor project span operation ∧ ∀ out, run = .ok out → out.2 = slots) ∧
    (y ≠ 0 → kind = .Exact → ¬ Terminating q →
      NoFiniteQuotient project span operation ∧ ∀ out, run = .ok out → out.2 = slots) ∧
    (∀ r, y ≠ 0 → Quotient kind q r → fitsQuotient kind q r →
      ∃ d, BinaryArithmetic.divisionKernel kind a b = .ok (.Ok d) ∧
        (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
          Run (NumberStorageSpec.StorageReturnsAt slots d) run
            (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok n ∧ Holds (stored n) r))) ∧
    (∀ r, y ≠ 0 → Quotient kind q r → ¬ fitsQuotient kind q r →
      run = Aeneas.Std.bind (feelite.eval.numeric.range_overflow span operation)
        (fun e => .ok (.Err e, slots)))

private theorem failed_projection (slots : feelite.number.WideSlots) (failure : Result Failure) :
    Aeneas.Std.bind (failedWithSlots slots failure : SlotOutcome Number) (fun (answer, _) => .ok answer) =
      (failed failure : Result (Outcome Number)) ∧
    ∀ (out : Outcome Number × feelite.number.WideSlots),
      failedWithSlots slots failure = .ok out → out.2 = slots := by
  constructor
  · simp only [failedWithSlots, failed, Std.bind_assoc, Std.bind_ok]
  · intro out computed
    obtain ⟨e, _, returned⟩ := NumberStorageProof.bind_returned computed
    exact congrArg Prod.snd (Result.ok_injective returned).symm

theorem divide : Statement := by
  intro c library slots span operation a b kind kindValid reads
  let contracts := Core.contracts c
  let search := c.digits.search
  have store : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
    DecimalClassificationProved.exactStoreContracts library
  obtain ⟨zero, infinite, success, overflow⟩ := BoundaryDivisionProof.holds
    contracts search store slots span operation a b kind kindValid reads.symm
  dsimp only
  refine ⟨?_, ?_, ?_, overflow⟩
  · intro h
    obtain ⟨code, different, other, message, run⟩ := zero h
    obtain ⟨project, retained⟩ := failed_projection slots
      (feelite.eval.builtin_scalar.issue span operation code message)
    rw [run]
    exact ⟨⟨code, different, other, message, project⟩, retained⟩
  · intro h mode finite
    obtain ⟨code, other, message, run⟩ := infinite h mode finite
    obtain ⟨project, retained⟩ := failed_projection slots
      (feelite.eval.builtin_scalar.issue span operation code message)
    rw [run]
    exact ⟨⟨code, other, message, project⟩, retained⟩
  · intro r nz quotient fit
    let f := (stored a).1
    let g := (stored b).1
    have domain : feelite.Feelite.DivisionSpec.InDomain kind := by cases kind <;> exact kindValid
    obtain ⟨raw, run, checked⟩ := feelite.Feelite.DivisionProof.checked_all contracts f g kind domain
    have sameInput : feelite.Feelite.DivisionSpec.exactValue f / feelite.Feelite.DivisionSpec.exactValue g =
        value (stored a) / value (stored b) := congrArg₂ (· / ·) (value_eq f) (value_eq g)
    have within := ((scale_iff quotient).mp fit).2
    have correct := checked.2 (by simpa only [sameInput] using within)
    have required := (quotient_iff kind _ r).mp quotient
    rw [← sameInput] at required
    have wideValue : ∃ d, raw = .Ok d ∧ RestatementView.value (toFixed d) = r := by
      cases raw with
      | Ok d =>
        have same := correct.2.2.trans required.2.symm
        exact ⟨d, rfl, (BoundaryFinalStatementTypes.storage_value_eq _).trans
          ((value_eq _).symm.trans same)⟩
      | Err error =>
        cases error with
        | ZeroDivisor => exact (nz ((value_eq g).symm.trans correct)).elim
        | NonTerminating =>
          have no := correct.2
          have finite := required.1
          cases mode : kind with
          | Exact =>
            rw [mode] at no finite
            exact (no finite).elim
          | Floor | Ceil | HalfEven _ =>
            rw [mode] at no
            exact no.elim
        | Unrepresentable =>
          have impossible := correct.2.2
          rw [← required.2] at impossible
          exact (impossible ((storable_iff _).2 (DecimalStorage.capacity fit.1))).elim
    obtain ⟨d, rfl, fValue⟩ := wideValue
    have computed : BinaryArithmetic.divisionKernel kind a b = .ok (.Ok d) := by
      unfold BinaryArithmetic.divisionKernel
      rw [BoundaryFinalStatementTypes.operand_of_search search a
          (fun wide => reads.resolve_right (fun narrow => wide narrow.1)),
        BoundaryFinalStatementTypes.operand_of_search search b
          (fun wide => reads.resolve_right (fun narrow => wide narrow.2))]
      exact run
    have input : BoundaryResults.divisionInput a b kind = .ok (some d) := by
      unfold BoundaryResults.divisionInput
      rw [bind_division computed]
    refine ⟨d, computed, fun valid content => ?_⟩
    obtain ⟨observed, returned⟩ := success r nz quotient fit valid (by
      intro x hx
      have equal : x = d := Option.some.inj (Result.ok_injective (hx.symm.trans input))
      subst x
      exact content)
    refine ⟨fun out actual => ?_, fun returns => ?_⟩
    · obtain ⟨n, run, validOut, holds⟩ := observed out actual
      exact ⟨validOut, n, run, holds⟩
    · apply returned
      intro x hx fixed classification classified
      have equal : x = d := Option.some.inj (Result.ok_injective (hx.symm.trans input))
      subst x
      subst fixed
      have p := store.1 (toFixed d)
      have fits : Fits 76 (RestatementView.value (toFixed d)) := fValue.symm ▸ fit.1
      obtain narrow | ⟨classification', selected, returned⟩ :=
        storage_return slots d ⟨p.classification, fun _ => p.exponent fits, p.branch, p.fromResidual⟩
          fits returns
      · exact Or.inl narrow
      · exact Or.inr (Result.ok_injective (selected.symm.trans classified) ▸ returned)

end Feelite.DivisionStorage
#print axioms Feelite.DivisionStorage.normalize
#print axioms Feelite.DivisionStorage.Core.comparison
#print axioms Feelite.DivisionStorage.Core.contracts
#print axioms Feelite.DivisionStorage.divide
