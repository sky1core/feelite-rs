import BoundaryProof
import CoreDivision
import CoreNormalization
import CoreQuantizeWords
import DecimalClassification
import DecimalClassificationProved
import CoreWorld.ExactArithmeticRadixCombine
import CoreWorld.ExactCombineModular
import CoreWorld.ExactArithmeticActiveMultiply
import CoreWorld.DivisionNormalizeCanonical
import CoreWorld.DivisionQuantumModelNarrow
import CoreWorld.FixedDecimalModuloProof
import CoreWorld.ArithmeticWordOrder
import CoreWorld.ArithmeticWordSearch
import CoreWorld.DivisionWordOrder
import CoreWorld.ModuloWordOrder
import CoreWorld.ModuloWordSearch

namespace Feelite.BoundaryDigits

open Aeneas Aeneas.Std Result
open BoundarySpec DecimalStorage
open feelite.Feelite

open RestatementView (stored IsNarrow WideReads ValidSlots)
open feelite.number (WideSlots)
def StorageLibraryContracts : Prop :=
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse ∧
    ∀ d : PublicClassificationSpec.FixedExactDecimal,
      PublicClassificationPremises.StorageContracts True (Fits 76 (RestatementView.value d))

private theorem withoutAddend (h : feelite.feelite_decnum.MulCarryContract) (x factor carry : U64) :
    ∃ low high, feelite.core.num.U64.carrying_mul_add x factor carry 0#u64 = .ok (low, high) ∧
      low.val + high.val * (2 ^ 64 : Nat) = x.val * factor.val + carry.val := by
  obtain ⟨low, high, call, value⟩ := h x factor carry 0#u64
  have zero : (0#u64).val = 0 := rfl
  exact ⟨low, high, call, by omega⟩

structure ArithmeticPremises : Prop where
  fromU32Holds : feelite.Feelite.ExactDecimalArithmeticPremises.FromU32Premise feelite.I128.Insts.CoreConvertFromU32.from
  unsignedAbsHolds : feelite.Feelite.ExactDecimalArithmeticPremises.UnsignedAbsPremise feelite.core.num.I128.unsigned_abs
  firstMutHolds : feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut
  carryingAddHolds : feelite.Feelite.RadixCombineChecked.CarryWord feelite.core.num.U64.carrying_add
  borrowingSubHolds : feelite.Feelite.RadixCombineChecked.BorrowWord feelite.core.num.U64.borrowing_sub
  mulCarryHolds : feelite.feelite_decnum.MulCarryContract
  trailingZerosHolds : @feelite.Feelite.DecimalNormalization.TrailingZerosContract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives
  toI64Holds : @feelite.Feelite.DecimalNormalization.I128ToI64Contract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives
  toU64Holds : @feelite.Feelite.DecimalNormalization.I128ToU64Contract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives

theorem ArithmeticPremises.contracts :
  ∀ (_p : ArithmeticPremises)
    (_iteratorCmp : IteratorOrder.IteratorCmpPremise @feelite.core.iter.traits.iterator.Iterator.cmp.default)
    (_referenceOrd : IteratorOrder.ReferenceOrdAt @feelite.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
    (_search : SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find),
  feelite.Feelite.ExactDecimalArithmeticPremises.Contracts := by
  intro p iteratorCmp referenceOrd search
  obtain ⟨word, doubleWord, wide⟩ := CoreNormalization.arithmetic
    p.toI64Holds p.toU64Holds p.fromU32Holds p.trailingZerosHolds search
    (withoutAddend p.mulCarryHolds) p.firstMutHolds
  exact {
    fromU32Holds := p.fromU32Holds
    unsignedAbsHolds := p.unsignedAbsHolds
    carryingMulAddHolds := withoutAddend p.mulCarryHolds
    firstMutHolds := p.firstMutHolds
    iterCmpHolds := ArithmeticWordOrder.premise iteratorCmp referenceOrd
    mapOrHolds := ⟨rfl, fun _ _ => rfl⟩
    rPositionHolds := ArithmeticWordSearch.premise search
    padding := CorePadding.padding p.trailingZerosHolds p.fromU32Holds search
    combineHolds := RadixCombineChecked.combine_contract p.carryingAddHolds p.borrowingSubHolds
    mulActiveHolds := feelite.feelite_decnum.mulActiveExactArithmetic p.mulCarryHolds
    normalizeWordHolds := word
    normalizeDoubleWordHolds := doubleWord
    normalizeWideHolds := wide }

private theorem normalizeScalar {C : Type} {magnitude : C → Nat}
    {inst : feelite.feelite_decnum.fixed_exact.normalized.Normalization C}
    (signed : DecimalNormalization.NormalizeSignedCast)
    (unsigned : DecimalNormalization.NormalizeUnsignedCast)
    (zero : ∀ c, inst.is_zero c = .ok (decide (magnitude c = 0)))
    (pad : ∀ c places, ∃ out, inst.pad c places = .ok out ∧
      match out with
      | .Ok v => DecimalNormalization.storedMagnitude v = magnitude c * 10 ^ places.val ∧
          DecimalNormalization.storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ magnitude c * 10 ^ places.val)
    (strip : ∀ c limit, 0 ≤ limit.val → 0 < magnitude c →
      ∃ r, inst.strip c limit = .ok r ∧ NormalizeArithmeticContract.StripObservation (magnitude c) limit r) :
    DivisionCorePremises.NormalizePremise magnitude (feelite.feelite_decnum.fixed_exact.normalized.normalize inst) := by
  apply DecimalNormalization.normalize_correct signed unsigned
  intro c
  refine ⟨zero c, fun places _ => pad c places, ?_⟩
  intro limit nonnegative positive
  obtain ⟨r, run, q, k, value, bounded, normal, observation⟩ := strip c limit nonnegative positive
  exact ⟨r, q, k, run, value, by simpa only [max_eq_left nonnegative] using bounded,
    by simpa only [max_eq_left nonnegative] using normal, by cases r <;> exact observation⟩

private theorem scalarZero {ty : UScalarTy} (c zero : UScalar ty) (zeroVal : zero.val = 0) :
    decide (c = zero) = decide (c.val = 0) := by
  simp only [UScalar.eq_equiv, zeroVal]

structure DivisionPremises : Prop where
  fromU32Holds : ∀ x, ∃ y, feelite.Feelite.DivisionCorePremises.extracted.fromU32 x = .ok y ∧
    y.val = (x.val : Int)
  fromU8Holds : ∀ x, ∃ y, feelite.Feelite.DivisionCorePremises.extracted.fromU8 x = .ok y ∧
    y.val = (x.val : Int)
  carryingMulAddHolds : ∀ x factor carry, ∃ low high,
    feelite.Feelite.DivisionCorePremises.extracted.carryingMulAdd x factor carry 0#u64 = .ok (low, high) ∧
      low.val + high.val * feelite.Feelite.DivisionCorePremises.radix = x.val * factor.val + carry.val
  powHolds : ∀ base exp, base.val ^ exp.val < feelite.Feelite.DivisionCorePremises.radix →
    ∃ y, feelite.Feelite.DivisionCorePremises.extracted.pow base exp = .ok y ∧ y.val = base.val ^ exp.val
  branchHolds : ∀ value,
    feelite.Feelite.DivisionCorePremises.extracted.branch value = feelite.Feelite.DivisionCorePremises.branchModel value
  fromResidualHolds : feelite.Feelite.DivisionCorePremises.extracted.fromResidual none = .ok none
  borrowingSubHolds : feelite.Feelite.RadixCombineChecked.BorrowWord feelite.core.num.U64.borrowing_sub
  trailingZerosHolds : @feelite.Feelite.DecimalNormalization.TrailingZerosContract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives
  toI64Holds : @feelite.Feelite.DecimalNormalization.I128ToI64Contract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives
  toU64Holds : @feelite.Feelite.DecimalNormalization.I128ToU64Contract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives
  firstMutHolds : feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut
  trailingZeros128Holds : ∀ x, ∃ z, DivisionCorePremises.extracted.trailingZeros128 x = .ok z ∧
    DivisionCorePremises.TrailingZeros 128 x.val z.val
  wrappingPow64Holds : ∀ x n, ∃ y, DivisionCorePremises.extracted.wrappingPow64 x n = .ok y ∧
    y.val = x.val ^ n.val % 2 ^ 64
  wrappingPow128Holds : ∀ x n, ∃ y, DivisionCorePremises.extracted.wrappingPow128 x n = .ok y ∧
    y.val = x.val ^ n.val % 2 ^ 128

theorem DivisionPremises.contracts :
  ∀ (_p : DivisionPremises)
    (_iteratorCmp : IteratorOrder.IteratorCmpPremise @feelite.core.iter.traits.iterator.Iterator.cmp.default)
    (_referenceOrd : IteratorOrder.ReferenceOrdAt @feelite.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
    (_search : SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find)
    (_bitWidth : LimbDigitCount.BitWidth feelite.core.num.U64.bit_width),
  feelite.Feelite.DivisionCorePremises.Contracts := by
  intro p iteratorCmp referenceOrd search bitWidth
  have rightmost := DivisionWordSearch.premise search
  have comparison := DivisionWordOrder.premise iteratorCmp referenceOrd
  have sub := RadixCombineChecked.subtractDerived p.borrowingSubHolds
  have firstWord : QuantumPrimitiveContracts.FirstWordMut := by
    intro s x xs _ shape
    obtain ⟨put, run, written⟩ := p.firstMutHolds s
    simp only [shape, List.head?_cons] at run written
    refine ⟨put, run, fun y => ?_⟩
    rw [written y]
    simp [Slice.setAtNat, shape]
  have zeros : ∀ x, ∃ z, DivisionCorePremises.extracted.trailingZeros64 x = .ok z ∧
      DivisionCorePremises.TrailingZeros 64 x.val z.val := by
    intro x
    obtain ⟨z, run, bound, divisibility⟩ := p.trailingZerosHolds x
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
  have standard : DivisionCorePremises.StandardLibraryContracts DivisionCorePremises.extracted := {
    exponentCast := p.toI64Holds
    fromU32 := p.fromU32Holds
    fromU8 := p.fromU8Holds
    carryingMulAdd := p.carryingMulAddHolds
    pow := p.powHolds
    bitWidth64 := bitWidth
    trailingZeros64 := zeros
    trailingZeros128 := p.trailingZeros128Holds
    wrappingPow64 := p.wrappingPow64Holds
    wrappingPow128 := p.wrappingPow128Holds
    refCmp := referenceOrd
    iterCmp := comparison
    mapOr := ⟨rfl, fun _ _ => rfl⟩
    rPosition := fun it start _ => rightmost it start
    branch := p.branchHolds
    fromResidual := p.fromResidualHolds }
  exact ⟨standard, {
    divWord := CoreDivision.quotient
    padding64 := ArithmeticNormalizePadding.stripWordHolds
    padding128 := ArithmeticNormalizePadding.stripDoubleWordHolds p.trailingZerosHolds
    padding := CorePadding.padding p.trailingZerosHolds p.fromU32Holds search
    combine := sub
    quantum64 := QuantumModelNarrow.word_quantum_contract standard
    quantum128 := QuantumModelNarrow.double_word_quantum_contract standard
    quantum := QuantumModelNarrow.quantum_model_contract comparison sub
      ⟨fun it start _ => rightmost it start, ⟨rfl, fun _ _ => rfl⟩, CoreDivision.quantize⟩
      p.carryingMulAddHolds firstWord p.fromU32Holds
    normalize64 := normalizeScalar p.toI64Holds p.toU64Holds
      (fun c => congrArg Result.ok (scalarZero c 0#u64 rfl)) (ArithmeticNormalizePadding.pad64_correct p.carryingMulAddHolds
        (fun s _ => p.firstMutHolds s))
      (ArithmeticNormalizePadding.strip64_correctWithWiden p.fromU32Holds)
    normalize128 := normalizeScalar p.toI64Holds p.toU64Holds
      (fun c => congrArg Result.ok (scalarZero c 0#u128 rfl)) (ArithmeticNormalizePadding.pad128_correct p.carryingMulAddHolds
        (fun s _ => p.firstMutHolds s))
      (ArithmeticNormalizePadding.strip128_correctWithWiden p.fromU32Holds p.trailingZerosHolds)
    normalize := CoreNormalization.quotient p.toI64Holds p.toU64Holds p.fromU32Holds
      p.trailingZerosHolds search p.carryingMulAddHolds p.firstMutHolds }⟩

structure ModuloPremises : Prop where
  fromU32Holds : feelite.Feelite.DecimalModuloPremises.FromU32Premise feelite.I64.Insts.CoreConvertFromU32.from
  absDiffHolds : feelite.Feelite.DecimalModuloPremises.AbsDiffPremise feelite.core.num.I64.abs_diff
  firstMutHolds : feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut
  borrowingSubHolds : feelite.Feelite.RadixCombineChecked.BorrowWord feelite.core.num.U64.borrowing_sub
  mulCarryHolds : feelite.feelite_decnum.MulCarryContract
  toI64Holds : @feelite.Feelite.DecimalNormalization.I128ToI64Contract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives

theorem ModuloPremises.contracts :
  ∀ (_p : ModuloPremises) (_digits : DecimalClassificationProved.Calls),
  feelite.Feelite.DecimalModuloPremises.Contracts := by
  intro p digits
  exact DecimalModuloMapOrDischarged.complete {
    fromU32Holds := p.fromU32Holds
    widenU32Holds := digits.widening
    absDiffHolds := p.absDiffHolds
    toI64Holds := p.toI64Holds
    carryingMulAddHolds := withoutAddend p.mulCarryHolds
    firstMutHolds := fun s _ => p.firstMutHolds s
    refCmpHolds := digits.referenceOrd
    iterCmpHolds := ModuloWordOrder.premise digits.iteratorCmp digits.referenceOrd
    rPositionHolds := ModuloWordSearch.premise digits.search
    padding := CorePadding.padding digits.trailing digits.widening digits.search
    combineHolds := RadixCombineChecked.subtractDerived p.borrowingSubHolds
    mulActiveHolds := feelite.feelite_decnum.mulActiveExactArithmetic p.mulCarryHolds
    trailingZerosHolds := digits.trailing }

structure RoundingPremises : Prop where
  fromU32Holds : DecimalQuantizationPremises.FromU32Premise feelite.I64.Insts.CoreConvertFromU32.from

theorem RoundingPremises.padding :
  (∀ e, ∃ gap, feelite.core.num.I64.abs_diff core.num.I64.MAX e = .ok gap ∧
    gap.val = (core.num.I64.MAX.val - e.val).natAbs) →
  DecimalClassificationProved.Calls → NumberPadding.Contracts := by
  intro distance digits
  exact CoreDivision.PaddingCalls.contracts ⟨digits.trailing, digits.widening, digits.search,
    distance, fun count _ => digits.widen count⟩

theorem RoundingPremises.contracts :
  ∀ (_p : RoundingPremises)
    (_digits : DecimalClassificationProved.Calls),
  feelite.Feelite.DecimalQuantizationPremises.Contracts := by
  intro p digits
  exact CoreQuantizeWords.contracts p.fromU32Holds digits


namespace Checks

def arithmetic : Prop :=
  ArithmeticPremises → DecimalClassificationProved.Calls → StorageLibraryContracts →
    BoundaryResults.ArithmeticExecutionTarget (Fits 76)
      feelite.eval.numeric.fixed_stored_operation BoundaryResults.arithmeticInput

def division : Prop :=
  DivisionPremises → DecimalClassificationProved.Calls → StorageLibraryContracts →
    BoundaryResults.DivisionExecutionTarget BoundaryDivisionProof.fitsQuotient
      feelite.eval.builtin_scalar.fixed_division

def modulo : Prop :=
  ModuloPremises → DecimalClassificationProved.Calls → StorageLibraryContracts →
    BoundaryResults.ModuloExecutionTarget (Fits 76) feelite.eval.builtin_scalar.modulo

def rounding : Prop :=
  RoundingPremises → DecimalClassificationProved.Calls → StorageLibraryContracts →
    BoundaryResults.CheckedRoundExecutionTarget feelite.eval.builtin_scalar.round

def operator : Prop :=
  ArithmeticPremises → DivisionPremises → DecimalClassificationProved.Calls → StorageLibraryContracts →
    BoundaryResults.OperatorExecutionTarget BoundaryDivisionProof.fitsQuotient
      feelite.eval.numeric.arithmetic

def correct : Prop :=
  ArithmeticPremises → DecimalClassificationProved.Calls → StorageLibraryContracts →
    ∀ slots span operation op a b,
      BoundaryResults.arithmeticExecution (Fits 76) (BoundaryResults.arithmeticInput op a b)
        (feelite.eval.numeric.fixed_stored_operation slots span operation op a b)
        slots span operation op a b

def success_iff : Prop :=
  ArithmeticPremises → DecimalClassificationProved.Calls → StorageLibraryContracts →
    ∀ slots span operation op a b,
      let q := combined op (value (stored a)) (value (stored b))
      let run := feelite.eval.numeric.fixed_stored_operation slots span operation op a b
      let input := BoundaryResults.arithmeticInput op a b
      let success := ∃ n out, run = .ok (.Ok n, out) ∧ Holds (stored n) q ∧ Canonical (stored n).1
      (success → (IsNarrow a ∧ IsNarrow b ∨ WideReads ∨ BoundaryResults.StorageContent input) →
        Fits 76 q) ∧
      (Fits 76 q → (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        BoundaryResults.SuccessfulExecution slots input run
          (fun n => Holds (stored n) q ∧ Canonical (stored n).1))

def public_arithmetic : Prop :=
  ArithmeticPremises → DecimalClassificationProved.Calls →
    ∀ (slots : WideSlots) (span : Span) (operation : Str) (op : Operation) (a b : Number),
      PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits (PublicClassificationSpec.coefficientValue (stored a).1.coefficient)
        (stored a).1.exponent.val) →
      PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits (PublicClassificationSpec.coefficientValue (stored b).1.coefficient)
        (stored b).1.exponent.val) →
      let q := combined op (value (stored a)) (value (stored b))
      Fits 76 q ∧
      (StorageLibraryContracts → (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        BoundaryResults.SuccessfulExecution slots (BoundaryResults.arithmeticInput op a b)
          (feelite.eval.numeric.fixed_stored_operation slots span operation op a b)
          (fun n => Holds (stored n) q ∧ Canonical (stored n).1))

end Checks

private theorem storageContracts (digits : DecimalClassificationProved.Calls)
    (library : StorageLibraryContracts) : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
  ⟨fun d => ⟨digits.contracts, (library.2 d).exponent, (library.2 d).branch,
    (library.2 d).fromResidual⟩, library.1⟩

theorem arithmetic : Checks.arithmetic := by
  intro kernel digits library
  exact BoundaryProof.arithmetic_holds (kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search)
    digits.search (storageContracts digits library)

private theorem divisionFromKernel (kernel : DivisionCorePremises.Contracts →
    DivisionProof.divisionWithRoundingRange DivisionSpec.run) : BoundaryFinalStatementTypes.division :=
  fun contracts => BoundaryDivisionProof.with_checked_kernel BoundaryCommon.store_exact (kernel contracts)

private theorem division_with_kernel (proved : DivisionCorePremises.Contracts →
    DivisionProof.divisionWithRoundingRange DivisionSpec.run) : Checks.division := by
  intro kernel digits library
  exact divisionFromKernel proved
    (kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth)
    digits.search (storageContracts digits library)

theorem division : Checks.division := division_with_kernel DivisionProof.checked_all

theorem modulo : Checks.modulo := by
  intro kernel digits library
  exact BoundaryProof.modulo_holds (kernel.contracts digits) digits.bitWidth
    (storageContracts digits library)

theorem rounding : Checks.rounding := by
  intro kernel digits library
  exact BoundaryProof.round_holds (kernel.contracts digits)
    ⟨digits.bitWidth, digits.widening, digits.trailing⟩ (storageContracts digits library)

private theorem operator_with_kernel (proved : DivisionCorePremises.Contracts →
    DivisionProof.divisionWithRoundingRange DivisionSpec.run) : Checks.operator := by
  intro two four digits library
  exact BoundaryOperatorProof.of_boundaries BoundaryProof.arithmetic_holds (divisionFromKernel proved)
    (two.contracts digits.iteratorCmp digits.referenceOrd digits.search)
    (four.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth)
    digits.search (storageContracts digits library)

theorem operator : Checks.operator := operator_with_kernel DivisionProof.checked_all

theorem correct : Checks.correct := fun kernel digits library => arithmetic kernel digits library

theorem public_arithmetic : Checks.public_arithmetic := by
  intro kernel digits slots span operation op a b ha hb
  have publicFits (d : PublicClassificationSpec.FixedExactDecimal)
      (pub : PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits (PublicClassificationSpec.coefficientValue d.coefficient)
        d.exponent.val)) : Fits 38 (value (d, .Ok ())) := by
    rw [BoundarySpec.value, BoundaryCommon.valueOf_eq]
    exact (DecimalClassification.public_iff d.coefficient d.exponent d.negative).mp pub
  have x := publicFits (stored a).1 ha
  have y := publicFits (stored b).1 hb
  have fit : Fits 76 (combined op (value (stored a)) (value (stored b))) := by
    cases op with
    | Add => exact DecimalStorage.add x y
    | Subtract => exact DecimalStorage.sub x y
    | Multiply => exact DecimalStorage.mul x y
  exact ⟨fit, fun library reads => (arithmetic kernel digits library slots span operation op a b reads).1 fit⟩

private theorem success_ne_failure (slots : WideSlots) (n : Number) (next : WideSlots)
    (failure : Result Failure) :
    (.ok (.Ok n, next) : SlotOutcome Number) ≠ failedWithSlots slots failure := by
  intro same
  obtain ⟨err, _, run⟩ := NumberStorageProof.bind_returned same.symm
  cases Result.ok_injective run

private theorem stored_success_fits
    (library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (slots : WideSlots) (span : Span) (operation : Str)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (n : Number) (next : WideSlots)
    (content : ¬ RestatementView.SelectsNarrow (RestatementView.toFixed d) → RestatementView.StoreValue)
    (run : feelite.eval.numeric.store_exact slots span operation d = .ok (.Ok n, next)) :
    Fits 76 (value (stored n)) := by
  let f := RestatementView.toFixed d
  let contracts := library.1 f
  have fit : Fits 76 (RestatementView.value f) := by
    by_contra outside
    exact success_ne_failure slots n next _ (run.symm.trans
      ((BoundaryCommon.store_exact library.2 slots span operation d contracts).2 outside))
  have rational : DecimalStoredNumber.rational f = RestatementView.value f :=
    (BoundaryCommon.valueOf_eq f).symm.trans (BoundaryFinalStatementTypes.storage_value_eq f).symm
  obtain ⟨c, _, _, storage, _⟩ := DecimalStoredNumber.storage_selected f
    ⟨contracts.classification, fun _ => contracts.exponent fit, contracts.branch, contracts.fromResidual⟩
  obtain ⟨selected, choice, fields, select⟩ := storage (rational.symm ▸ fit)
  let callback := feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure
  let args : feelite.eval.numeric.store_exact.closure := (span, operation)
  let place (selected : Option feelite.number.NumberStorage) : SlotOutcome Number := do
    let result ← feelite.core.option.Option.ok_or_else callback selected args
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue storage =>
      let (n, out) ← feelite.number.NumberStorage.place storage slots
      .ok (.Ok n, out)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Number (core.convert.FromSame feelite.eval.failure.EvaluationFailure) residual
      .ok (err, slots)
  have execution : feelite.eval.numeric.store_exact slots span operation d =
      Std.bind (feelite.number.decimal_text.stored_number f) place := by
    dsimp only [f]
    cases d with
    | Narrow n =>
      exact congrArg (fun selected => Std.bind selected place)
        (DecimalStoredNumber.stored_narrow_eq n contracts.classification)
    | Wide _ => rfl
  rw [execution, choice, Std.bind_ok] at run
  dsimp only [place] at run
  have chosen : feelite.core.option.Option.ok_or_else callback (some selected) args =
      BoundaryCallerPremises.okOrElseModel callback (some selected) args :=
    library.2 callback (some selected) args
  erw [chosen] at run
  simp only [BoundaryCallerPremises.okOrElseModel, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨⟨returned, output⟩, placed, same⟩ := NumberStorageProof.bind_returned run
  simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have obs : stored returned = (f, c) := by
    cases selected with
    | Narrow v =>
      have eq : returned = .Narrow v := congrArg Prod.fst (Result.ok_injective placed).symm
      rw [eq]
      exact fields
    | Wide w =>
      have eq : w = ⟨f, c⟩ := by
        change (w.numeric, w.public_domain) = (f, c) at fields
        cases w
        exact congrArg₂ feelite.number.WideNumber.mk (congrArg Prod.fst fields) (congrArg Prod.snd fields)
      subst w
      have notNarrow : ¬ RestatementView.SelectsNarrow f := by
        obtain ⟨selected, hs, _, _, shape⟩ := NumberStorageProof.selected
          (contracts.exponent fit) f c
        rw [Result.ok_injective (hs.symm.trans select)] at shape
        simp at shape
        exact shape
      have wideRun : Std.bind (feelite.number.WideSlots.store slots ⟨f, c⟩) (fun (p, o) =>
          .ok ((.Wide p : Number), o)) = .ok (returned, output) := placed
      obtain ⟨⟨p, o⟩, heap, pairEq⟩ := NumberStorageProof.bind_returned wideRun
      have valid : ValidSlots slots := by
        by_contra bad
        have badIndex : ¬ slots.next.val < slots.slots.val.length := by
          rw [slots.slots.property]
          exact bad
        have read : Array.index_mut_usize slots.slots slots.next = .fail .arrayOutOfBounds := by
          simp only [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq,
            List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt badIndex), bind_tc_eq, Std.bind_fail]
        unfold feelite.number.WideSlots.store feelite.number.WideSlots.store_loop at heap
        simp only [Std.lift, Std.bind_ok] at heap
        rw [Std.loop.eq_1] at heap
        simp only [feelite.number.WideSlots.store_loop.body, read, Std.bind_fail] at heap
        exact fail_not_ok heap
      have identity := (NumberStorageProof.wide_slots_store (content notNarrow) slots ⟨f, c⟩ valid).1 _ heap
      have resultShape : returned = .Wide p := congrArg Prod.fst (Result.ok_injective pairEq).symm
      rw [resultShape, identity.1]
      rfl
  rw [obs, value, ← BoundaryFinalStatementTypes.storage_value_eq]
  exact fit

theorem success_iff : Checks.success_iff := by
  intro kernel digits library slots span operation op a b
  have boundary := arithmetic kernel digits library slots span operation op a b
  refine ⟨?_, fun fit reads => (boundary reads).1 fit⟩
  rintro ⟨n, next, run, held, _⟩ h
  rcases h with narrow | reads | content
  · by_contra outside
    exact success_ne_failure slots n next _ (run.symm.trans ((boundary (Or.inl narrow)).2 outside))
  · by_contra outside
    exact success_ne_failure slots n next _ (run.symm.trans ((boundary (Or.inr reads)).2 outside))
  · have withKernelRun := BoundaryArithmeticProof.core_eq ▸ run
    unfold BoundaryArithmeticProof.withKernel at withKernelRun
    obtain ⟨x, hx, hxRun⟩ := NumberStorageProof.bind_returned withKernelRun
    obtain ⟨y, hy, hyRun⟩ := NumberStorageProof.bind_returned hxRun
    obtain ⟨d, hd, storedRun⟩ := NumberStorageProof.bind_returned hyRun
    cases d with
    | Err _ => exact (success_ne_failure slots n next _ storedRun.symm).elim
    | Ok d =>
      have input : BoundaryResults.arithmeticInput op a b = .ok (some d) := by
        simp only [BoundaryResults.arithmeticInput, hx, hy, hd, Std.bind_ok]
      exact held.1 ▸ stored_success_fits (storageContracts digits library)
        slots span operation d n next (content d input) storedRun

end Feelite.BoundaryDigits

#print axioms Feelite.BoundaryDigits.arithmetic
#print axioms Feelite.BoundaryDigits.division
#print axioms Feelite.BoundaryDigits.modulo
#print axioms Feelite.BoundaryDigits.rounding
#print axioms Feelite.BoundaryDigits.operator
#print axioms Feelite.BoundaryDigits.correct
#print axioms Feelite.BoundaryDigits.public_arithmetic
#print axioms Feelite.BoundaryDigits.success_iff
