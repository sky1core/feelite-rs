import ExactDecimalRefFinalStatementTypes
import BoundaryResults
import BoundaryCallerSpec
import BoundaryCallerPremises
import BoundaryPowerPremises
import CoreWorld.ExactDecimalArithmeticPremises
import CoreWorld.DivisionCorePremises
import CoreWorld.DecimalQuantizationPremises
import CoreWorld.DecimalModuloPremises
import CoreWorld.IntegerProjectionPremises
import BoundaryCommon
import BoundaryPowerSpec
import PowerScaleWiden
import CoreWorld.ActiveLimbMultiplyActual
import CoreWorld.LimbDigitCount
import CoreWorld.DivisionWordSearch

namespace Feelite.BoundaryDivisionProof

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage

def fitsQuotient (kind : DivisionKind) (q r : ℚ) : Prop :=
  Fits 76 r ∧ match kind with
    | .HalfEven s => q = r ∨ |r| * 10 ^ s.val < 10 ^ 76
    | _ => True

end Feelite.BoundaryDivisionProof

namespace Feelite.BoundaryFinalStatementTypes

open BoundarySpec BoundaryCallerSpec BoundaryCallerPremises BoundaryPowerPremises
open BoundaryPowerSpec (PowerTarget KindTarget FinishTarget)
open feelite.Feelite
open Aeneas Aeneas.Std
open RestatementView (stored IsNarrow WideReads ValidSlots SelectsNarrow StoreReturnsAt StoreValue Run)
open BoundaryResults (ArithmeticExecutionTarget DivisionExecutionTarget ModuloExecutionTarget
  CheckedRoundExecutionTarget OperatorExecutionTarget ParityExecutionTarget arithmeticInput)

abbrev OperandSearch := SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find

private theorem number_search (search : OperandSearch) :
    ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition := by
  intro it start _ i rest found
  exact DivisionWordSearch.premise search it start i rest found

theorem operand_of_search (search : OperandSearch) (n : Number)
    (reads : ¬ IsNarrow n → WideReads) :
    feelite.number.Number.exact_operand_ref n = RestatementView.operand (stored n).1 :=
  ExactDecimalRefFinalStatementTypes.exactOperandRef_holds (number_search search) n reads

theorem operand_returns (search : OperandSearch) (d : PublicClassificationSpec.FixedExactDecimal) :
    ∃ operand, RestatementView.operand d = .ok operand :=
  ExactDecimalRefFinalStatementTypes.fromWideReturns_holds (number_search search)
    d.coefficient d.exponent d.negative

theorem storage_value_eq (d : PublicClassificationSpec.FixedExactDecimal) :
    RestatementView.value d = PublicClassificationSpec.valueOf d := by
  rw [BoundaryCommon.valueOf_eq]
  unfold RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
  cases d.negative <;> simp

theorem store_observes (store : NumberStorageSpec.StoreExact)
    (library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (slots : feelite.number.WideSlots) (span : Span) (operation : Str)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (input : Result (Option feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal))
    (inputRun : input = .ok (some d))
    (fit : DecimalStorage.Fits 76 (RestatementView.value (RestatementView.toFixed d)))
    {post : Number → Prop}
    (observe : ∀ n classification, stored n = (RestatementView.toFixed d, classification) →
      Classified (RestatementView.toFixed d, classification) → post n) :
    BoundaryResults.SuccessfulExecution slots input
      (feelite.eval.numeric.store_exact slots span operation d) post := by
  intro valid content
  let f := RestatementView.toFixed d
  have calls := library.1 f
  obtain ⟨observes, returns⟩ := (store library.2 slots span operation d calls).1 fit valid
    (content d inputRun)
  refine ⟨?_, ?_⟩
  · rintro ⟨result, out⟩ computed
    obtain ⟨n, resultEq, c, encoded, outValid, _, classified⟩ := observes _ computed
    refine ⟨n, resultEq, outValid, ?_⟩
    change n = RestatementView.encode (f, c) at encoded
    apply observe n c _ classified
    rw [encoded, NumberStorageProof.encoded_fields (calls.exponent fit)]
  · intro condition
    apply returns
    by_cases narrow : SelectsNarrow f
    · exact Or.inl narrow
    · obtain ⟨c, _, classified⟩ := classifyNumber_holds calls.classification f.coefficient f.exponent
      exact Or.inr ⟨c, classified, (condition d inputRun c classified).resolve_left narrow⟩

theorem store_success (store : NumberStorageSpec.StoreExact)
    (library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (slots : feelite.number.WideSlots) (span : Span) (operation : Str)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (input : Result (Option feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal))
    (inputRun : input = .ok (some d))
    (fit : DecimalStorage.Fits 76 (RestatementView.value (RestatementView.toFixed d))) :
    BoundaryResults.SuccessfulExecution slots input
      (feelite.eval.numeric.store_exact slots span operation d)
      (fun n => Holds (stored n) (PublicClassificationSpec.valueOf (RestatementView.toFixed d))) :=
  store_observes store library slots span operation d input inputRun fit (fun _ _ fields classified =>
    ⟨congrArg value fields, fields.symm ▸ classified⟩)

structure QuantizeLibraryContracts : Prop where
  bitWidth : LimbDigitCount.BitWidth feelite.core.num.U64.bit_width
  fromU32 : DecimalQuantizationPremises.U32ToI128Contract feelite.I128.Insts.CoreConvertFromU32.from
  trailingZeros : DecimalQuantizationPremises.TrailingZerosContract feelite.core.num.U64.trailing_zeros

def arithmetic : Prop :=
  ExactDecimalArithmeticPremises.Contracts → OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    ArithmeticExecutionTarget (DecimalStorage.Fits 76)
      feelite.eval.numeric.fixed_stored_operation arithmeticInput

def division : Prop :=
  DivisionCorePremises.Contracts → OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.DivisionExecutionTarget BoundaryDivisionProof.fitsQuotient feelite.eval.builtin_scalar.fixed_division

def modulo : Prop :=
  DecimalModuloPremises.Contracts → LimbDigitCount.BitWidth feelite.core.num.U64.bit_width →
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    ModuloExecutionTarget (DecimalStorage.Fits 76) feelite.eval.builtin_scalar.modulo

def round : Prop :=
  DecimalQuantizationPremises.Contracts → QuantizeLibraryContracts → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    CheckedRoundExecutionTarget feelite.eval.builtin_scalar.round

def parity : Prop :=
  IntegerProjectionPremises.Contracts → IntegerProjectionPremises.FirstPremise feelite.core.slice.Slice.first →
    ParityExecutionTarget feelite.eval.builtin_scalar.parity

def operator : Prop :=
  ExactDecimalArithmeticPremises.Contracts → DivisionCorePremises.Contracts → OperandSearch →
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.OperatorExecutionTarget BoundaryDivisionProof.fitsQuotient feelite.eval.numeric.arithmetic

open Aeneas.Std in
def IterationTarget (f : Span → Str → Number → Result (Outcome I64)) : Prop :=
  ∀ span operation num,
    let x := value (stored num)
    let run := f span operation num
    (∀ k : ℤ, x = k → |x| < 10 ^ 18 → ∃ n : I64, run = .ok (.Ok n) ∧ n.val = k) ∧
    (((∀ k : ℤ, x ≠ k) ∨ 10 ^ 18 ≤ |x|) →
      ∃ message, run = failed (feelite.eval.failure.subset_stop span operation message))

def IterationExecutionTarget (f : Span → Str → Number → Result (Outcome I64)) : Prop :=
  ∀ span operation num, (IsNarrow num ∨ WideReads) →
    let x := value (stored num)
    let run := f span operation num
    (∀ k : ℤ, x = k → |x| < 10 ^ 18 → ∃ n : I64, run = .ok (.Ok n) ∧ n.val = k) ∧
    (((∀ k : ℤ, x ≠ k) ∨ 10 ^ 18 ≤ |x|) →
      ∃ message, run = failed (feelite.eval.failure.subset_stop span operation message))

def endpoint : Prop :=
  IntegerProjectionPremises.Contracts → IterationExecutionTarget feelite.eval.iteration_endpoint

def exponent : Prop :=
  IntegerProjectionPremises.Contracts → ExponentContracts →
    ExponentExecutionTarget feelite.eval.numeric.integer_power_exponent

def scale : Prop :=
  ScaleContracts → ScaleTarget feelite.eval.builtin_scalar.quantize_target

structure PowerLibraryContracts : Prop where
  scale : RoundedPowerExtracted.WidenFor feelite.I32.Insts.CoreConvertFromU8.from
  trailingZeros : DecimalQuantizationPremises.TrailingZerosContract feelite.core.num.U64.trailing_zeros
  storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts

def power : Prop :=
  IntegerProjectionPremises.Contracts → ExponentContracts → PowerLibraryContracts →
    PowerTarget feelite.eval.numeric.prepare_power

def finish : Prop :=
  PublicClassificationPremises.Contracts → FinishTarget feelite.eval.numeric.finish_integer_power
    feelite.feelite_decnum.rounded_power.fixed_integer_power_stage

def kind : Prop := KindTarget feelite.eval.numeric.division_kind

end Feelite.BoundaryFinalStatementTypes
