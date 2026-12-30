import BoundaryFinalStatementTypes
import CoreWorld.DivisionProof
import CoreWorld.DivisionRelations

namespace Feelite.BoundaryDivisionProof

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open BoundaryCommon (valueOf_eq not_other toStr_ne)
open PublicClassificationSpec (FixedExactDecimal valueOf)
open feelite.Feelite

open feelite.number (WideSlots)
open RestatementView (stored ValidSlots resultView toFixed IsNarrow WideReads)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)

private abbrev DivisionError := feelite.feelite_decnum.fixed_division.CompactDivisionError

theorem value_eq (x : FixedExactDecimal) : DivisionSpec.exactValue x = valueOf x := by
  unfold DivisionSpec.exactValue
  rw [DivisionEquiv.decimalValue_eq_mul, valueOf_eq]
  rfl

theorem storable_iff (q : ℚ) : DivisionSpec.FitsStorage q ↔ Storable q := by
  simp only [DivisionSpec.FitsStorage, DivisionSpec.FitsI64, DivisionEquiv.decimalValue_eq_mul, Storable, and_assoc]

theorem quotient_iff (kind : DivisionKind) (q r : ℚ) :
    Quotient kind q r ↔ DivisionSpec.HasRequiredFiniteQuotient kind q ∧ r = DivisionSpec.requiredValue kind q := by
  rw [← DivisionEquiv.requiredValue_iff]
  cases kind <;> rfl

theorem terminating_iff (q : ℚ) : DivisionSpec.FiniteDecimal q ↔ Terminating q :=
  DivisionEquiv.finiteDecimal_iff_isFiniteDecimal q

private noncomputable abbrev closure :=
  feelite.eval.builtin_scalar.fixed_division.closure.Insts.CoreOpsFunctionFnOnceTupleCompactDivisionErrorEvaluationFailure

private theorem kept (stored : ExactDecimal) (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Ok stored) (span, operation) =
      .ok (.Ok stored : core.result.Result ExactDecimal Failure) := rfl

private theorem mapped_zero (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err .ZeroDivisor) (span, operation) = (do
      let built ← feelite.eval.builtin_scalar.issue span operation
        (toStr "DIVISION_BY_ZERO") (toStr "a zero divisor has no quotient")
      .ok (.Err built : core.result.Result ExactDecimal Failure)) := rfl

private theorem mapped_overflow (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err .Unrepresentable) (span, operation) = (do
      let built ← feelite.eval.numeric.range_overflow span operation
      .ok (.Err built : core.result.Result ExactDecimal Failure)) := rfl

private theorem mapped_invalid (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err .NonTerminating) (span, operation) = (do
      let built ← feelite.eval.builtin_scalar.issue span operation
        (toStr "INVALID_NUMBER") feelite.eval.builtin_scalar.INVALID_DECIMAL_MESSAGE
      .ok (.Err built : core.result.Result ExactDecimal Failure)) := rfl

private theorem message :
    feelite.eval.builtin_scalar.INVALID_DECIMAL_MESSAGE =
      toStr "the numeric operation has no valid decimal result" := by
  unfold feelite.eval.builtin_scalar.INVALID_DECIMAL_MESSAGE
  rfl

private theorem unfolded :
  ∀ (slots : WideSlots) (span : Span) (operation : Str) (a b : Number) (kind : DivisionKind),
    feelite.eval.builtin_scalar.fixed_division slots span operation (Array.make 2#usize [a, b]) kind = (do
      let x ← feelite.number.Number.exact_operand_ref a
      let y ← feelite.number.Number.exact_operand_ref b
      let result ← feelite.feelite_decnum.fixed_division.wide.divide_fixed x y kind
      match result with
      | .Ok d => feelite.eval.numeric.store_exact slots span operation d
      | .Err .ZeroDivisor => failedWithSlots slots (feelite.eval.builtin_scalar.zero_divisor span operation)
      | .Err .Unrepresentable => failedWithSlots slots (feelite.eval.numeric.range_overflow span operation)
      | .Err .NonTerminating => failedWithSlots slots (feelite.eval.builtin_scalar.issue span operation (toStr "INVALID_NUMBER") feelite.eval.builtin_scalar.INVALID_DECIMAL_MESSAGE)) := by
  intro slots span operation a b kind
  have first : Array.index_usize (Array.make 2#usize [a, b]) 0#usize = .ok a := rfl
  have second : Array.index_usize (Array.make 2#usize [a, b]) 1#usize = .ok b := rfl
  simp only [feelite.eval.builtin_scalar.fixed_division, first, second, Std.bind_ok]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext result
  cases result with
  | Ok d => simp only [kept, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  | Err error =>
    cases error <;> (first | rw [mapped_zero, Std.bind_assoc] | rw [mapped_invalid, Std.bind_assoc] | rw [mapped_overflow, Std.bind_assoc]) <;>
      simp only [feelite.eval.builtin_scalar.zero_divisor, failedWithSlots, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_eq]

def divisionAtScale (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (operation : Str)
    (a b : Number) (kind : DivisionKind) : Prop :=
  let y := value (stored b)
  let q := value (stored a) / y
  (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
  (y ≠ 0 → kind = .Exact → ¬ Terminating q → NoFiniteQuotientWithSlots run slots span operation) ∧
  (∀ r, y ≠ 0 → Quotient kind q r → fitsQuotient kind q r → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) r) ∧
  (∀ r, y ≠ 0 → Quotient kind q r → ¬ fitsQuotient kind q r →
    run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def divisionChecked (f : BoundaryResults.DivisionRun) : Prop :=
  ∀ slots span operation a b kind, ValidSlots slots → KindValid kind →
    divisionAtScale (f slots span operation (Array.make 2#usize [a, b]) kind)
      slots span operation a b kind

private theorem scale_iff {kind : DivisionKind} {q r : ℚ} (hq : Quotient kind q r) :
    fitsQuotient kind q r ↔ Fits 76 r ∧ ¬ DivisionProof.outsideRoundingRange kind q := by
  have eq := ((quotient_iff kind q r).mp hq).2
  unfold fitsQuotient
  apply and_congr_right
  intro fit
  cases kind with
  | Exact => simp [DivisionProof.outsideRoundingRange]
  | Floor | Ceil =>
    have small : |r| < (DivisionCorePremises.capacity : ℚ) * (10 : ℚ) ^ (0 : Int) :=
      (DecimalStorage.magnitude_lt fit).trans (by norm_num [DivisionCorePremises.capacity])
    simp only [DivisionProof.outsideRoundingRange, DivisionProof.exceedsTicks, ← eq, small.not_ge,
      and_false, not_false_eq_true]
  | HalfEven s =>
    have limit : ((10 ^ 76 : Nat) : ℚ) * (10 : ℚ) ^ (-(s.val : Int)) =
        (10 : ℚ) ^ 76 / 10 ^ s.val := by
      rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv]
    simp only [DivisionProof.outsideRoundingRange, DivisionProof.exceedsTicks, ← eq, limit, not_and,
      not_le, lt_div_iff₀ (by positivity : (0 : ℚ) < 10 ^ s.val)]
    tauto

private theorem bind_division {a b : Number} {kind : DivisionKind} {result : DivisionSpec.RawDivisionResult}
    (run : (do let x ← feelite.number.Number.exact_operand_ref a
               let y ← feelite.number.Number.exact_operand_ref b
               feelite.feelite_decnum.fixed_division.wide.divide_fixed x y kind) = .ok result)
    {β : Type} (next : DivisionSpec.RawDivisionResult → Result β) :
    (do let x ← feelite.number.Number.exact_operand_ref a
        let y ← feelite.number.Number.exact_operand_ref b
        let r ← feelite.feelite_decnum.fixed_division.wide.divide_fixed x y kind
        next r) = next result := by
  let lhs := feelite.number.Number.exact_operand_ref a
  let rhs := feelite.number.Number.exact_operand_ref b
  let kernel x y := feelite.feelite_decnum.fixed_division.wide.divide_fixed x y kind
  have assoc := (Std.bind_assoc lhs (fun x => Std.bind rhs (kernel x)) next).trans
    (congrArg (Std.bind lhs) (funext fun x => Std.bind_assoc rhs (kernel x) next))
  have executed : Std.bind lhs (fun x => Std.bind rhs (kernel x)) = .ok result := run
  exact assoc.symm.trans (by rw [executed, Std.bind_ok])

private theorem from_allowed :
  NumberStorageSpec.StoreExact → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (slots : WideSlots) (span : Span) (operation : Str) (a b : Number) (kind : DivisionKind)
    (result : DivisionSpec.RawDivisionResult),
    (do
      let x ← feelite.number.Number.exact_operand_ref a
      let y ← feelite.number.Number.exact_operand_ref b
      feelite.feelite_decnum.fixed_division.wide.divide_fixed x y kind) = .ok result →
    DivisionSpec.AllowedResult (stored a).1 (stored b).1 kind (resultView result) →
    BoundaryResults.divisionExecution (fun _ _ => Fits 76)
      (feelite.eval.builtin_scalar.fixed_division slots span operation
        (Array.make 2#usize [a, b]) kind) slots span operation a b kind := by
  intro storage library slots span operation a b kind result run allowed reads
  rw [unfolded, bind_division run]
  cases result with
  | Ok d =>
    obtain ⟨nonzero, finite, required⟩ := allowed
    rw [value_eq] at nonzero
    unfold DivisionSpec.HasRequiredValue at required
    simp only [value_eq] at finite required
    have unique : ∀ r, Quotient kind (value (stored a) / value (stored b)) r →
        r = valueOf (toFixed d) := by
      intro r other
      exact ((quotient_iff kind _ r).1 other).2.trans required.symm
    refine ⟨fun zero => absurd zero nonzero, ?_, ?_, ?_⟩
    · rintro - rfl infinite
      exact absurd ((terminating_iff _).1 finite) infinite
    · intro r _ other fit
      rw [unique r other] at fit ⊢
      exact BoundaryFinalStatementTypes.store_success storage library slots span operation d _
        (by unfold BoundaryResults.divisionInput; rw [bind_division run])
        (BoundaryFinalStatementTypes.storage_value_eq _ ▸ fit)
    · intro r _ other outside
      rw [unique r other] at outside
      exact (storage library.2 slots span operation d (library.1 _)).2
        (BoundaryFinalStatementTypes.storage_value_eq _ ▸ outside)
  | Err error =>
    cases error with
    | ZeroDivisor =>
      have zero : value (stored b) = 0 := by
        change DivisionSpec.exactValue (stored b).1 = 0 at allowed
        rwa [value_eq] at allowed
      exact ⟨fun _ =>
          ⟨_, toStr_ne _ _ (by decide +kernel),
            not_other _ (by decide +kernel) (by decide +kernel), _, rfl⟩,
        fun nonzero => absurd zero nonzero,
        fun _ nonzero => absurd zero nonzero, fun _ nonzero => absurd zero nonzero⟩
    | NonTerminating =>
      obtain ⟨nonzero, infinite⟩ := allowed
      cases kind with
      | Exact =>
        simp only [value_eq] at nonzero infinite
        refine ⟨fun zero => absurd zero nonzero,
          fun _ _ _ => ⟨_, not_other _ (by decide +kernel) (by decide +kernel), _, rfl⟩,
          ?_, ?_⟩ <;> intro r _ other <;>
          exact absurd ((terminating_iff _).2 other.1) infinite
      | Floor => exact infinite.elim
      | Ceil => exact infinite.elim
      | HalfEven scale => exact infinite.elim
    | Unrepresentable =>
      obtain ⟨nonzero, finite, unstorable⟩ := allowed
      rw [value_eq] at nonzero
      simp only [value_eq] at finite unstorable
      rw [storable_iff] at unstorable
      refine ⟨fun zero => absurd zero nonzero, ?_, ?_, fun _ _ _ _ => rfl⟩
      · rintro - rfl infinite
        exact absurd ((terminating_iff _).1 finite) infinite
      · intro r _ other storable
        rw [((quotient_iff kind _ r).1 other).2] at storable
        exact absurd (DecimalStorage.capacity storable) unstorable

theorem with_checked_kernel :
  NumberStorageSpec.StoreExact → DivisionProof.divisionWithRoundingRange DivisionSpec.run →
    BoundaryFinalStatementTypes.OperandSearch →
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.DivisionExecutionTarget fitsQuotient feelite.eval.builtin_scalar.fixed_division := by
  intro storage checked search library slots span operation a b kind valid reads
  have dom : DivisionSpec.InDomain kind := by cases kind <;> exact valid
  obtain ⟨result, run, large, small⟩ := checked (stored a).1 (stored b).1 kind dom
  have aRead := BoundaryFinalStatementTypes.operand_of_search search a
    (fun wide => reads.resolve_left (fun narrow => wide narrow.1))
  have bRead := BoundaryFinalStatementTypes.operand_of_search search b
    (fun wide => reads.resolve_left (fun narrow => wide narrow.2))
  have computed : (do
      let x ← feelite.number.Number.exact_operand_ref a
      let y ← feelite.number.Number.exact_operand_ref b
      feelite.feelite_decnum.fixed_division.wide.divide_fixed x y kind) = .ok result := by
    rw [aRead, bRead]
    exact run
  simp only [value_eq] at large small
  by_cases excess : DivisionProof.outsideRoundingRange kind (value (stored a) / value (stored b))
  · have err : result = .Err .Unrepresentable := by
      have observed := large excess
      cases result with
      | Ok _ => cases observed
      | Err e =>
        cases observed
        rfl
    have computedErr := computed.trans (congrArg Result.ok err)
    have nz : value (stored b) ≠ 0 := by
      intro zero
      rw [zero, div_zero] at excess
      exact DivisionProof.within_zero kind excess
    have failed : feelite.eval.builtin_scalar.fixed_division slots span operation
        (Array.make 2#usize [a, b]) kind =
        failedWithSlots slots (feelite.eval.numeric.range_overflow span operation) := by
      rw [unfolded, bind_division computedErr]
    rw [failed]
    refine ⟨fun zero => False.elim (nz zero), ?_, ?_, fun _ _ _ _ => rfl⟩
    · rintro _ rfl
      exact False.elim excess
    · intro r _ hq fits
      exact False.elim (((scale_iff hq).mp fits).2 excess)
  obtain ⟨zero, infinite, yes, no⟩ := from_allowed storage library slots span operation
    a b kind result computed (by cases result with
      | Ok d => cases d <;> exact small excess
      | Err _ => exact small excess) reads
  exact ⟨zero, infinite, fun r nz hq fit => yes r nz hq fit.1,
    fun r nz hq bad => no r nz hq fun fit => bad ((scale_iff hq).mpr ⟨fit, excess⟩)⟩

theorem with_storage :
  NumberStorageSpec.StoreExact → DivisionCorePremises.Contracts → BoundaryFinalStatementTypes.OperandSearch →
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.DivisionExecutionTarget fitsQuotient feelite.eval.builtin_scalar.fixed_division := by
  intro storage contracts
  exact with_checked_kernel storage (DivisionProof.checked_all contracts)

theorem holds : BoundaryFinalStatementTypes.division := with_storage BoundaryCommon.store_exact

end Feelite.BoundaryDivisionProof
