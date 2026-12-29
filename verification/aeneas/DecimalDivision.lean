import BoundaryDivisionProof
import DecimalQuantize
import BoundaryModuloProof

namespace Feelite.DecimalDivision

open Aeneas Aeneas.Std Result
open BoundarySpec DecimalStorage
open RestatementView (Run ValidSlots WideReads IsNarrow stored SelectsNarrow StoreValue toFixed resultView)
open feelite.number (WideSlots)
open feelite.Feelite
open PublicClassificationSpec (valueOf)
open private narrow_unit_at from DecimalArithmetic
open private unfolded bind_division scale_iff from BoundaryDivisionProof
open private storage_return from DecimalQuantize
open BoundaryDivisionProof (value_eq quotient_iff terminating_iff storable_iff)
open BoundaryCommon (toStr_ne not_other)

noncomputable def Required (slots : WideSlots) (span : Span) (operation : Str) (q : ℚ)
    (run : SlotOutcome Number) : Prop :=
  (Fits 76 q → ∃ n next, run = .ok (.Ok n, next) ∧ Holds (stored n) q ∧ ValidSlots next) ∧
  (¬ Fits 76 q → run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots)))

def fitsQuotient (kind : DivisionKind) (q r : ℚ) : Prop :=
  Fits 76 r ∧ match kind with
    | .HalfEven s => q = r ∨ |r| * 10 ^ s.val < 10 ^ 76
    | _ => True

noncomputable def divisionKernel (a b : Number) (kind : DivisionKind) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_division.wide.divide_fixed left right kind

noncomputable def moduloKernel (a b : Number) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_modulo.decimal_modulo left right

noncomputable def divisionRun (slots : WideSlots) (span : Span) (label : Str) (a b : Number) (kind : DivisionKind) :
    SlotOutcome Number :=
  feelite.eval.builtin_scalar.fixed_division slots span label (Array.make 2#usize [a, b]) kind

def divisionSuccess (slots : WideSlots) (run : SlotOutcome Number)
    (a b : Number) (kind : DivisionKind) (q : ℚ) : Prop :=
  (∀ d, divisionKernel a b kind = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → StoreValue) →
  Run (∀ d, divisionKernel a b kind = .ok (.Ok d) → NumberStorageSpec.StorageReturnsAt slots d)
    run (fun (out, next) =>
      ∃ n, out = .Ok n ∧ Holds (stored n) q ∧ ValidSlots next)

def moduloSuccess (slots : WideSlots) (span : Span) (label : Str)
    (a b : Number) (q : ℚ) : Prop :=
  (∀ d, moduloKernel a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → StoreValue) →
  Run (∀ d, moduloKernel a b = .ok (.Ok d) → NumberStorageSpec.StorageReturnsAt slots d)
    (feelite.eval.builtin_scalar.modulo slots span label a b) (fun (out, next) =>
      ∃ n, out = .Ok n ∧ Holds (stored n) q ∧ ValidSlots next)

noncomputable def DivisionAtExecution (slots : WideSlots) (run : SlotOutcome Number) (span : Span)
    (operation : Str) (a b : Number) (kind : DivisionKind) : Prop :=
  let y := value (stored b)
  let q := value (stored a) / y
  (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
  (y = 0 → (∃ outcome, ZeroDivisor outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
  (y ≠ 0 → kind = .Exact → ¬ Terminating q → (∃ outcome, NoFiniteQuotient outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
  ∀ r, y ≠ 0 → Quotient kind q r →
    (fitsQuotient kind q r → ValidSlots slots → divisionSuccess slots run a b kind r) ∧
    (¬ fitsQuotient kind q r → run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots)))

private theorem division_with_storage :
  feelite.Feelite.DivisionCorePremises.Contracts → BoundaryFinalStatementTypes.OperandSearch →
  ∀ slots span operation a b kind, KindValid kind →
    let run := divisionRun slots span operation a b kind
    let y := value (stored b)
    let q := value (stored a) / y
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (y = 0 → (∃ outcome, ZeroDivisor outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
    (y ≠ 0 → kind = .Exact → ¬ Terminating q → (∃ outcome, NoFiniteQuotient outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
    ∀ r, y ≠ 0 → Quotient kind q r →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 r) →
      (fitsQuotient kind q r → ValidSlots slots → divisionSuccess slots run a b kind r) ∧
      (¬ fitsQuotient kind q r → run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots))) := by
  intro contract search slots span operation a b kind valid
  dsimp only
  intro reads
  have dom : DivisionSpec.InDomain kind := by cases kind <;> exact valid
  obtain ⟨raw, run, large, small⟩ := DivisionProof.checked_all contract (stored a).1 (stored b).1 kind dom
  have left := BoundaryFinalStatementTypes.operand_of_search search a
    (fun wide => reads.resolve_left (fun narrow => wide narrow.1))
  have right := BoundaryFinalStatementTypes.operand_of_search search b
    (fun wide => reads.resolve_left (fun narrow => wide narrow.2))
  have computed : divisionKernel a b kind = .ok raw := by
    unfold divisionKernel
    rw [left, right]
    exact run
  simp only [value_eq] at large small
  unfold divisionRun
  rw [unfolded, bind_division computed]
  by_cases excess : DivisionProof.outsideRoundingRange kind (value (stored a) / value (stored b))
  · have err : raw = .Err .Unrepresentable := by
      have observed := large excess
      cases raw with
      | Ok _ => cases observed
      | Err e => cases observed; rfl
    rw [err]
    have nonzero : value (stored b) ≠ 0 := by
      intro zero
      rw [zero, div_zero] at excess
      exact DivisionProof.within_zero kind excess
    refine ⟨fun zero => (nonzero zero).elim, ?_, ?_⟩
    · rintro _ rfl
      exact excess.elim
    · intro r _ qr _ _
      refine ⟨fun fit => False.elim (((scale_iff qr).mp fit).2 excess), fun _ => ?_⟩
      simp only [failed, failedWithSlots, Std.bind_assoc, Std.bind_ok]
      rfl
  have allowed : DivisionSpec.AllowedResult (stored a).1 (stored b).1 kind (resultView raw) := by
    cases raw with
    | Ok d => cases d <;> exact small excess
    | Err _ => exact small excess
  cases raw with
  | Ok d =>
    obtain ⟨nonzero, finite, required⟩ := allowed
    rw [value_eq] at nonzero
    unfold DivisionSpec.HasRequiredValue at required
    simp only [value_eq] at finite required
    refine ⟨fun zero => (nonzero zero).elim, ?_, ?_⟩
    · rintro _ rfl infinite
      exact (infinite ((terminating_iff _).mp finite)).elim
    · intro r _ qr option base
      have same : r = valueOf (toFixed d) := ((quotient_iff kind _ r).mp qr).2.trans required.symm
      let fields := toFixed d
      have fitsOutput : Fits 76 (RestatementView.value fields) ↔ Fits 76 r := by
        rw [BoundaryFinalStatementTypes.storage_value_eq, ← same]
      have process := BoundaryCommon.store_exact option slots span operation d
        ⟨base.classification, fun h => base.exponent (fitsOutput.mp h), base.branch, base.fromResidual⟩
      refine ⟨?_, ?_⟩
      · intro fit valid content
        have physical : Fits 76 (RestatementView.value fields) := by
          rw [BoundaryFinalStatementTypes.storage_value_eq, ← same]
          exact fit.1
        obtain ⟨observes, returns⟩ := process.1 physical valid (content d computed)
        refine ⟨?_, fun h => returns (storage_return slots d ⟨base.classification, fun _ => base.exponent fit.1, base.branch, base.fromResidual⟩ physical (h d computed))⟩
        rintro ⟨res, next⟩ calculated
        obtain ⟨n, result, classification, encoded, validNext, _, classified⟩ := observes _ calculated
        have fieldsEq : stored n = (fields, classification) := by
          change n = RestatementView.encode (fields, classification) at encoded
          rw [encoded, NumberStorageProof.encoded_fields (base.exponent fit.1)]
        exact ⟨n, result, ⟨(congrArg value fieldsEq).trans same.symm, fieldsEq.symm ▸ classified⟩,
          validNext⟩
      · intro outside
        have physical : ¬ Fits 76 (RestatementView.value fields) := by
          rw [BoundaryFinalStatementTypes.storage_value_eq, ← same]
          intro inside
          exact outside ((scale_iff qr).mpr ⟨inside, excess⟩)
        change feelite.eval.numeric.store_exact slots span operation d = _
        rw [process.2 physical]
        simp only [failed, Std.bind_assoc, Std.bind_ok]
        rfl
  | Err error =>
    cases error with
    | ZeroDivisor =>
      have zero : value (stored b) = 0 := by
        change DivisionSpec.exactValue (stored b).1 = 0 at allowed
        rwa [value_eq] at allowed
      refine ⟨?_, fun nonzero => (nonzero zero).elim, fun _ nonzero => (nonzero zero).elim⟩
      intro _
      refine ⟨_, ⟨toStr "DIVISION_BY_ZERO", toStr_ne _ _ (by decide +kernel),
        not_other _ (by decide +kernel) (by decide +kernel), toStr "a zero divisor has no quotient", rfl⟩, ?_⟩
      simp only [feelite.eval.builtin_scalar.zero_divisor, failed, failedWithSlots,
        Std.bind_assoc, Std.bind_ok]
      rfl
    | NonTerminating =>
      obtain ⟨nonzero, infinite⟩ := allowed
      cases kind with
      | Exact =>
        simp only [value_eq] at nonzero infinite
        refine ⟨fun zero => (nonzero zero).elim,
          fun _ _ _ => ⟨_, ⟨toStr "INVALID_NUMBER", not_other _ (by decide +kernel) (by decide +kernel),
            feelite.eval.builtin_scalar.INVALID_DECIMAL_MESSAGE, rfl⟩, ?_⟩,
          fun r _ other => (infinite ((terminating_iff _).mpr other.1)).elim⟩
        simp only [failed, failedWithSlots, Std.bind_assoc, Std.bind_ok]
        rfl
      | Floor => exact infinite.elim
      | Ceil => exact infinite.elim
      | HalfEven scale => exact infinite.elim
    | Unrepresentable =>
      obtain ⟨nonzero, finite, unstorable⟩ := allowed
      rw [value_eq] at nonzero
      simp only [value_eq] at finite unstorable
      rw [storable_iff] at unstorable
      refine ⟨fun zero => (nonzero zero).elim, ?_, ?_⟩
      · rintro _ rfl infinite
        exact (infinite ((terminating_iff _).mp finite)).elim
      · intro r _ other _ _
        refine ⟨fun fit => ?_, fun _ => ?_⟩
        · have physical := DecimalStorage.capacity fit.1
          rw [((quotient_iff kind _ r).mp other).2] at physical
          exact (unstorable physical).elim
        · simp only [failed, failedWithSlots, Std.bind_assoc, Std.bind_ok]
          rfl

theorem division :
  feelite.Feelite.DivisionCorePremises.Contracts → BoundaryFinalStatementTypes.OperandSearch →
  ∀ slots span operation a b kind, KindValid kind →
    let run := divisionRun slots span operation a b kind
    let y := value (stored b)
    let q := value (stored a) / y
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (y = 0 → (∃ outcome, ZeroDivisor outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
    (y ≠ 0 → kind = .Exact → ¬ Terminating q → (∃ outcome, NoFiniteQuotient outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
    ∀ r, y ≠ 0 → Quotient kind q r →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
      (fitsQuotient kind q r → ValidSlots slots → divisionSuccess slots run a b kind r) ∧
      (¬ fitsQuotient kind q r → run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots))) := by
  intro contract search slots span operation a b kind valid
  dsimp only
  intro read
  obtain ⟨zero, infinite, quotient⟩ := division_with_storage contract search slots span operation a b kind valid read
  exact ⟨zero, infinite, fun r nz qr option base =>
    quotient r nz qr option ⟨base.classification, fun _ => base.exponent trivial, base.branch, base.fromResidual⟩⟩

theorem division_rejected (contract : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : BoundaryFinalStatementTypes.OperandSearch)
    (option : NumberStorageSpec.StoreExactPremises)
    (base : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (slots : WideSlots) (span : Span) (label : Str) (a b : Number) (kind : DivisionKind) (r : ℚ)
    (valid : KindValid kind) (read : IsNarrow a ∧ IsNarrow b ∨ WideReads)
    (nz : value (stored b) ≠ 0) (qr : Quotient kind (value (stored a) / value (stored b)) r)
    (bad : ¬ Fits 76 r) :
    divisionRun slots span label a b kind =
      (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots)) :=
  ((division_with_storage contract search slots span label a b kind valid read).2.2 r nz qr option
    ⟨base.classification, fun h => (bad h).elim, base.branch, base.fromResidual⟩).2 (fun h => bad h.1)

theorem coefficient_of_storable :
  ∀ (r : ℚ) (_h : Storable r),
    CoefficientFits r := by
  intro r h
  exact BoundaryModuloProof.coefficient_of_storable h

private theorem modulo_with_storage :
  feelite.Feelite.DecimalModuloPremises.Contracts →
  ∀ slots span operation a b,
    let y := value (stored b)
    let r := remainder (value (stored a)) y
    let run := feelite.eval.builtin_scalar.modulo slots span operation a b
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (y = 0 → (∃ outcome, ZeroDivisor outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
    (y ≠ 0 → BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 r) →
      (Fits 76 r → ValidSlots slots → moduloSuccess slots span operation a b r) ∧
      (¬ Fits 76 r → run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots)))) := by
  intro contracts slots span operation a b
  dsimp only
  intro reads
  let lhs := (stored a).1
  let rhs := (stored b).1
  have search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition :=
    contracts.rPositionHolds
  have left := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search a
    (fun wide => reads.resolve_left (fun narrow => wide narrow.1))
  have right := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search b
    (fun wide => reads.resolve_left (fun narrow => wide narrow.2))
  obtain ⟨x, hx⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    lhs.coefficient lhs.exponent lhs.negative
  obtain ⟨y, hy⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    rhs.coefficient rhs.exponent rhs.negative
  obtain ⟨raw, run, allowed⟩ := feelite.decimalModulo_holds contracts lhs rhs
  have kernel : feelite.feelite_decnum.fixed_modulo.decimal_modulo x y = .ok raw := by
    have hx' : DecimalModuloSpec.operand lhs = .ok x := hx
    have hy' : DecimalModuloSpec.operand rhs = .ok y := hy
    simpa only [DecimalModuloSpec.run, DecimalModuloSpec.withOperands, hx', hy', Std.bind_ok] using run
  have computed : moduloKernel a b = .ok raw := by
    simp only [moduloKernel, left.trans hx, right.trans hy, bind_tc_eq, Std.bind_ok, kernel]
  rw [BoundaryModuloProof.unfolded]
  simp only [left.trans hx, right.trans hy, kernel, Std.bind_ok]
  cases raw with
  | Ok d =>
    obtain ⟨nonzero, same⟩ := allowed
    change DecimalModuloSpec.exactValue (DecimalModuloSpec.toFixed d) = _ at same
    have equal : DecimalModuloSpec.toFixed d = toFixed d := by cases d <;> rfl
    rw [equal, BoundaryModuloProof.value_eq, BoundaryModuloProof.value_eq,
      BoundaryModuloProof.value_eq, BoundaryModuloProof.remainder_eq] at same
    change valueOf (toFixed d) = remainder (value (stored a)) (value (stored b)) at same
    rw [BoundaryModuloProof.value_eq] at nonzero
    refine ⟨fun zero => (nonzero zero).elim, ?_⟩
    intro _ option base
    let f := toFixed d
    have fitsOutput : Fits 76 (RestatementView.value f) ↔ Fits 76 (remainder (value (stored a)) (value (stored b))) := by
      rw [BoundaryFinalStatementTypes.storage_value_eq, same]
    have process := BoundaryCommon.store_exact option slots span operation d
      ⟨base.classification, fun h => base.exponent (fitsOutput.mp h), base.branch, base.fromResidual⟩
    refine ⟨?_, ?_⟩
    · intro fit valid
      have physical : Fits 76 (RestatementView.value f) := by
        rw [BoundaryFinalStatementTypes.storage_value_eq, same]
        exact fit
      have evaluate : feelite.eval.builtin_scalar.modulo slots span operation a b =
          feelite.eval.numeric.store_exact slots span operation d := by
        rw [BoundaryModuloProof.unfolded]
        simp only [left.trans hx, right.trans hy, kernel, Std.bind_ok]
      unfold moduloSuccess
      intro content
      rw [evaluate]
      obtain ⟨observes, returns⟩ := process.1 physical valid (content d computed)
      refine ⟨?_, fun h => returns (storage_return slots d ⟨base.classification, fun _ => base.exponent fit, base.branch, base.fromResidual⟩ physical (h d computed))⟩
      rintro ⟨res, next⟩ calculated
      obtain ⟨n, result, classification, encoded, validNext, _, classified⟩ := observes _ calculated
      have fields : stored n = (f, classification) := by
        change n = RestatementView.encode (f, classification) at encoded
        rw [encoded, NumberStorageProof.encoded_fields (base.exponent fit)]
      exact ⟨n, result, ⟨(congrArg value fields).trans same, fields.symm ▸ classified⟩, validNext⟩
    · intro bad
      have physical : ¬ Fits 76 (RestatementView.value f) := by
        rwa [BoundaryFinalStatementTypes.storage_value_eq, same]
      change feelite.eval.numeric.store_exact slots span operation d = _
      rw [process.2 physical]
      simp only [failed, Std.bind_assoc, Std.bind_ok]
      rfl
  | Err error =>
    cases error with
    | DivisionByZero =>
      have zero : value (stored b) = 0 := by
        change DecimalModuloSpec.exactValue rhs = 0 at allowed
        rwa [BoundaryModuloProof.value_eq] at allowed
      refine ⟨?_, fun nz => (nz zero).elim⟩
      intro _
      refine ⟨_, ⟨toStr "DIVISION_BY_ZERO", toStr_ne _ _ (by decide +kernel),
        not_other _ (by decide +kernel) (by decide +kernel), toStr "modulo is undefined for a zero divisor", rfl⟩, ?_⟩
      simp only [feelite.eval.builtin_scalar.modulo_zero_divisor, failed, failedWithSlots,
        Std.bind_assoc, Std.bind_ok]
      rfl
    | CoefficientOverflow =>
      obtain ⟨nonzero, outside⟩ := allowed
      rw [BoundaryModuloProof.value_eq] at nonzero
      rw [BoundaryModuloProof.value_eq, BoundaryModuloProof.value_eq,
        BoundaryModuloProof.remainder_eq, BoundaryModuloProof.fits_iff] at outside
      refine ⟨fun zero => (nonzero zero).elim, fun _ _ _ =>
        ⟨fun fit => (outside (BoundaryModuloProof.coefficient_of_storable (capacity fit))).elim, ?_⟩⟩
      intro _
      simp only [failed, failedWithSlots, Std.bind_assoc, Std.bind_ok]
      rfl

theorem modulo :
  feelite.Feelite.DecimalModuloPremises.Contracts →
  ∀ slots span operation a b,
    let y := value (stored b)
    let r := remainder (value (stored a)) y
    let run := feelite.eval.builtin_scalar.modulo slots span operation a b
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (y = 0 → (∃ outcome, ZeroDivisor outcome span operation ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
    (y ≠ 0 → BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
      (Fits 76 r → ValidSlots slots → moduloSuccess slots span operation a b r) ∧
      (¬ Fits 76 r → run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots)))) := by
  intro contract slots span operation a b
  dsimp only
  intro read
  obtain ⟨zero, remainder⟩ := modulo_with_storage contract slots span operation a b read
  exact ⟨zero, fun nz option base =>
    remainder nz option ⟨base.classification, fun _ => base.exponent trivial, base.branch, base.fromResidual⟩⟩

theorem modulo_rejected (contract : feelite.Feelite.DecimalModuloPremises.Contracts)
    (option : NumberStorageSpec.StoreExactPremises)
    (base : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (slots : WideSlots) (span : Span) (label : Str) (a b : Number)
    (read : IsNarrow a ∧ IsNarrow b ∨ WideReads) (nz : value (stored b) ≠ 0)
    (bad : ¬ Fits 76 (remainder (value (stored a)) (value (stored b)))) :
    feelite.eval.builtin_scalar.modulo slots span label a b =
      (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots)) :=
  ((modulo_with_storage contract slots span label a b read).2 nz option
    ⟨base.classification, fun h => (bad h).elim, base.branch, base.fromResidual⟩).2 bad

theorem grid :
  ∀ (digits : ℕ) (x : ℚ) (_hx : Fits digits x),
    ∃ k : ℤ, x * 10 ^ digits = k := by
  intro digits x hx
  exact DecimalStorage.grid hx

private theorem of_grid :
  ∀ (x : ℚ) (s : ℕ) (k : ℤ) (_hs : s ≤ 76)
    (_eq : x * 10 ^ s = k) (_mag : |x| * 10 ^ s < 10 ^ 76),
    Fits 76 x := by
  intro x s k hs eq mag
  refine ⟨k, s, ?_, hs, ?_⟩
  · have h : |(k : ℚ)| < 10 ^ 76 := by
      rw [← eq, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ s)]
      exact mag
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    exact_mod_cast h
  · rw [← eq, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

theorem remainder_bounded :
  ∀ (d e : ℕ) (_space : d + e ≤ 76)
    (x y : ℚ) (_hx : Fits d x) (_hy : Fits e y) (_nz : y ≠ 0),
    Fits 76 (remainder x y) := by
  intro d e space x y hx hy nz
  obtain ⟨c, t, hc, ht, eqy⟩ := hy
  let s := max d t
  obtain ⟨a, ha⟩ := DecimalStorage.grid (hx.widen (le_max_left d t))
  have st : t ≤ s := le_max_right _ _
  have hb : y * 10 ^ s = ((c * 10 ^ (s - t) : ℤ) : ℚ) := by
    rw [eqy, zpow_neg, zpow_natCast, mul_assoc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    conv => lhs; rhs; rhs; rw [← Nat.add_sub_of_le st, pow_add]
    rw [← mul_assoc _ (10 ^ t : ℚ), inv_mul_cancel₀ (by positivity), one_mul]
  have eq : remainder x y = y * Int.fract (x / y) := by
    rw [remainder, Int.fract, mul_sub, mul_div_cancel₀ _ nz]
  refine of_grid (remainder x y) s (a - c * 10 ^ (s - t) * ⌊x / y⌋) (by unfold s; omega) ?_ ?_
  · rw [Int.cast_sub, Int.cast_mul, ← ha, ← hb, remainder]
    ring
  · rw [eq, abs_mul, abs_of_nonneg (Int.fract_nonneg (x / y))]
    have bound := mul_le_of_le_one_right (abs_nonneg y) (Int.fract_lt_one (x / y)).le
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound (by positivity : (0 : ℚ) ≤ 10 ^ s))
    rw [← abs_of_pos (by positivity : (0 : ℚ) < 10 ^ s), ← abs_mul, hb,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Int.natAbs_mul, Int.natAbs_pow]
    have size : c.natAbs * 10 ^ (s - t) < 10 ^ 76 := by
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (by positivity : 0 < 10 ^ (s - t)))
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold s; omega)
    exact_mod_cast size

theorem public_remainder :
  ∀ (x y : ℚ) (_hx : Fits 38 x) (_hy : Fits 38 y) (_nz : y ≠ 0),
    Fits 76 (remainder x y) := by
  intro x y hx hy nz
  exact remainder_bounded 38 38 (by decide) x y hx hy nz

theorem public_modulo :
  feelite.Feelite.DecimalModuloPremises.Contracts →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
  ∀ slots span operation (a b : Number),
    DecimalArithmetic.Public a → DecimalArithmetic.Public b → value (stored b) ≠ 0 →
    let q := remainder (value (stored a)) (value (stored b))
    Fits 76 q ∧
    ((IsNarrow a ∧ IsNarrow b ∨ WideReads) → ValidSlots slots →
      moduloSuccess slots span operation a b q) := by
  intro contract option storage slots span label a b ha hb nz
  have fit := public_remainder _ _ ((DecimalArithmetic.public_iff _).mp ha)
    ((DecimalArithmetic.public_iff _).mp hb) nz
  exact ⟨fit, fun read => ((modulo contract slots span label a b read).2 nz option storage).1 fit⟩

theorem scaled_bound :
  ∀ (d e s : ℕ) (_space : d + e + s ≤ 76)
    (x y : ℚ) (_hx : Fits d x) (_hy : Fits e y) (_nz : y ≠ 0),
    |x / y * 10 ^ s| ≤ 10 ^ 76 - 1 := by
  intro d e s space x y hx hy nz
  obtain ⟨b, hb⟩ := DecimalStorage.grid hy
  have hn : b ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hb
    exact mul_ne_zero nz (by positivity) hb
  have one : (1 : ℚ) ≤ |(b : ℚ)| := by
    exact_mod_cast (show 1 ≤ |b| from Int.add_one_le_iff.mpr (abs_pos.mpr hn))
  rw [← mul_div_mul_right x y (by positivity : (10 : ℚ) ^ e ≠ 0), hb, div_mul_eq_mul_div,
    mul_assoc, ← pow_add, abs_div]
  apply le_trans (div_le_self (abs_nonneg _) one)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ (e + s))]
  apply le_trans (mul_le_mul_of_nonneg_right (magnitude_le hx) (by positivity))
  rw [sub_mul, one_mul, ← pow_add]
  exact sub_le_sub (pow_le_pow_right₀ (by norm_num) (by omega)) (one_le_pow₀ (by norm_num))

theorem quotient_bound :
  ∀ (x y : ℚ) (_hx : Fits 38 x) (_hy : Fits 38 y) (_nz : y ≠ 0),
    |x / y| ≤ 10 ^ 76 - 1 := by
  intro x y hx hy nz
  simpa only [pow_zero, mul_one] using scaled_bound 38 38 0 (by decide) x y hx hy nz

theorem rounded_bound :
  ∀ (x : ℚ) (s : ℕ) (n : ℤ)
    (_bound : |x * 10 ^ s| ≤ 10 ^ 76 - 1) (_near : HalfEvenNearest (x * 10 ^ s) n),
    |(n : ℚ) / 10 ^ s| * 10 ^ s < 10 ^ 76 := by
  intro x s n bound near
  have close : |x * 10 ^ s - (n : ℚ)| ≤ 1 / 2 := near.elim le_of_lt (fun h => h.1.le)
  rw [← abs_of_pos (by positivity : (0 : ℚ) < 10 ^ s), ← abs_mul,
    abs_of_pos (by positivity : (0 : ℚ) < 10 ^ s), div_mul_cancel₀ _ (by positivity)]
  have h := abs_sub_le (n : ℚ) (x * 10 ^ s) 0
  rw [sub_zero, sub_zero, abs_sub_comm (n : ℚ)] at h
  linarith

theorem rounded_fits :
  ∀ (x : ℚ) (s : ℕ) (n : ℤ) (_hs : s ≤ 76)
    (_bound : |x * 10 ^ s| ≤ 10 ^ 76 - 1) (_near : HalfEvenNearest (x * 10 ^ s) n),
    Fits 76 ((n : ℚ) / 10 ^ s) := by
  intro x s n hs bound near
  exact of_grid ((n : ℚ) / 10 ^ s) s n hs (div_mul_cancel₀ _ (by positivity)) (rounded_bound x s n bound near)

theorem public_divround_zero :
  feelite.Feelite.DivisionCorePremises.Contracts →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
  ∀ slots span operation (a b : Number),
    DecimalArithmetic.Public a → DecimalArithmetic.Public b → value (stored b) ≠ 0 →
    ∀ r, Quotient (.HalfEven 0#u8) (value (stored a) / value (stored b)) r →
      Fits 76 r ∧
      ((IsNarrow a ∧ IsNarrow b ∨ WideReads) → BoundaryFinalStatementTypes.OperandSearch → ValidSlots slots →
        divisionSuccess slots (divisionRun slots span operation a b (.HalfEven 0#u8))
          a b (.HalfEven 0#u8) r) := by
  intro contract option storage slots span label a b ha hb nz r qr
  have bound := quotient_bound _ _ ((DecimalArithmetic.public_iff _).mp ha)
    ((DecimalArithmetic.public_iff _).mp hb) nz
  have fit : Fits 76 r := by
    obtain ⟨n, near, rfl⟩ := qr
    exact rounded_fits (value (stored a) / value (stored b)) 0 n (by decide)
      (by simpa using bound) near
  refine ⟨fit, fun read search => ?_⟩
  apply ((division contract search slots span label a b (.HalfEven 0#u8)
    (by change (0 : ℕ) ≤ 38; decide) read).2.2 r nz qr option storage).1
  exact ⟨fit, Or.inr (by change |r| * 10 ^ (0 : ℕ) < 10 ^ 76; simpa using magnitude_lt fit)⟩

theorem directed_fits :
  ∀ (q : ℚ) (_bound : |q| ≤ 10 ^ 76 - 1),
    Fits 76 (⌊q⌋ : ℚ) ∧ Fits 76 (⌈q⌉ : ℚ) := by
  intro q bound
  obtain ⟨lo, hi⟩ := abs_le.mp bound
  have fits (z : ℤ) (lower : q - 1 < z) (upper : (z : ℚ) < q + 1) : Fits 76 z := by
    refine of_grid z 0 z (by decide : 0 ≤ 76) (by simp) ?_
    rw [pow_zero, mul_one, abs_lt]
    constructor <;> linarith
  have floorFit := fits ⌊q⌋ (by linarith [Int.lt_floor_add_one q]) (by linarith [Int.floor_le q])
  have ceilFit := fits ⌈q⌉ (by linarith [Int.le_ceil q]) (Int.ceil_lt_add_one q)
  exact ⟨floorFit, ceilFit⟩

theorem public_directed :
  feelite.Feelite.DivisionCorePremises.Contracts →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
  ∀ slots span operation (a b : Number),
    DecimalArithmetic.Public a → DecimalArithmetic.Public b → value (stored b) ≠ 0 →
    let q := value (stored a) / value (stored b)
    let result := fun (kind : DivisionKind) (z : ℤ) =>
      Fits 76 (z : ℚ) ∧
      ((IsNarrow a ∧ IsNarrow b ∨ WideReads) → BoundaryFinalStatementTypes.OperandSearch → ValidSlots slots →
        divisionSuccess slots (divisionRun slots span operation a b kind) a b kind z)
    result .Floor ⌊q⌋ ∧ result .Ceil ⌈q⌉ := by
  intro contract option storage slots span label a b ha hb nz q result
  have bound : |q| ≤ 10 ^ 76 - 1 := quotient_bound _ _ ((DecimalArithmetic.public_iff _).mp ha)
    ((DecimalArithmetic.public_iff _).mp hb) nz
  obtain ⟨floorFit, ceilFit⟩ := directed_fits q bound
  refine ⟨⟨floorFit, fun read search => ?_⟩, ⟨ceilFit, fun read search => ?_⟩⟩
  · exact ((division contract search slots span label a b .Floor trivial read).2.2
      _ nz rfl option storage).1 ⟨floorFit, trivial⟩
  · exact ((division contract search slots span label a b .Ceil trivial read).2.2
      _ nz rfl option storage).1 ⟨ceilFit, trivial⟩

noncomputable def Overflow (slots : WideSlots) (span : Span) (operation : Str) (x y r : ℚ) (kind : DivisionKind) : Prop :=
  Fits 76 x ∧ Fits 76 y ∧ y ≠ 0 ∧ KindValid kind ∧ Quotient kind (x / y) r ∧
    ¬ Fits 76 r ∧ Storable r ∧ ∃ a b : Number, Holds (stored a) x ∧ Holds (stored b) y ∧
      divisionRun slots span operation a b kind =
        (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots))

private theorem overflow :
  ∀ (_contract : feelite.Feelite.DivisionCorePremises.Contracts) (_search : BoundaryFinalStatementTypes.OperandSearch) (_domain : PublicClassificationPremises.Contracts)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (slots : WideSlots) (span : Span) (operation : Str) (x y r : ℚ) (a b : Number)
    (_ha : Holds (stored a) x) (_hb : Holds (stored b) y) (_hx : Fits 76 x) (_hy : Fits 76 y) (_nz : y ≠ 0)
    (kind : DivisionKind) (_valid : KindValid kind) (_qr : Quotient kind (x / y) r)
    (_read : IsNarrow a ∧ IsNarrow b ∨ WideReads) (_bad : ¬ Fits 76 r) (_store : Storable r),
    Overflow slots span operation x y r kind := by
  intro contract search domain storage option slots span label x y r a b ha hb hx hy nz kind
    valid qr read bad store
  refine ⟨hx, hy, nz, valid, qr, bad, store, a, b, ha, hb, ?_⟩
  rw [← ha.1, ← hb.1] at qr
  exact division_rejected contract search option storage slots span label a b kind r valid read
    (by rwa [hb.1]) qr bad

theorem integer_overflow :
  ∀ (_contract : feelite.Feelite.DivisionCorePremises.Contracts) (_search : BoundaryFinalStatementTypes.OperandSearch) (_domain : PublicClassificationPremises.Contracts)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (slots : WideSlots) (span : Span) (operation : Str) (s : U8) (_hs : s.val ≤ 38),
    Overflow slots span operation (10 ^ 38) (10 ^ (-38 : ℤ)) (10 ^ 76) .Exact ∧
    Overflow slots span operation (10 ^ 38) (10 ^ (-38 : ℤ)) (10 ^ 76) (.HalfEven s) ∧
    Overflow slots span operation (10 ^ 38) (10 ^ (-38 : ℤ)) (10 ^ 76) .Floor ∧
    Overflow slots span operation (10 ^ 38) (10 ^ (-38 : ℤ)) (10 ^ 76) .Ceil := by
  intro contract search domain storage option slots span operation s hs
  obtain ⟨a, ha, na⟩ := narrow_unit_at 38 (by decide) false
  obtain ⟨b, hb, nb⟩ := narrow_unit_at (-38) (by decide) false
  have hx : Fits 76 ((10 : ℚ) ^ 38) := ⟨10 ^ 38, 0, by decide, by decide, by norm_num⟩
  have hy : Fits 76 ((10 : ℚ) ^ (-38 : ℤ)) := ⟨1, 38, by decide, by decide, by norm_num⟩
  have machine : Storable ((10 : ℚ) ^ 76) :=
    ⟨1, 76, by decide, by decide, by decide, by norm_num⟩
  have witness := overflow contract search domain storage option slots span operation (10 ^ 38) (10 ^ (-38 : ℤ))
    (10 ^ 76) a b (by simpa using ha) hb hx hy (by norm_num)
  have eq : (10 : ℚ) ^ 38 / 10 ^ (-38 : ℤ) = 10 ^ 76 := by norm_num
  refine ⟨witness (.Exact) trivial ?_ (Or.inl ⟨na, nb⟩) outside.1 machine,
    witness (.HalfEven s) hs ?_ (Or.inl ⟨na, nb⟩) outside.1 machine,
    witness (.Floor) trivial ?_ (Or.inl ⟨na, nb⟩) outside.1 machine,
    witness (.Ceil) trivial ?_ (Or.inl ⟨na, nb⟩) outside.1 machine⟩
  · rw [eq]
    exact ⟨⟨1, 76, by norm_num⟩, rfl⟩
  · rw [eq]
    refine ⟨10 ^ 76 * 10 ^ s.val, Or.inl ?_, ?_⟩
    · norm_num
    · norm_num [mul_div_cancel_right₀ _ (by positivity : (10 : ℚ) ^ s.val ≠ 0)]
  · rw [eq]
    norm_num [BoundarySpec.Quotient]
  · rw [eq]
    norm_num [BoundarySpec.Quotient]

theorem fraction_overflow :
  ∀ (_contract : feelite.Feelite.DivisionCorePremises.Contracts) (_search : BoundaryFinalStatementTypes.OperandSearch) (_domain : PublicClassificationPremises.Contracts)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (slots : WideSlots) (span : Span) (operation : Str),
    Overflow slots span operation (10 ^ (-76 : ℤ)) 10 (10 ^ (-77 : ℤ)) .Exact := by
  intro contract search domain storage option slots span operation
  obtain ⟨a, ha, na⟩ := narrow_unit_at (-76) (by decide) false
  obtain ⟨b, hb, nb⟩ := narrow_unit_at 1 (by decide) false
  refine overflow contract search domain storage option slots span operation _ _ _ a b ha (by simpa using hb)
    endpoints.2.1 ⟨10, 0, by decide, by decide, by norm_num⟩ (by norm_num)
    .Exact trivial ?_ (Or.inl ⟨na, nb⟩) outside.2.1 ⟨1, -77, by decide, by decide, by decide, by norm_num⟩
  exact ⟨⟨1, -77, by norm_num⟩, by norm_num⟩

def RemainderOverflowTarget : Prop :=
  ∀ (_contract : feelite.Feelite.DecimalModuloPremises.Contracts)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (slots : WideSlots) (span : Span) (operation : Str),
    let x : ℚ := 10 ^ (-38 : ℤ)
    let y : ℚ := -(10 ^ 39)
    Fits 76 x ∧ Fits 76 y ∧ ¬ Fits 76 (remainder x y) ∧
      CoefficientFits (remainder x y) ∧ ∃ a b : Number, Holds (stored a) x ∧ Holds (stored b) y ∧
        feelite.eval.builtin_scalar.modulo slots span operation a b =
          (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots))

theorem remainder_overflow : RemainderOverflowTarget := by
  intro contract storage option slots span operation x y
  have floor : ⌊x / y⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num [x, y])
  have eq : remainder x y = ((1 - 10 ^ 77 : ℤ) : ℚ) * 10 ^ (-38 : ℤ) := by
    rw [remainder, floor]
    norm_num [x, y]
  have bad : ¬ Fits 76 (remainder x y) := by
    rw [eq, normalized (by decide : ¬ (10 : ℤ) ∣ 1 - 10 ^ 77) 76]
    exact fun h => (by decide : ¬ (1 - 10 ^ 77 : ℤ).natAbs < 10 ^ 76) h.1
  obtain ⟨a, ha, na⟩ := narrow_unit_at (-38) (by decide) false
  obtain ⟨b, hb, nb⟩ := narrow_unit_at 39 (by decide) true
  have hy : Holds (stored b) y := by simpa [y] using hb
  have hx : Holds (stored a) x := ha
  refine ⟨⟨1, 38, by decide, by decide, by norm_num [x]⟩,
    ⟨-(10 ^ 39), 0, by decide, by decide, by norm_num [y]⟩, bad,
    ⟨10 ^ 77 - 1, by decide, -38, by rw [eq]; norm_num⟩, a, b, hx, hy, ?_⟩
  rw [← hx.1, ← hy.1] at bad
  exact modulo_rejected contract option storage slots span operation a b (Or.inl ⟨na, nb⟩)
    (by rw [hy.1]; norm_num [y]) bad

private theorem positive_at :
  ∀ (_domain : PublicClassificationPremises.Contracts) (c : U64) (e : ℤ)
    (_bounds : -(2 ^ 63 : ℤ) ≤ e ∧ e < 2 ^ 63),
    ∃ n : Number, Holds (stored n) ((c.val : ℚ) * 10 ^ e) := by
  intro domain c e bounds
  let raw : PublicClassificationSpec.FixedExactDecimal :=
    ⟨Array.make 4#usize [c, 0#u64, 0#u64, 0#u64], I64.ofIntCore e bounds, false⟩
  obtain ⟨tag, classified, _⟩ := classifyNumber_holds domain raw.coefficient raw.exponent
  refine ⟨.Wide ⟨⟨raw, tag⟩⟩, ?_, classified⟩
  change PublicClassificationSpec.exactValue c.val raw.exponent.val false = _
  simp [raw, I64.ofInt_val_eq, PublicClassificationSpec.exactValue, BoundaryCommon.scaled]

private theorem narrow_positive_at (c : U64) (e : ℤ)
    (bounds : -(2 ^ 31 : ℤ) ≤ e ∧ e < 2 ^ 31) :
    ∃ n : Number, Holds (stored n) ((c.val : ℚ) * 10 ^ e) ∧ IsNarrow n := by
  classical
  let exponent := I32.ofIntCore e bounds
  let classification : RestatementView.Classification :=
    if PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits c.val e) then .Ok () else .Err .Overflow
  let n : Number := .Narrow ⟨RestatementView.narrowFlags false classification,
    exponent, Array.make 2#usize [c, 0#u64]⟩
  have exponentVal : (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val = e := by
    have small : exponent.val = e := I32.ofInt_val_eq bounds
    have bound : -(2 ^ 63 : Int) ≤ exponent.val ∧ exponent.val < 2 ^ 63 := by
      rw [small]
      omega
    exact (I64.ofInt_val_eq (x := exponent.val) bound).trans small
  have sign : RestatementView.narrowNegative (RestatementView.narrowFlags false classification) =
      false := by
    unfold classification
    split <;> rfl
  have classified : RestatementView.narrowDomain (RestatementView.narrowFlags false classification) =
      classification := by
    unfold classification
    split <;> rfl
  refine ⟨n, ⟨?_, ?_⟩, trivial⟩
  · change PublicClassificationSpec.exactValue c.val (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val
      (RestatementView.narrowNegative (RestatementView.narrowFlags false classification)) = _
    rw [exponentVal, sign, PublicClassificationSpec.exactValue, BoundaryCommon.scaled]
    rfl
  · change PublicClassificationSpec.allowedResult c.val (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val
      (RestatementView.narrowDomain (RestatementView.narrowFlags false classification))
    rw [exponentVal, classified]
    unfold classification
    split <;> assumption

theorem public_exact_overflow :
  ∀ (_contract : feelite.Feelite.DivisionCorePremises.Contracts) (_search : BoundaryFinalStatementTypes.OperandSearch) (_domain : PublicClassificationPremises.Contracts)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (slots : WideSlots) (span : Span) (operation : Str),
    let x : ℚ := 10 ^ (-38 : ℤ)
    let y : ℚ := 2 ^ 39
    Fits 38 x ∧ Fits 38 y ∧ Overflow slots span operation x y (x / y) .Exact := by
  intro contract search domain storage option slots span operation x y
  obtain ⟨a, ha, na⟩ := narrow_unit_at (-38) (by decide) false
  obtain ⟨b, hb, nb⟩ := narrow_positive_at 549755813888#u64 0 (by decide)
  have coeff : (549755813888#u64).val = 2 ^ 39 := rfl
  have holds : Holds (stored b) y := by
    rw [coeff] at hb
    norm_num [y] at hb ⊢
    exact hb
  refine ⟨⟨1, 38, by decide, by decide, by norm_num [x]⟩,
    ⟨2 ^ 39, 0, by decide, by decide, by norm_num [y]⟩,
    overflow contract search domain storage option slots span operation _ _ _ a b ha holds
      ⟨1, 38, by decide, by decide, by norm_num [x]⟩
      ⟨2 ^ 39, 0, by decide, by decide, by norm_num [y]⟩ (by norm_num [y]) .Exact trivial
      ⟨⟨5 ^ 39, -77, by norm_num [x, y]⟩, rfl⟩ (Or.inl ⟨na, nb⟩) ?_
      ⟨5 ^ 39, -77, by decide, by decide, by decide, by norm_num [x, y]⟩⟩
  have eq : x / y = ((5 ^ 39 : ℤ) : ℚ) * 10 ^ (-77 : ℤ) := by norm_num [x, y]
  change ¬ Fits 76 (x / y)
  rw [eq, normalized (by decide : ¬ (10 : ℤ) ∣ 5 ^ 39) 76]
  exact fun h => (by decide : ¬ -(76 : ℤ) ≤ -77) h.2.1

theorem public_rounded_overflow :
  ∀ (contract : feelite.Feelite.DivisionCorePremises.Contracts) (_search : BoundaryFinalStatementTypes.OperandSearch) (domain : PublicClassificationPremises.Contracts)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (slots : WideSlots) (span : Span) (operation : Str),
    let x : ℚ := 8 * 10 ^ 37
    let y : ℚ := 3 * 10 ^ (-38 : ℤ)
    let k : ℤ := (8 * 10 ^ 76 + 1) / 3
    Fits 38 x ∧ Fits 38 y ∧ Overflow slots span operation x y (k / 10) (.HalfEven 1#u8) := by
  intro contract search domain storage option slots span operation x y k
  obtain ⟨a, ha, na⟩ := narrow_positive_at 8#u64 37 (by decide)
  obtain ⟨b, hb, nb⟩ := narrow_positive_at 3#u64 (-38) (by decide)
  have hx : Holds (stored a) x := by
    rw [show (8#u64).val = 8 from rfl] at ha
    norm_num [x] at ha ⊢
    exact ha
  have hy : Holds (stored b) y := by
    rw [show (3#u64).val = 3 from rfl] at hb
    norm_num [y] at hb ⊢
    exact hb
  refine ⟨⟨8 * 10 ^ 37, 0, by decide, by decide, by norm_num [x]⟩,
    ⟨3, 38, by decide, by decide, by norm_num [y]⟩,
    overflow contract search domain storage option slots span operation _ _ _ a b hx hy
      ⟨8 * 10 ^ 37, 0, by decide, by decide, by norm_num [x]⟩
      ⟨3, 38, by decide, by decide, by norm_num [y]⟩ (by norm_num [y])
      (.HalfEven 1#u8) (by change (1 : ℕ) ≤ 38; decide) ?_ (Or.inl ⟨na, nb⟩) ?_
      ⟨k, -1, by decide, by decide, by decide, by norm_num [div_eq_mul_inv]⟩⟩
  · change ∃ n : ℤ, HalfEvenNearest (x / y * 10 ^ (1 : ℕ)) n ∧
      (k : ℚ) / 10 = n / 10 ^ (1 : ℕ)
    exact ⟨k, Or.inl (by norm_num [x, y, k]), by norm_num⟩
  · rw [div_eq_mul_inv, ← zpow_neg_one, normalized (by decide : ¬ (10 : ℤ) ∣ k) 76]
    exact fun h => (by decide : ¬ k.natAbs < 10 ^ 76) h.1

end Feelite.DecimalDivision
#print axioms Feelite.DecimalDivision.division
#print axioms Feelite.DecimalDivision.modulo
#print axioms Feelite.DecimalDivision.grid
#print axioms Feelite.DecimalDivision.public_remainder
#print axioms Feelite.DecimalDivision.public_modulo
#print axioms Feelite.DecimalDivision.quotient_bound
#print axioms Feelite.DecimalDivision.rounded_fits
#print axioms Feelite.DecimalDivision.public_divround_zero
#print axioms Feelite.DecimalDivision.public_directed
#print axioms Feelite.DecimalDivision.integer_overflow
#print axioms Feelite.DecimalDivision.fraction_overflow
#print axioms Feelite.DecimalDivision.remainder_overflow
#print axioms Feelite.DecimalDivision.public_exact_overflow
#print axioms Feelite.DecimalDivision.public_rounded_overflow
