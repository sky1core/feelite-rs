import BinaryArithmetic
import BoundaryDivisionProof
import PowerDiagnostics
import NumberParts

namespace Feelite.BinaryArithmetic

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec
open BoundaryFinalStatementTypes (OperandSearch operand_of_search operand_returns)
open RestatementView (stored WideReads IsNarrow operand coefficientValue)
open feelite.number (WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open private number_search from BoundaryFinalStatementTypes
open private build_operand from NumberParts
open private bind_division message from BoundaryDivisionProof
open BoundaryDivisionProof (value_eq fitsQuotient terminating_iff)
open DecimalStorage (Fits)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open OperatorOperands (token)
open BinaryExtract.eval (operate_binary)
open feelite.eval.numeric (arithmetic)
open PowerDiagnostics (Text overflow range_error numeric)
open private make from PowerDiagnostics
open private unfolded from BoundaryDivisionProof

theorem issue (text : Text) (span : Span) (operation code : Str) (msg : String)
    (h : msg.toByteArray.size ≤ U32.max) :
    feelite.eval.builtin_scalar.issue span operation code (toStr msg h) =
      .ok (numeric span operation code (toStr msg h)) := by
  simp only [feelite.eval.builtin_scalar.issue, make text, Std.bind_ok,
    feelite.diagnostic.Diagnostic.at_operation, feelite.diagnostic.Diagnostic.with_cause,
    core.convert.IntoFrom.into, text.2.1, feelite.eval.failure.semantic_stop,
    feelite.eval.numeric.NUMERIC_CAUSE, numeric]

private theorem quotient_call (slots : WideSlots) (span : Span) (k : DivisionKind) (a b : Number) :
    arithmetic slots span (.Divide k) a b =
      feelite.eval.builtin_scalar.fixed_division slots span (toStr "/") (Array.make 2#usize [a, b]) k := by
  simp only [arithmetic, feelite.eval.numeric.Arithmetic.text, Std.bind_ok]

private theorem operand_zero (search : OperandSearch) (b : Number) (zero : RestatementView.value (stored b).1 = 0) :
    ∃ y, operand (stored b).1 = .ok y ∧ y.is_zero = .ok true := by
  let d := (stored b).1
  let words := d.coefficient.to_slice
  have width : words.val.length ≤ 4 := by simp [words, d.coefficient.property]
  have integer : feelite.feelite_decnum.payload.integer_words words =
      Std.bind (NumberMagnitude.extractedRPosition ⟨words, 0⟩)
        (fun (o, _) => match o with | none => .ok 0#usize | some i => i + 1#usize) := by
    unfold feelite.feelite_decnum.payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok]
    congr 1
    funext ⟨o, _⟩
    cases o <;> rfl
  obtain ⟨y, run, _, _, _, _, empty⟩ :=
    build_operand (number_search search) words d.exponent d.negative width _ integer
  have coefficient : coefficientValue d = 0 := by
    by_contra h
    have nonzero : (coefficientValue d : ℚ) ≠ 0 := by exact_mod_cast h
    have scale : (10 : ℚ) ^ d.exponent.val ≠ 0 := zpow_ne_zero _ (by decide)
    have sign : (if d.negative then (-1 : ℚ) else 1) ≠ 0 := by
      split <;> norm_num
    exact (mul_ne_zero (mul_ne_zero sign nonzero) scale) zero
  have wordZero : NumberCompareTarget.coefficientValue words.val = 0 := by
    unfold words
    rw [Array.val_to_slice]
    exact coefficient
  refine ⟨y, ?_, ?_⟩
  · unfold operand ExactDecimalRef.from_wide ExactDecimalRef.from_words
    simp only [Std.lift, Std.bind_ok]
    exact run
  · unfold ExactDecimalRef.is_zero core.slice.Slice.is_empty
    rw [Slice.length, empty.mpr wordZero]
    rfl

theorem fixed_zero (text : Text) (search : OperandSearch) (opName : Str)
    (kind : DivisionKind) (slots : WideSlots) (span : Span) (a b : Number)
    (zero : value (stored b) = 0) (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) :
    feelite.eval.builtin_scalar.fixed_division slots span opName (Array.make 2#usize [a, b]) kind =
      .ok (.Err (numeric span opName (toStr "DIVISION_BY_ZERO")
        (toStr "a zero divisor has no quotient")), slots) := by
  have aRead := operand_of_search search a (fun wide => reads.resolve_right (wide ·.1))
  have bRead := operand_of_search search b (fun wide => reads.resolve_right (wide ·.2))
  obtain ⟨x, hx⟩ := operand_returns search (stored a).1
  have bZero : RestatementView.value (stored b).1 = 0 :=
    (BoundaryFinalStatementTypes.storage_value_eq _).trans zero
  obtain ⟨y, hy, isZero⟩ := operand_zero search b bZero
  simp only [unfolded, aRead, bRead, hx, hy, Std.bind_ok,
    feelite.feelite_decnum.fixed_division.wide.divide_fixed, isZero, ite_true,
    failedWithSlots, feelite.eval.builtin_scalar.zero_divisor, issue text]

theorem fixed_nonterminating (text : Text) (division : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : OperandSearch) (opName : Str) (slots : WideSlots) (span : Span) (a b : Number)
    (nz : value (stored b) ≠ 0) (infinite : ¬ Terminating (value (stored a) / value (stored b)))
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) :
    feelite.eval.builtin_scalar.fixed_division slots span opName (Array.make 2#usize [a, b]) .Exact =
      .ok (.Err (numeric span opName (toStr "INVALID_NUMBER")
        (toStr "the numeric operation has no valid decimal result")), slots) := by
  open feelite.Feelite in
  obtain ⟨result, ran, _, small⟩ := DivisionProof.checked_all division (stored a).1 (stored b).1 .Exact trivial
  have allowed := small (by simp [feelite.Feelite.DivisionProof.outsideRoundingRange])
  have notFinite : ¬ feelite.Feelite.DivisionSpec.FiniteDecimal
      (feelite.Feelite.DivisionSpec.exactValue (stored a).1 /
       feelite.Feelite.DivisionSpec.exactValue (stored b).1) := by
    rw [value_eq, value_eq, terminating_iff]
    exact infinite
  have err : result = .Err .NonTerminating := by
    rcases result with (n | (_ | _ | _))
    · cases n <;> exact False.elim (notFinite allowed.2.1)
    all_goals
      first
      | rfl
      | exact False.elim (nz ((value_eq (stored b).1).symm.trans allowed))
      | exact False.elim (notFinite allowed.2.1)
  have computed :
      (do
        let x ← feelite.number.Number.exact_operand_ref a
        let y ← feelite.number.Number.exact_operand_ref b
        feelite.feelite_decnum.fixed_division.wide.divide_fixed x y .Exact) =
        .ok (.Err .NonTerminating) := by
    rw [operand_of_search search a (fun wide => reads.resolve_right (wide ·.1)),
        operand_of_search search b (fun wide => reads.resolve_right (wide ·.2))]
    exact ran.trans (congrArg Result.ok err)
  rw [unfolded, bind_division computed]
  simp only [failedWithSlots, message, issue text, Std.bind_ok]

theorem division_by_zero (search : OperandSearch) (text : Text) (s : Evaluation) (span : Span)
    (a b : Number) (zero : value (stored b) = 0) (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) :
    operate_binary s span .Divide (.Number a) (.Number b) =
      .ok (.Err (numeric span (toStr "/") (toStr "DIVISION_BY_ZERO")
        (toStr "a zero divisor has no quotient")), s) := by
  change operate_binary s span (token (.Divide (kind s))) (.Number a) (.Number b) = _
  rw [numbers s span (.Divide (kind s)) a b rfl, quotient_call,
    fixed_zero text search _ _ _ _ _ _ zero reads]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

theorem nonterminating (search : OperandSearch) (text : Text)
    (division : feelite.Feelite.DivisionCorePremises.Contracts)
    (s : Evaluation) (span : Span) (a b : Number) (exactMode : kind s = .Exact)
    (nz : value (stored b) ≠ 0) (infinite : ¬ Terminating (value (stored a) / value (stored b)))
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) :
    operate_binary s span .Divide (.Number a) (.Number b) =
      .ok (.Err (numeric span (toStr "/") (toStr "INVALID_NUMBER")
        (toStr "the numeric operation has no valid decimal result")), s) := by
  change operate_binary s span (token (.Divide .Exact)) (.Number a) (.Number b) = _
  rw [numbers s span (.Divide .Exact) a b exactMode.symm, quotient_call,
    fixed_nonterminating text division search _ _ _ _ _ nz infinite reads]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

open private scale_iff from BoundaryDivisionProof

private noncomputable def quotientKernel (kind : DivisionKind) (a b : Number) :
    Result feelite.Feelite.DivisionSpec.RawDivisionResult := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_division.wide.divide_fixed left right kind

theorem stored_quotient (text : Text) (division : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : OperandSearch) (storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (s : Evaluation) (span : Span) (a b : Number)
    (scale : s.automatic_scale.val ≤ 38) (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b)
    (nz : value (stored b) ≠ 0) (r : ℚ)
    (required : Quotient (kind s) (value (stored a) / value (stored b)) r) :
    let run := operate_binary s span .Divide (.Number a) (.Number b)
    let fits := fitsQuotient (kind s) (value (stored a) / value (stored b)) r
    (fits → ∃ d, quotientKernel (kind s) a b = .ok (.Ok d) ∧
      (RestatementView.ValidSlots s.wide_slots →
        (¬ RestatementView.SelectsNarrow (RestatementView.toFixed d) → RestatementView.StoreValue) →
        RestatementView.Run (NumberStorageSpec.StorageReturnsAt s.wide_slots d) run
          (fun (out, t) => RestatementView.ValidSlots t.wide_slots ∧
            { t with wide_slots := s.wide_slots } = s ∧
            ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) r))) ∧
    (¬ fits → run = .ok (.Err (overflow span (toStr "/")), s)) := by
  let input := BoundaryResults.divisionInput a b (kind s)
  let fixed := feelite.eval.builtin_scalar.fixed_division s.wide_slots span (toStr "/")
    (Array.make 2#usize [a, b]) (kind s)
  have selected := BoundaryDivisionProof.holds division search storage s.wide_slots span (toStr "/")
    a b (kind s) (valid s scale) reads.symm
  dsimp only
  simp only [← show token (.Divide (kind s)) = .Divide from rfl, numbers s span (.Divide (kind s)) a b rfl,
    quotient_call]
  constructor
  · intro fit
    let f := (stored a).1
    let g := (stored b).1
    have dom : feelite.Feelite.DivisionSpec.InDomain (kind s) := by
      cases mode : kind s <;> simp only [feelite.Feelite.DivisionSpec.InDomain]
      simpa only [mode, KindValid] using valid s scale
    obtain ⟨raw, computed, checked⟩ := feelite.Feelite.DivisionProof.checked_all division f g (kind s) dom
    have within := ((scale_iff required).mp fit).2
    have sameInput : feelite.Feelite.DivisionSpec.exactValue f / feelite.Feelite.DivisionSpec.exactValue g =
        value (stored a) / value (stored b) := congrArg₂ (· / ·) (value_eq f) (value_eq g)
    have allowed := checked.2 (by rwa [sameInput])
    have quotient := (BoundaryDivisionProof.quotient_iff _ _ _).mp required
    rw [← sameInput] at quotient
    have wideValue : ∃ d, raw = .Ok d ∧ RestatementView.value (RestatementView.toFixed d) = r := by
      cases raw with
      | Ok d =>
        have same := allowed.2.2.trans quotient.2.symm
        exact ⟨d, rfl, (BoundaryFinalStatementTypes.storage_value_eq _).trans
          ((value_eq _).symm.trans same)⟩
      | Err e =>
        cases e with
        | ZeroDivisor => exact False.elim (nz ((value_eq g).symm.trans allowed))
        | NonTerminating =>
          have no := allowed.2
          have finite := quotient.1
          cases mode : kind s with
          | Exact =>
            rw [mode] at no finite
            exact False.elim (no finite)
          | Floor | Ceil | HalfEven _ =>
            rw [mode] at no
            exact False.elim no
        | Unrepresentable =>
          have impossible := allowed.2.2
          rw [← quotient.2] at impossible
          exact False.elim (impossible ((BoundaryDivisionProof.storable_iff _).2 (DecimalStorage.capacity fit.1)))
    obtain ⟨d, rfl, dValue⟩ := wideValue
    have rawRun : quotientKernel (kind s) a b = .ok (.Ok d) := by
      unfold quotientKernel
      rw [operand_of_search search a (fun wide => reads.resolve_right (wide ·.1)),
          operand_of_search search b (fun wide => reads.resolve_right (wide ·.2))]
      exact computed
    have produced : input = .ok (some d) := by
      unfold input BoundaryResults.divisionInput
      rw [bind_division rawRun]
    refine ⟨d, rawRun, ?_⟩
    intro validSlots content
    have observation := selected.2.2.1 r nz required fit validSlots (by
      intro other run
      change input = .ok (some other) at run
      have same := Option.some.inj (Result.ok_injective (produced.symm.trans run))
      subst other
      exact content)
    have returns : NumberStorageSpec.StorageReturnsAt s.wide_slots d →
        BoundaryResults.StorageReturnCondition s.wide_slots input := by
      intro returned other run
      have same := Option.some.inj (Result.ok_injective (produced.symm.trans run))
      subst other
      dsimp only
      intro c hc
      by_cases narrow : RestatementView.SelectsNarrow (RestatementView.toFixed d)
      · exact Or.inl narrow
      · right
        refine (returned.resolve_left narrow) ⟨RestatementView.toFixed d, c⟩ ?_
        have fitFixed : Fits 76 (RestatementView.value (RestatementView.toFixed d)) := by
          rw [dValue]
          exact fit.1
        have valEq : DecimalStoredNumber.rational (RestatementView.toFixed d) =
            RestatementView.value (RestatementView.toFixed d) :=
          (BoundaryCommon.valueOf_eq _).symm.trans (BoundaryFinalStatementTypes.storage_value_eq _).symm
        let contracts := storage.1 (RestatementView.toFixed d)
        have exponent := contracts.exponent fitFixed
        obtain ⟨tag, _, htag, store, _⟩ := DecimalStoredNumber.storage_selected
          (RestatementView.toFixed d) ⟨contracts.classification, fun _ => exponent,
            contracts.branch, contracts.fromResidual⟩
        obtain ⟨built, placed, fields, select⟩ := store (valEq.symm ▸ fitFixed)
        have tagEq := Result.ok_injective (htag.symm.trans hc)
        subst c
        cases built with
        | Narrow v =>
          exfalso
          obtain ⟨chosen, chosenRun, _, _, isNarrow⟩ := NumberStorageProof.selected exponent _ tag
          exact narrow (isNarrow.mpr ⟨v, Result.ok_injective (chosenRun.symm.trans select)⟩)
        | Wide v =>
          have fieldsEq : v = ⟨RestatementView.toFixed d, tag⟩ := by
            cases v
            cases fields
            rfl
          subst v
          exact (DecimalStoredNumber.stored_exact_eq d contracts.classification).trans placed
    have continued := NumberStorageProof.run_map
      (m := fixed) (returns := NumberStorageSpec.StorageReturnsAt s.wide_slots d)
      ⟨observation.1, fun h => observation.2 (returns h)⟩
      (f := fun (out, slots) =>
        (((match out with | .Ok n => .Ok (.Number n) | .Err e => .Err e), { s with wide_slots := slots }) :
          BoundarySpec.Outcome Value × Evaluation))
      (out := fun (out, t) => RestatementView.ValidSlots t.wide_slots ∧
        { t with wide_slots := s.wide_slots } = s ∧ ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) r)
      (by rintro ⟨out, slots⟩ ⟨n, rfl, valid, holds⟩
          exact ⟨valid, by cases s; rfl, n, rfl, holds⟩)
    exact continued
  · intro outside
    have failed := selected.2.2.2 r nz required outside
    rw [failed]
    simp only [failedWithSlots, range_error text, Std.bind_ok, Std.uncurry_apply_pair]

end Feelite.BinaryArithmetic
