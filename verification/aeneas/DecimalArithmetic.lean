import BoundaryArithmeticProof
import DecimalStorageChecks
import DecimalClassification

namespace Feelite.DecimalArithmetic

open Aeneas Aeneas.Std BoundarySpec DecimalStorage
open RestatementView (ValidSlots stored StoreValue WideReads IsNarrow SelectsNarrow toFixed)
open feelite.number (WideSlots)
open feelite.Feelite
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open feelite.eval.numeric (fixed_stored_operation range_overflow)

def Successful (run : SlotOutcome Number) (q : ℚ) : Prop :=
  ∃ n next, run = .ok (.Ok n, next) ∧ (Holds (stored n) q ∧ Canonical (stored n).1)

abbrev ArithmeticRun := WideSlots → Span → Str → Operation → Number → Number → SlotOutcome Number

noncomputable def arithmeticKernel (op : Operation) (a b : Number) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic op left right

def ArithmeticContent (op : Operation) (a b : Number) : Prop :=
  ∀ d, arithmeticKernel op a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → StoreValue

def ArithmeticReadsOutput (op : Operation) (a b : Number) : Prop :=
  ∀ d, arithmeticKernel op a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → WideReads

def ArithmeticReturns (slots : WideSlots) (op : Operation) (a b : Number) : Prop :=
  ∀ d, arithmeticKernel op a b = .ok (.Ok d) →
    NumberStorageSpec.StorageReturnsAt slots d

def Public (a : Number) : Prop :=
  PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits (PublicClassificationSpec.coefficientValue (stored a).1.coefficient)
    (stored a).1.exponent.val)

theorem public_iff (a : Number) : Public a ↔ Fits 38 (value (stored a)) := by
  rw [value, BoundaryCommon.valueOf_eq]
  exact DecimalClassification.public_iff _ _ _

theorem classification (n : Number) (h : Classified (stored n)) :
    (stored n).2 = .Ok () ↔ Fits 38 (value (stored n)) := by
  rw [value, BoundaryCommon.valueOf_eq]
  exact DecimalClassification.classification _ _ _ _ h

private theorem distinct (slots : WideSlots) (n : Number) (next : WideSlots) (f : Result Failure) :
    (.ok (.Ok n, next) : SlotOutcome Number) ≠ failedWithSlots slots f := by
  intro eq
  obtain ⟨err, _, result⟩ := NumberStorageProof.bind_returned eq.symm
  cases Result.ok_injective result

private theorem arithmeticInput_eq (op : Operation) (a b : Number) (d : ExactDecimal) :
    BoundaryResults.arithmeticInput op a b = .ok (some d) ↔ arithmeticKernel op a b = .ok (.Ok d) := by
  let optionOf : ExactDecimalArithmeticSpec.RawResult → Result (Option ExactDecimal) := fun
    | .Ok d => .ok (some d)
    | .Err _ => .ok none
  have eq : BoundaryResults.arithmeticInput op a b = Std.bind (arithmeticKernel op a b) optionOf := by
    unfold BoundaryResults.arithmeticInput arithmeticKernel
    simp only [bind_tc_eq, Std.bind_assoc, optionOf]
    rfl
  rw [eq]
  refine ⟨?_, fun h => by rw [h, Std.bind_ok]⟩
  intro h
  obtain ⟨r, run, mapped⟩ := NumberStorageProof.bind_returned h
  cases r with
  | Err _ => cases Result.ok_injective mapped
  | Ok other =>
    have same := Option.some.inj (Result.ok_injective mapped)
    exact same ▸ run

private theorem kernel_value (arithmetic : ExactDecimalArithmeticPremises.Contracts)
    (search : BoundaryFinalStatementTypes.OperandSearch) (op : Operation) (a b : Number)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) (d : ExactDecimal)
    (run : arithmeticKernel op a b = .ok (.Ok d)) :
    RestatementView.value (toFixed d) = combined op (value (stored a)) (value (stored b)) := by
  have lhs := BoundaryFinalStatementTypes.operand_of_search search a
    (fun wide => reads.resolve_right (fun narrow => wide narrow.1))
  have rhs := BoundaryFinalStatementTypes.operand_of_search search b
    (fun wide => reads.resolve_right (fun narrow => wide narrow.2))
  obtain ⟨x, hx⟩ := BoundaryFinalStatementTypes.operand_returns search (stored a).1
  obtain ⟨y, hy⟩ := BoundaryFinalStatementTypes.operand_returns search (stored b).1
  obtain ⟨r, execution, checked⟩ := ExactDecimalArithmeticProof.canonical_holds arithmetic op (stored a).1 (stored b).1
  unfold arithmeticKernel at run
  rw [lhs, rhs] at run
  simp only [bind_tc_eq, hx, hy, Std.bind_ok] at run
  have hx' : ExactDecimalArithmeticSpec.operand (stored a).1 = .ok x := hx
  have hy' : ExactDecimalArithmeticSpec.operand (stored b).1 = .ok y := hy
  change ExactDecimalArithmeticSpec.withOperands feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic
    op (stored a).1 (stored b).1 = .ok r at execution
  simp only [ExactDecimalArithmeticSpec.withOperands, hx', hy', Std.bind_ok] at execution
  have same := Result.ok_injective (execution.symm.trans run)
  subst r
  have correct : ExactDecimalArithmeticPremises.Correct (ExactDecimalArithmeticSpec.requiredValue op (stored a).1 (stored b).1)
      (RestatementView.resultView (.Ok d)) := by cases d <;> exact checked
  rw [BoundaryFinalStatementTypes.storage_value_eq, ← BoundaryArithmeticProof.value_eq]
  exact correct.1.trans (BoundaryArithmeticProof.combined_eq op (stored a).1 (stored b).1)

theorem success_iff :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ExactDecimalArithmeticPremises.Contracts →
  BoundaryFinalStatementTypes.OperandSearch →
  ∀ slots span label op a b,
    let q := combined op (value (stored a)) (value (stored b))
    let result := Successful (fixed_stored_operation slots span label op a b) q
    (result → (WideReads ∨ IsNarrow a ∧ IsNarrow b) → Fits 76 q) ∧
    (Fits 76 q → ValidSlots slots → (WideReads ∨ IsNarrow a ∧ IsNarrow b) → ArithmeticContent op a b →
      (ArithmeticReturns slots op a b → result) ∧
      ∀ out next, fixed_stored_operation slots span label op a b = .ok (out, next) →
        ValidSlots next) := by
  intro library arithmetic search slots span label op a b
  have boundary := BoundaryArithmeticProof.holds arithmetic search library slots span label op a b
  constructor
  · rintro ⟨n, next, run, _⟩ reads
    by_contra outside
    exact distinct slots n next _ (run.symm.trans ((boundary reads.symm).2 outside))
  · intro fit valid reads content
    have selected := (boundary reads.symm).1 fit valid
      (fun d h => content d ((arithmeticInput_eq op a b d).mp h))
    refine ⟨?_, ?_⟩
    · intro returns
      obtain ⟨⟨result, next⟩, run⟩ := selected.2 (by
        intro d hd
        dsimp only
        intro c hc
        have raw := (arithmeticInput_eq op a b d).mp hd
        rcases returns d raw with narrow | returnsWide
        · exact Or.inl narrow
        · by_cases narrow : SelectsNarrow (toFixed d)
          · exact Or.inl narrow
          · right
            have fitFixed : Fits 76 (RestatementView.value (toFixed d)) := by
              rwa [kernel_value arithmetic search op a b reads d raw]
            have valueEq : DecimalStoredNumber.rational (toFixed d) = RestatementView.value (toFixed d) :=
              (BoundaryCommon.valueOf_eq _).symm.trans
                (BoundaryFinalStatementTypes.storage_value_eq _).symm
            let contracts := library.1 (toFixed d)
            have exponent := contracts.exponent fitFixed
            obtain ⟨tag, _, htag, store, _⟩ := DecimalStoredNumber.storage_selected
              (toFixed d) ⟨contracts.classification, fun _ => exponent, contracts.branch, contracts.fromResidual⟩
            obtain ⟨value, placed, fields, select⟩ := store (valueEq.symm ▸ fitFixed)
            have same := Result.ok_injective (htag.symm.trans hc)
            subst c
            cases value with
            | Narrow v =>
              exfalso
              obtain ⟨chosen, chosenRun, _, _, isNarrow⟩ :=
                NumberStorageProof.selected exponent (toFixed d) tag
              have same := Result.ok_injective (chosenRun.symm.trans select)
              exact narrow (isNarrow.mpr ⟨v, same⟩)
            | Wide v =>
              have hv : v = ⟨toFixed d, tag⟩ := by
                cases v
                cases fields
                rfl
              subst v
              exact returnsWide _ ((DecimalStoredNumber.stored_exact_eq d contracts.classification).trans placed))
      obtain ⟨n, rfl, _, observed⟩ := selected.1 _ run
      exact ⟨n, next, run, observed⟩
    · intro out next run
      obtain ⟨_, _, valid, _⟩ := selected.1 (out, next) run
      exact valid

theorem success_iff_for {f input} (target : BoundaryResults.ArithmeticExecutionTarget (Fits 76) f input)
    (slots : WideSlots) (span : Span) (label : Str) (op : Operation) (a b : Number) :
    let q := combined op (value (stored a)) (value (stored b))
    let run := f slots span label op a b
    let result := Successful run q
    (result → (WideReads ∨ IsNarrow a ∧ IsNarrow b) → Fits 76 q) ∧
    (Fits 76 q → ValidSlots slots → (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
      BoundaryResults.StorageContent (input op a b) →
      (BoundaryResults.StorageReturnCondition slots (input op a b) → result) ∧
      ∀ out next, run = .ok (out, next) → ValidSlots next) := by
  dsimp only
  constructor
  · rintro ⟨n, next, run, _⟩ reads
    by_contra outside
    exact distinct slots n next _ (run.symm.trans ((target slots span label op a b reads.symm).2 outside))
  · intro fit valid reads content
    obtain ⟨observe, produce⟩ := (target slots span label op a b reads.symm).1 fit valid content
    refine ⟨?_, ?_⟩
    · intro returns
      obtain ⟨⟨result, next⟩, run⟩ := produce returns
      obtain ⟨n, rfl, _, observed⟩ := observe _ run
      exact ⟨n, next, run, observed⟩
    · intro out next run
      obtain ⟨_, _, valid, _⟩ := observe (out, next) run
      exact valid

theorem correct :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ExactDecimalArithmeticPremises.Contracts →
  BoundaryFinalStatementTypes.OperandSearch →
  ∀ slots span label op a b,
    BoundaryResults.arithmeticExecution (Fits 76) (BoundaryResults.arithmeticInput op a b)
      (fixed_stored_operation slots span label op a b) slots span label op a b :=
  fun library arithmetic search => BoundaryArithmeticProof.holds arithmetic search library

def PublicArithmetic : Prop :=
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ExactDecimalArithmeticPremises.Contracts →
  BoundaryFinalStatementTypes.OperandSearch →
  ∀ slots span label op a b, Public a → Public b →
    let q := combined op (value (stored a)) (value (stored b))
    Fits 76 q ∧ ((IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      BoundaryResults.SuccessfulExecution slots (BoundaryResults.arithmeticInput op a b)
        (fixed_stored_operation slots span label op a b)
        (fun n => HoldsCanonical n q Canonical))

theorem public_arithmetic : PublicArithmetic := by
  intro library arithmetic search slots span label op a b ha hb
  have x := (public_iff a).mp ha
  have y := (public_iff b).mp hb
  have fit : Fits 76 (combined op (value (stored a)) (value (stored b))) := by
    cases op with
    | Add => exact add x y
    | Subtract => exact sub x y
    | Multiply => exact mul x y
  exact ⟨fit, fun reads => (correct library arithmetic search slots span label op a b reads).1 fit⟩

private theorem narrow_unit_at (e : ℤ)
    (bounds : -(2 ^ 31 : ℤ) ≤ e ∧ e < 2 ^ 31) (negative : Bool) :
    ∃ n : Number, Holds (stored n) (if negative then -(10 ^ e) else 10 ^ e) ∧ IsNarrow n := by
  classical
  let exponent := I32.ofIntCore e bounds
  let classification : RestatementView.Classification :=
    if PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits 1 e) then .Ok () else .Err .Overflow
  let n : Number := .Narrow ⟨RestatementView.narrowFlags negative classification,
    exponent, Array.make 2#usize [1#u64, 0#u64]⟩
  have exponentVal : (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val = e := by
    have small : exponent.val = e := I32.ofInt_val_eq bounds
    have bound : -(2 ^ 63 : Int) ≤ exponent.val ∧ exponent.val < 2 ^ 63 := by
      rw [small]
      omega
    exact (I64.ofInt_val_eq (x := exponent.val) bound).trans small
  have sign : RestatementView.narrowNegative (RestatementView.narrowFlags negative classification) =
      negative := by
    unfold classification
    split <;> cases negative <;> rfl
  have classified : RestatementView.narrowDomain (RestatementView.narrowFlags negative classification) =
      classification := by
    unfold classification
    split <;> cases negative <;> rfl
  refine ⟨n, ⟨?_, ?_⟩, trivial⟩
  · change PublicClassificationSpec.exactValue 1 (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val
      (RestatementView.narrowNegative (RestatementView.narrowFlags negative classification)) = _
    rw [exponentVal, sign, PublicClassificationSpec.exactValue, BoundaryCommon.scaled]
    cases negative <;> simp
  · change PublicClassificationSpec.allowedResult 1 (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val
      (RestatementView.narrowDomain (RestatementView.narrowFlags negative classification))
    rw [exponentVal, classified]
    unfold classification
    split <;> assumption

private theorem unit_at (_domain : PublicClassificationPremises.Contracts) (e : ℤ)
    (bounds : -(2 ^ 63 : ℤ) ≤ e ∧ e < 2 ^ 63) (negative : Bool) :
    ∃ n : Number, Holds (stored n) (if negative then -(10 ^ e) else 10 ^ e) := by
  classical
  by_cases narrow : -(2 ^ 31 : ℤ) ≤ e ∧ e < 2 ^ 31
  · obtain ⟨n, h, _⟩ := narrow_unit_at e narrow negative
    exact ⟨n, h⟩
  · let raw : PublicClassificationSpec.FixedExactDecimal :=
      ⟨Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64], I64.ofIntCore e bounds, negative⟩
    let classification : RestatementView.Classification :=
      if PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits 1 e) then .Ok () else .Err .Overflow
    have exponent : raw.exponent.val = e := I64.ofInt_val_eq bounds
    have wide : ¬ SelectsNarrow raw := fun selected => narrow (exponent ▸ selected.2.2)
    have observes : stored (RestatementView.encode (raw, classification)) = (raw, classification) := by
      simp only [RestatementView.encode, ite_eq_right wide, stored]
    refine ⟨RestatementView.encode (raw, classification), ?_⟩
    rw [observes]
    constructor
    · change PublicClassificationSpec.exactValue 1 raw.exponent.val negative = _
      rw [exponent, PublicClassificationSpec.exactValue, BoundaryCommon.scaled]
      cases negative <;> simp
    · change PublicClassificationSpec.allowedResult 1 raw.exponent.val classification
      rw [exponent]
      unfold classification
      split <;> assumption

def Overflow (slots : WideSlots) (span : Span) (label : Str) (op : Operation) (x y : ℚ) : Prop :=
  Fits 76 x ∧ Fits 76 y ∧ ¬ Fits 76 (combined op x y) ∧
  Storable (combined op x y) ∧ ∃ a b : Number, Holds (stored a) x ∧ Holds (stored b) y ∧
    fixed_stored_operation slots span label op a b = failedWithSlots slots (range_overflow span label)

theorem overflows :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ExactDecimalArithmeticPremises.Contracts →
  BoundaryFinalStatementTypes.OperandSearch →
  ∀ slots span label,
    Overflow slots span label .Multiply (10 ^ 38) (10 ^ 38) ∧
    Overflow slots span label .Multiply (10 ^ (-76 : ℤ)) (10 ^ (-1 : ℤ)) ∧
    Overflow slots span label .Add (10 ^ 38) (10 ^ (-38 : ℤ)) ∧
    Overflow slots span label .Subtract (10 ^ 38) (-(10 ^ (-38 : ℤ))) := by
  intro library arithmetic search slots span label
  have witness {x y : ℚ} (op : Operation) {a b : Number} (hx : Fits 76 x) (hy : Fits 76 y)
      (ha : Holds (stored a) x) (hb : Holds (stored b) y) (na : IsNarrow a) (nb : IsNarrow b)
      (bad : ¬ Fits 76 (combined op x y)) (machine : Storable (combined op x y)) :
      Overflow slots span label op x y := by
    refine ⟨hx, hy, bad, machine, a, b, ha, hb, ?_⟩
    rw [← ha.1, ← hb.1] at bad
    exact (correct library arithmetic search slots span label op a b (.inl ⟨na, nb⟩)).2 bad
  have x : Fits 76 ((10 : ℚ) ^ 38) :=
    ⟨10 ^ 38, 0, by decide, by decide, by norm_num⟩
  have y : Fits 76 ((10 : ℚ) ^ (-1 : ℤ)) := ⟨1, 1, by decide, by decide, by simp⟩
  have t : Fits 76 ((10 : ℚ) ^ (-38 : ℤ)) := ⟨1, 38, by decide, by decide, by norm_num⟩
  obtain ⟨a, ha, na⟩ := narrow_unit_at 38 (by decide) false
  obtain ⟨b, hb, nb⟩ := narrow_unit_at (-76) (by decide) false
  obtain ⟨c, hc, nc⟩ := narrow_unit_at (-1) (by decide) false
  obtain ⟨d, hd, nd⟩ := narrow_unit_at (-38) (by decide) false
  obtain ⟨e, he, ne⟩ := narrow_unit_at (-38) (by decide) true
  have first : Holds (stored a) (10 ^ 38) := by simpa using ha
  have machine : Storable ((10 : ℚ) ^ 38 + 10 ^ (-38 : ℤ)) :=
    ⟨10 ^ 76 + 1, -38, by decide, by decide, by decide, by norm_num⟩
  refine ⟨witness .Multiply x x first first na na ?_ ?_,
    witness .Multiply endpoints.2.1 y hb hc nb nc ?_ ?_,
    witness .Add x t first hd na nd outside.2.2 machine,
    witness .Subtract x (neg t) first he na ne ?_ ?_⟩
  · rw [combined, ← pow_add]
    exact outside.1
  · exact ⟨1, 76, by decide, by decide, by decide, by norm_num [combined]⟩
  · rw [combined, ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
    exact outside.2.1
  · exact ⟨1, -77, by decide, by decide, by decide, by norm_num [combined]⟩
  · rw [combined, sub_neg_eq_add]
    exact outside.2.2
  · rw [combined, sub_neg_eq_add]
    exact machine

#print axioms public_iff
#print axioms classification
#print axioms public_arithmetic
#print axioms correct
#print axioms success_iff
#print axioms overflows

end Feelite.DecimalArithmetic
