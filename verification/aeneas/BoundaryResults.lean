import BoundarySpec
import DecimalStorage

namespace Feelite.BoundaryResults

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored ValidSlots IsNarrow WideReads SelectsNarrow StoreValue
  StoreReturnsAt StoreReturns Run toFixed)
open feelite.number (WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal ExactDecimalRef)

def arithmetic (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (operation : Str)
    (op : Operation) (a b : Number) : Prop :=
  let q := combined op (value (stored a)) (value (stored b))
  (Fits 76 q → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ HoldsCanonical n q Canonical) ∧
  (¬ Fits 76 q → run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def CheckedArithmetic
    (f : WideSlots → Span → Str → Operation → Number → Number → SlotOutcome Number) : Prop :=
  ∀ slots span operation op a b, ValidSlots slots → arithmetic (f slots span operation op a b) slots span operation op a b

def division (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (operation : Str)
    (a b : Number) (kind : DivisionKind) : Prop :=
  let y := value (stored b)
  let q := value (stored a) / y
  (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
  (y ≠ 0 → kind = .Exact → ¬ Terminating q → NoFiniteQuotientWithSlots run slots span operation) ∧
  (∀ r, y ≠ 0 → Quotient kind q r → Fits 76 r → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) r) ∧
  (∀ r, y ≠ 0 → Quotient kind q r → ¬ Fits 76 r →
    run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def CheckedDivision
    (f : WideSlots → Span → Str → Array Number 2#usize → DivisionKind → SlotOutcome Number) : Prop :=
  ∀ slots span operation a b kind, ValidSlots slots → KindValid kind →
    division (f slots span operation (Array.make 2#usize [a, b]) kind) slots span operation a b kind

def CheckedModulo (f : WideSlots → Span → Str → Number → Number → SlotOutcome Number) : Prop :=
  ∀ slots span operation a b, ValidSlots slots →
    let y := value (stored b)
    let r := remainder (value (stored a)) y
    let run := f slots span operation a b
    (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
    (y ≠ 0 → Fits 76 r → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) r) ∧
    (y ≠ 0 → ¬ Fits 76 r →
      run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def CheckedRound
    (f : WideSlots → Span → Str → RoundingMode → Number → I64 → SlotOutcome Number) : Prop :=
  ∀ slots span operation mode input target, ValidSlots slots → -6176 ≤ target.val → target.val ≤ 6111 →
    let run := f slots span operation mode input target
    ∃ q, RoundsTo mode ((10 : ℚ) ^ target.val) (value (stored input)) q ∧
      (Fits 76 q → ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ Holds (stored n) q) ∧
      (¬ Fits 76 q → run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def CheckedOperator
    (f : WideSlots → Span → feelite.eval.numeric.Arithmetic → Number → Number → SlotOutcome Number) :
    Prop :=
  ∀ slots span a b, ValidSlots slots →
    arithmetic (f slots span .Plus a b) slots span (toStr "+") .Add a b ∧
    arithmetic (f slots span .Minus a b) slots span (toStr "-") .Subtract a b ∧
    arithmetic (f slots span .Multiply a b) slots span (toStr "*") .Multiply a b ∧
    ∀ kind, KindValid kind → division (f slots span (.Divide kind) a b) slots span (toStr "/") a b kind

noncomputable def arithmeticInput (op : Operation) (a b : Number) :
    Result (Option ExactDecimal) := do
  let x ← feelite.number.Number.exact_operand_ref a
  let y ← feelite.number.Number.exact_operand_ref b
  let result ← feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic op x y
  match result with
  | .Ok d => .ok (some d)
  | .Err _ => .ok none

noncomputable def divisionInput (a b : Number) (kind : DivisionKind) :
    Result (Option ExactDecimal) := do
  let x ← feelite.number.Number.exact_operand_ref a
  let y ← feelite.number.Number.exact_operand_ref b
  let result ← feelite.feelite_decnum.fixed_division.wide.divide_fixed x y kind
  match result with
  | .Ok d => .ok (some d)
  | .Err _ => .ok none

noncomputable def moduloInput (a b : Number) : Result (Option ExactDecimal) := do
  let x ← feelite.number.Number.exact_operand_ref a
  let y ← feelite.number.Number.exact_operand_ref b
  let result ← feelite.feelite_decnum.fixed_modulo.decimal_modulo x y
  match result with
  | .Ok d => .ok (some d)
  | .Err _ => .ok none

noncomputable def roundInput (mode : RoundingMode) (input : Number) (target : I64) :
    Result (Option ExactDecimal) := do
  let x ← feelite.number.Number.exact_operand_ref input
  let d ← feelite.feelite_decnum.quantize.quantize_fixed x target mode
  .ok (some d)

def StorageContent (input : Result (Option ExactDecimal)) : Prop :=
  ∀ d, input = .ok (some d) → ¬ SelectsNarrow (toFixed d) → StoreValue

def StorageReturnCondition (slots : WideSlots) (input : Result (Option ExactDecimal)) : Prop :=
  ∀ d, input = .ok (some d) →
    let f := toFixed d
    ∀ c, feelite.number.decimal_text.classify_number f.coefficient f.exponent = .ok c →
      SelectsNarrow f ∨ StoreReturnsAt slots ⟨f, c⟩

def SuccessfulExecution (slots : WideSlots) (input : Result (Option ExactDecimal))
    (run : SlotOutcome Number) (post : Number → Prop) : Prop :=
  ValidSlots slots → StorageContent input →
    Run (StorageReturnCondition slots input) run
      (fun (result, out) => ∃ n, result = .Ok n ∧ ValidSlots out ∧ post n)

def arithmeticExecution (inRange : ℚ → Prop) (input : Result (Option ExactDecimal))
    (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (operation : Str)
    (op : Operation) (a b : Number) : Prop :=
  let q := combined op (value (stored a)) (value (stored b))
  (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (inRange q → SuccessfulExecution slots input run
      (fun n => HoldsCanonical n q Canonical)) ∧
    (¬ inRange q → run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def divisionExecution (inRange : DivisionKind → ℚ → ℚ → Prop)
    (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (operation : Str)
    (a b : Number) (kind : DivisionKind) : Prop :=
  let y := value (stored b)
  let q := value (stored a) / y
  (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
    (y ≠ 0 → kind = .Exact → ¬ Terminating q → NoFiniteQuotientWithSlots run slots span operation) ∧
    (∀ r, y ≠ 0 → Quotient kind q r → inRange kind q r →
      SuccessfulExecution slots (divisionInput a b kind) run (fun n => Holds (stored n) r)) ∧
    (∀ r, y ≠ 0 → Quotient kind q r → ¬ inRange kind q r →
      run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def moduloExecution (inRange : ℚ → Prop) (run : SlotOutcome Number)
    (slots : WideSlots) (span : Span) (operation : Str) (a b : Number) : Prop :=
  let y := value (stored b)
  let r := remainder (value (stored a)) y
  (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (y = 0 → ZeroDivisorWithSlots run slots span operation) ∧
    (y ≠ 0 → inRange r →
      SuccessfulExecution slots (moduloInput a b) run (fun n => Holds (stored n) r)) ∧
    (y ≠ 0 → ¬ inRange r →
      run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

abbrev ArithmeticRun := WideSlots → Span → Str → Operation → Number → Number → SlotOutcome Number
abbrev DivisionRun := WideSlots → Span → Str → Array Number 2#usize → DivisionKind → SlotOutcome Number
abbrev ModuloRun := WideSlots → Span → Str → Number → Number → SlotOutcome Number
abbrev RoundRun := WideSlots → Span → Str → RoundingMode → Number → I64 → SlotOutcome Number
abbrev OperatorRun := WideSlots → Span → feelite.eval.numeric.Arithmetic → Number → Number → SlotOutcome Number

def ArithmeticExecutionTarget (inRange : ℚ → Prop) (f : ArithmeticRun)
    (input : Operation → Number → Number → Result (Option ExactDecimal)) : Prop :=
  ∀ slots span operation op a b,
    arithmeticExecution inRange (input op a b) (f slots span operation op a b)
      slots span operation op a b

def DivisionExecutionTarget (inRange : DivisionKind → ℚ → ℚ → Prop) (f : DivisionRun) : Prop :=
  ∀ slots span operation a b kind, KindValid kind →
    divisionExecution inRange (f slots span operation (Array.make 2#usize [a, b]) kind)
      slots span operation a b kind

def ModuloExecutionTarget (inRange : ℚ → Prop) (f : ModuloRun) : Prop :=
  ∀ slots span operation a b, moduloExecution inRange (f slots span operation a b) slots span operation a b

def RoundExecutionTarget (f : RoundRun) : Prop :=
  ∀ slots span operation mode input target, -6176 ≤ target.val → target.val ≤ 6111 →
    (IsNarrow input ∨ WideReads) →
    SuccessfulExecution slots (roundInput mode input target) (f slots span operation mode input target)
      (fun n => RoundsTo mode ((10 : ℚ) ^ target.val) (value (stored input)) (value (stored n)) ∧
        Classified (stored n))

def CheckedRoundExecutionTarget (f : RoundRun) : Prop :=
  ∀ slots span operation mode input target, -6176 ≤ target.val → target.val ≤ 6111 →
    let run := f slots span operation mode input target
    ∃ q, RoundsTo mode ((10 : ℚ) ^ target.val) (value (stored input)) q ∧
      (Fits 76 q → (IsNarrow input ∨ WideReads) → SuccessfulExecution slots (roundInput mode input target) run
        (fun n => Holds (stored n) q)) ∧
      (¬ Fits 76 q → (IsNarrow input ∨ WideReads) → run = failedWithSlots slots (feelite.eval.numeric.range_overflow span operation))

def OperatorExecutionTarget (inRange : DivisionKind → ℚ → ℚ → Prop) (f : OperatorRun) : Prop :=
  ∀ slots span a b,
    arithmeticExecution (Fits 76) (arithmeticInput .Add a b)
      (f slots span .Plus a b) slots span (toStr "+") .Add a b ∧
    arithmeticExecution (Fits 76) (arithmeticInput .Subtract a b)
      (f slots span .Minus a b) slots span (toStr "-") .Subtract a b ∧
    arithmeticExecution (Fits 76) (arithmeticInput .Multiply a b)
      (f slots span .Multiply a b) slots span (toStr "*") .Multiply a b ∧
    ∀ kind, KindValid kind →
      divisionExecution inRange (f slots span (.Divide kind) a b) slots span (toStr "/") a b kind

def ParityExecutionTarget
    (f : Span → feelite.eval.builtin_scalar.ParityTest → Str → Number → Result (Outcome Bool)) :
    Prop :=
  ∀ span test operation input, (IsNarrow input ∨ WideReads) →
    let odd := match test with | .Odd => true | .Even => false
    let x := value (stored input)
    let run := f span test operation input
    (∀ k : ℤ, x = k → Even k → run = .ok (.Ok (!odd))) ∧
    (∀ k : ℤ, x = k → Odd k → run = .ok (.Ok odd)) ∧
    ((∀ k : ℤ, x ≠ k) → Issued run span operation (toStr "INVALID_ARGUMENT"))

private theorem SuccessfulExecution.exists_ok
    {slots input run post} (h : SuccessfulExecution slots input run post)
    (valid : ValidSlots slots) (content : StoreValue) (returns : StoreReturns) :
    ∃ n out, run = .ok (.Ok n, out) ∧ ValidSlots out ∧ post n := by
  obtain ⟨observe, produce⟩ := h valid (fun _ _ _ => content)
  obtain ⟨result, eq⟩ := produce (fun _ _ _ _ => Or.inr
    (RestatementView.StoreReturnsAt.of_for ⟨returns.1 _, returns.2 _⟩))
  obtain ⟨result, out⟩ := result
  obtain ⟨n, rfl, validOut, holds⟩ := observe (result, out) eq
  exact ⟨n, out, eq, validOut, holds⟩

theorem arithmetic_execution_to_target (f : ArithmeticRun) :
  StoreValue → WideReads → StoreReturns →
    ArithmeticExecutionTarget Storable f arithmeticInput → ArithmeticTarget f := by
  intro content reads returns target slots span operation op a b valid
  obtain ⟨success, rejected⟩ := target slots span operation op a b (Or.inr reads)
  exact ⟨fun fits => (success fits).exists_ok valid content returns, rejected⟩

theorem division_execution_to_target (f : DivisionRun) :
  StoreValue → WideReads → StoreReturns →
    DivisionExecutionTarget (fun _ _ => Storable) f → DivisionTarget f := by
  intro content reads returns target slots span operation a b kind valid kindValid
  obtain ⟨zero, nonTerminating, success, rejected⟩ :=
    target slots span operation a b kind kindValid (Or.inr reads)
  exact ⟨zero, nonTerminating,
    fun r nz quotient fits => (success r nz quotient fits).exists_ok valid content returns, rejected⟩

theorem modulo_execution_to_target (f : ModuloRun) :
  StoreValue → WideReads → StoreReturns →
    ModuloExecutionTarget CoefficientFits f → ModuloTarget f := by
  intro content reads returns target slots span operation a b valid
  obtain ⟨zero, success, rejected⟩ := target slots span operation a b (Or.inr reads)
  exact ⟨zero, fun nz fits => (success nz fits).exists_ok valid content returns, rejected⟩

theorem round_execution_to_target (f : RoundRun) :
  StoreValue → WideReads → StoreReturns → RoundExecutionTarget f → RoundTarget f := by
  intro content reads returns target slots span operation mode input scale valid low high
  exact (target slots span operation mode input scale low high (Or.inr reads)).exists_ok
    valid content returns

theorem parity_execution_to_target
    (f : Span → feelite.eval.builtin_scalar.ParityTest → Str → Number → Result (Outcome Bool)) :
  WideReads → ParityExecutionTarget f → ParityTarget f := by
  intro reads target span test operation input
  exact target span test operation input (Or.inr reads)

theorem arithmetic_execution_to_checked (f : ArithmeticRun) :
  StoreValue → WideReads → StoreReturns →
    ArithmeticExecutionTarget (Fits 76) f arithmeticInput → CheckedArithmetic f := by
  intro content reads returns target slots span operation op a b valid
  obtain ⟨success, rejected⟩ := target slots span operation op a b (Or.inr reads)
  exact ⟨fun fits => (success fits).exists_ok valid content returns, rejected⟩

theorem division_execution_to_checked (f : DivisionRun) :
  StoreValue → WideReads → StoreReturns →
    DivisionExecutionTarget (fun _ _ => Fits 76) f → CheckedDivision f := by
  intro content reads returns target slots span operation a b kind valid kindValid
  obtain ⟨zero, nonTerminating, success, rejected⟩ :=
    target slots span operation a b kind kindValid (Or.inr reads)
  exact ⟨zero, nonTerminating,
    fun r nz quotient fits => (success r nz quotient fits).exists_ok valid content returns, rejected⟩

theorem modulo_execution_to_checked (f : ModuloRun) :
  StoreValue → WideReads → StoreReturns →
    ModuloExecutionTarget (Fits 76) f → CheckedModulo f := by
  intro content reads returns target slots span operation a b valid
  obtain ⟨zero, success, rejected⟩ := target slots span operation a b (Or.inr reads)
  exact ⟨zero, fun nz fits => (success nz fits).exists_ok valid content returns, rejected⟩

theorem round_execution_to_checked (f : RoundRun) :
  StoreValue → WideReads → StoreReturns → CheckedRoundExecutionTarget f → CheckedRound f := by
  intro content reads returns target slots span operation mode input scale valid low high
  obtain ⟨q, rounded, success, rejected⟩ := target slots span operation mode input scale low high
  exact ⟨q, rounded, fun fits => (success fits (Or.inr reads)).exists_ok valid content returns,
    fun outside => rejected outside (Or.inr reads)⟩

theorem operator_execution_to_checked (f : OperatorRun) :
  StoreValue → WideReads → StoreReturns →
    OperatorExecutionTarget (fun _ _ => Fits 76) f → CheckedOperator f := by
  intro content reads returns target slots span a b valid
  obtain ⟨add, sub, mul, div⟩ := target slots span a b
  have arithmeticCase {run operation op}
      (h : arithmeticExecution (Fits 76) (arithmeticInput op a b) run slots span operation op a b) :
      arithmetic run slots span operation op a b := by
    obtain ⟨success, rejected⟩ := h (Or.inr reads)
    exact ⟨fun fits => (success fits).exists_ok valid content returns, rejected⟩
  refine ⟨arithmeticCase add, arithmeticCase sub, arithmeticCase mul, ?_⟩
  intro kind kindValid
  obtain ⟨zero, nonTerminating, success, rejected⟩ := div kind kindValid (Or.inr reads)
  exact ⟨zero, nonTerminating,
    fun r nz quotient fits => (success r nz quotient fits).exists_ok valid content returns, rejected⟩

end Feelite.BoundaryResults
