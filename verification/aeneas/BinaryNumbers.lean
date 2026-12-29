import BinaryDivision
import BoundaryDigits
import BoundaryArithmeticProof
import DecimalClassificationProved
import DecimalArithmetic

namespace Feelite.BinaryArithmetic

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec
open RestatementView (stored WideReads IsNarrow ValidSlots Run SelectsNarrow toFixed StoreValue)
open BoundaryDivisionProof (fitsQuotient)
open DecimalStorage (Fits)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open OperatorOperands (token label)
open BinaryExtract.eval (operate_binary)
open feelite.eval.numeric (arithmetic)
open PowerDiagnostics (Text overflow range_error)
open private arithmeticInput_eq from DecimalArithmetic

def direct : Operation → Arithmetic
  | .Add => .Plus
  | .Subtract => .Minus
  | .Multiply => .Multiply

noncomputable def divisionKernel (kind : DivisionKind) (a b : Number) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_division.wide.divide_fixed left right kind

def Checks.exact_operations : Prop :=
  NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  Text → BoundaryDigits.ArithmeticPremises →
    ∀ (s : Evaluation) (span : Span) (o : Operation) (a b : Number),
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    let q := combined o (BoundarySpec.value (stored a)) (BoundarySpec.value (stored b))
    let run := operate_binary s span (token (direct o)) (.Number a) (.Number b)
    (Fits 76 q → ValidSlots s.wide_slots → DecimalArithmetic.ArithmeticContent o a b →
      Run (DecimalArithmetic.ArithmeticReturns s.wide_slots o a b) run
        (fun (out, t) => ValidSlots t.wide_slots ∧
          { t with wide_slots := s.wide_slots } = s ∧
          ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) q ∧ Canonical (stored n).1)) ∧
    (¬ Fits 76 q → run = .ok (.Err (overflow span (label (direct o))), s))

theorem exact_operations : Checks.exact_operations := by
  intro storage text kernel s span o a b reads
  let digits := (storage.1 (stored a).1).classification
  have ops := kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search
  have library := DecimalClassificationProved.exactStoreContracts storage
  have choice : selected s (direct o) := by cases o <;> trivial
  have equation : arithmetic s.wide_slots span (direct o) a b =
      feelite.eval.numeric.fixed_stored_operation s.wide_slots span (label (direct o)) o a b := by
    cases o <;> simp only [direct, arithmetic, feelite.eval.numeric.Arithmetic.text, Std.bind_ok, label]
  have spec := BoundaryArithmeticProof.holds ops digits.search library
    s.wide_slots span (label (direct o)) o a b reads.symm
  have returned := DecimalArithmetic.success_iff library ops digits.search
    s.wide_slots span (label (direct o)) o a b
  dsimp only
  rw [numbers s span (direct o) a b choice, equation]
  constructor
  · intro fits valid content
    have checked := spec.1 fits valid (fun d hd => content d ((arithmeticInput_eq o a b d).mp hd))
    apply NumberStorageProof.run_map (post := fun (out, slots) =>
      ∃ n, out = .Ok n ∧ ValidSlots slots ∧
        Holds (stored n) (combined o (value (stored a)) (value (stored b))) ∧ Canonical (stored n).1)
    · refine ⟨checked.1, ?_⟩
      intro returns
      obtain ⟨n, slots, run, _⟩ := ((returned.2 fits valid reads content).1 returns)
      exact ⟨(.Ok n, slots), run⟩
    · rintro ⟨out, slots⟩ ⟨n, rfl, slotsValid, held⟩
      exact ⟨slotsValid, by cases s; rfl, n, rfl, held⟩
  · intro tooWide
    have run := spec.2 tooWide
    rw [range_error text] at run
    simp only [run, failedWithSlots, Std.bind_ok, Std.uncurry_apply_pair]

def Checks.quotient : Prop :=
  NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  Text → BoundaryDigits.DivisionPremises →
  ∀ (s : Evaluation) (span : Span) (a b : Number),
    s.automatic_scale.val ≤ 38 →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    BoundarySpec.value (stored b) ≠ 0 → ∀ r : ℚ,
    let q := BoundarySpec.value (stored a) / BoundarySpec.value (stored b)
    Quotient (kind s) q r →
    let run := operate_binary s span .Divide (.Number a) (.Number b)
    let fits := fitsQuotient (kind s) q r
    (fits →
      ∃ d, divisionKernel (kind s) a b = .ok (.Ok d) ∧
        (ValidSlots s.wide_slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
          Run (NumberStorageSpec.StorageReturnsAt s.wide_slots d) run
            (fun (out, t) => ValidSlots t.wide_slots ∧
              { t with wide_slots := s.wide_slots } = s ∧
              ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) r))) ∧
    (¬ fits → run = .ok (.Err (overflow span (toStr "/")), s))

theorem quotient : Checks.quotient := by
  intro storage text kernel s span a b scale reads nz r _ required
  let digits := (storage.1 (stored a).1).classification
  exact stored_quotient text
    (kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth)
    digits.search (DecimalClassificationProved.exactStoreContracts storage) s span a b scale reads nz r required

def Checks.nonterminatingFromWords : Prop :=
  Text → BoundaryDigits.DivisionPremises →
    IteratorOrder.IteratorCmpPremise @feelite.core.iter.traits.iterator.Iterator.cmp.default →
    IteratorOrder.ReferenceOrdAt @feelite.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 →
    SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find →
    feelite.Feelite.LimbDigitCount.BitWidth feelite.core.num.U64.bit_width →
    ∀ (s : Evaluation) (span : Span) (a b : Number), kind s = .Exact →
    BoundarySpec.value (stored b) ≠ 0 →
    ¬ Terminating (BoundarySpec.value (stored a) / BoundarySpec.value (stored b)) →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    operate_binary s span .Divide (.Number a) (.Number b) =
      .ok (.Err (PowerDiagnostics.numeric span (toStr "/") (toStr "INVALID_NUMBER")
        (toStr "the numeric operation has no valid decimal result")), s)

theorem nonterminatingFromWords : Checks.nonterminatingFromWords := by
  intro text kernel iteratorCmp referenceOrd search bitWidth
  exact nonterminating search text (kernel.contracts iteratorCmp referenceOrd search bitWidth)

end Feelite.BinaryArithmetic

#print axioms Feelite.BinaryArithmetic.issue
#print axioms Feelite.BinaryArithmetic.exact_operations
#print axioms Feelite.BinaryArithmetic.division_by_zero
#print axioms Feelite.BinaryArithmetic.nonterminating
#print axioms Feelite.BinaryArithmetic.nonterminatingFromWords
#print axioms Feelite.BinaryArithmetic.quotient
