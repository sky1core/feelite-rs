import ExactOperatorChecks
import ArithmeticClassification
import BoundaryDigits

namespace Feelite.ExactOperators
open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec
open LinkedArithmetic (Primitives arithmeticOp Divide)
open OperatorOperands (token label Join)
open RestatementView (Run ValidSlots WideReads IsNarrow)
open DecimalArithmetic (ArithmeticReturns ArithmeticContent Successful)
open DecimalStorage (Fits)
open PowerBudgetExtract.eval.state (Evaluation)
open private distinct arithmeticInput_eq from DecimalArithmetic
open private binary_eq from ArithmeticClassification

theorem normalize
    (small : feelite.Feelite.DecimalNormalization.NormalizeSignedCast)
    (large : feelite.Feelite.DecimalNormalization.NormalizeUnsignedCast)
    (widen : @feelite.Feelite.DecimalNormalization.U32ToI128Contract feelite.Feelite.NormalizeExtractedBridge.exactPrimitives)
    (trailing : @feelite.Feelite.DecimalNormalization.TrailingZerosContract feelite.Feelite.NormalizeExtractedBridge.exactPrimitives)
    (search : SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find)
    (mul : feelite.Feelite.ExactDecimalArithmeticPremises.CarryingMulAddPremise feelite.core.num.U64.carrying_mul_add)
    (first : feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut) :
    feelite.Feelite.ExactDecimalArithmeticPremises.NormalizePremise feelite.U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun c : U64 => c.val) (fun _ => True) ∧
    feelite.Feelite.ExactDecimalArithmeticPremises.NormalizePremise feelite.U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun c : U128 => c.val) (fun _ => True) ∧
    feelite.Feelite.ExactDecimalArithmeticPremises.NormalizePremise feelite.Feelite.ExactDecimalArithmeticPremises.normalizeWorkspace
      feelite.Feelite.ExactDecimalArithmeticPremises.workspaceMagnitude feelite.Feelite.ExactDecimalArithmeticPremises.WorkspaceDomain :=
  CoreNormalization.arithmetic small large widen trailing search mul first

theorem domain : NumberStorageSpec.StoreExactFor DecimalClassificationProved.Calls :=
  BoundaryCommon.store_exact_of_classification DecimalClassificationProved.contracts

private theorem fits_public {op : Operation} {a b : Number}
    (ha : Fits 38 (value (RestatementView.stored a))) (hb : Fits 38 (value (RestatementView.stored b))) :
    Fits 76 (combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))) := by
  cases op with
  | Add => exact DecimalStorage.add ha hb
  | Subtract => exact DecimalStorage.sub ha hb
  | Multiply => exact DecimalStorage.mul ha hb

theorem boundary : Checks.boundary := by
  intro c library
  let search := c.digits.search
  let original := c.contracts
  intro slots span operation op a b q run success read ready
  have target := BoundaryArithmeticProof.holds original search library slots span operation op a b
  have fits : Fits 76 q → ready := by
    intro fit valid reads content
    have h := (target reads).1 fit valid (fun d hd => content d ((arithmeticInput_eq op a b d).mp hd))
    refine ⟨h.1, ?_⟩
    intro returns
    obtain ⟨n,next,computed,_⟩ := ((DecimalArithmetic.success_iff library original search slots span operation op a b).2 fit valid reads.symm content).1 returns
    exact ⟨(.Ok n,next),computed⟩
  have outside : ¬ Fits 76 q → read →
      run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots)) := by
    intro bad reads
    unfold run
    rw [(target reads).2 bad]
    simp only [failedWithSlots, failed, Std.bind_assoc, Std.bind_ok, pure_tc_eq]
  refine ⟨fits,outside,?_,?_⟩
  · rintro ⟨n,next,computed,held⟩ reads
    by_contra bad
    exact distinct slots n next _ (computed.symm.trans (by simpa [failedWithSlots, failed, Std.bind_assoc, Std.bind_ok, pure_tc_eq] using outside bad reads))
  · intro ha hb
    exact ⟨fits_public ha hb, fits (fits_public ha hb)⟩

theorem stored : Checks.stored := by
  intro c text library s span op a b q run reads
  have symbol : Checks.symbol op = token (arithmeticOp op) := by cases op <;> rfl
  have opname : Checks.operatorName op = label (arithmeticOp op) := by cases op <;> rfl
  unfold run
  rw [symbol, opname]
  rw [binary_eq]
  have h := boundary c library s.wide_slots span (label (arithmeticOp op)) op a b
  refine ⟨?_,?_⟩
  · intro fit valid content
    have selected := h.1 fit valid reads content
    refine ⟨?_,?_⟩
    · intro pair computed
      obtain ⟨⟨out,next⟩, raw, mapped⟩ := NumberStorageProof.bind_returned computed
      obtain ⟨n, eq, validNext, held, canonical⟩ := selected.1 _ raw
      subst out
      have same := Result.ok_injective mapped
      subst pair
      refine ⟨n,rfl,⟨validNext,rfl⟩,held,canonical,?_⟩
      rw [DecimalArithmetic.classification n held.2, held.1]
    · intro returns
      obtain ⟨⟨out,next⟩, raw⟩ := selected.2 returns
      obtain ⟨n, eq, _, _, _⟩ := selected.1 _ raw
      subst out
      exact ⟨(.Ok (.Number n), {s with wide_slots := next}), by rw [raw, Std.bind_ok]; rfl⟩
  · intro bad
    rw [h.2.1 bad reads]
    simp only [failed, PowerDiagnostics.range_error text, Std.bind_ok, pure_tc_eq]
    rfl

theorem public_operands : Checks.public_operands := by
  intro c text library s span op a b left right q reads valid content
  exact (stored c text library s span op a b reads).1 (fits_public left right) valid content

theorem binary : Checks.binary := by
  intro c projection text library s span op a b q run reads
  have h := stored c text library s span op a b reads
  refine ⟨?_,h.2⟩
  intro fit valid content
  have result := h.1 fit valid content
  refine ⟨?_,result.2⟩
  intro out computed
  have observed := result.1 out computed
  obtain ⟨n, eq, preserved, held, canonical, pub⟩ := observed
  exact ⟨⟨n,eq,preserved,held,canonical,pub⟩,n,eq,fun read site op => publish projection text site op n held read.symm⟩


end Feelite.ExactOperators

#print axioms Feelite.ExactOperators.normalize
#print axioms Feelite.ExactOperators.core
#print axioms Feelite.BoundaryCommon.store_exact
#print axioms Feelite.ExactOperators.domain
#print axioms Feelite.ExactOperators.boundary
#print axioms Feelite.ExactOperators.stored
#print axioms Feelite.ExactOperators.public_operands
#print axioms Feelite.ExactOperators.binary

