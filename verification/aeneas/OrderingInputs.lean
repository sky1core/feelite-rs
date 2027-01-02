import OrderingStored
import OrderingAnswers
import OrderingOutcomes

namespace Feelite.OrderingInput

open Aeneas Aeneas.Std
open PrepareInputExtract PrepareInputExtract.environment
open PrepareInput
open OrderingEvaluation (fetch matchesEnv Admitted)
open OperandCall.value (Value)
open ProgramExtract.program (Program)
open ProgramProof (Inputs limitsOf)

noncomputable section

open BoundarySpec (Number)
open OutcomeCall.«syntax».ast (Expr)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token label Mismatch Ranked)
open OrderingEvaluation (Defaults LibraryCalls readName Key Answers bothNull SharedCopy
  ValueCopyReturns ValueCopyContent exactlyReturning faultAnswer unavailableAnswer
  comparisonVerdict leafStep stepVerdict missing
  SlotFits FitsHostSlot OperandShape orderedProgram lowering spelling vector_index)
open LinearOrderingExtract.eval.linear (LinearProgram)
open RestatementView (IsNarrow WideReads)

def Checks.bindings : Prop :=
  ProgramProof.SlotsTake → SharedCopy → PowerDiagnostics.Text → LibraryCalls → Defaults →
  MapLibrary → SharedInput →
  ∀ {T I : Type} (it : InputIt T I) (env : Environment) (ctx : Lookup env)
    (table : ShapeTable ctx) (input : T) (cur last : I) (rows : Arguments)
    (p : Program) (i : Inputs p) (e l r : Expr) (o : OrderedComparison)
    (j k : Usize) (x y : Key) (sx sy : Str),
    Feed it input cur rows → it.iteratorInst.next cur = .ok (none, last) →
    (names rows).Nodup → (∀ row ∈ rows, Valid ctx table row) →
    p.environment = some env → LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program → e.kind = .Binary (token o) l r →
    l.kind = .Host j x → r.kind = .Host k y → readName x = .ok sx → readName y = .ok sy →
    ctx.Slot sx j → ctx.Slot sy k → SlotFits j → SlotFits k →
    ∃ arg, Environment.prepare_input it env input = .ok (.Ok arg) ∧
      ∀ limits, limitsOf p.environment = .ok limits →
      (∀ a b : Number, (rawBytes sx, .Number a) ∈ supplied rows →
        (rawBytes sy, .Number b) ∈ supplied rows →
        (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        ValueCopyContent (.Number a) → ValueCopyContent (.Number b) →
        let truth := NumericDispatch.comparesStored (NumericDispatch.op o) a b
        Answers p (some arg) (exactlyReturning (ValueCopyReturns (.Number a) ∧ ValueCopyReturns (.Number b))
          ((comparisonVerdict e l r o limits.steps (.truth truth)).stamp i.source.source_id))) ∧
      (¬ Provided rows sx →
        Answers p (some arg) (unavailableAnswer p.program ⟨l.span, .Static (toStr "evaluate")⟩
          sx i.source.source_id limits.steps)) ∧
      ((rawBytes sx, .Null) ∈ supplied rows → ¬ Provided rows sy →
        Answers p (some arg) (faultAnswer True (toStr "UNKNOWN_NAME") sy i.source.source_id r.span
          (leafStep l limits.steps fun next => stepVerdict r.span next (fun _ => .problem (missing r.span sy))))) ∧
      (∀ a : Number, (rawBytes sx, .Number a) ∈ supplied rows → ¬ Provided rows sy →
        ValueCopyContent (.Number a) → Answers p (some arg)
          (faultAnswer (ValueCopyReturns (.Number a)) (toStr "UNKNOWN_NAME") sy i.source.source_id r.span
            (leafStep l limits.steps fun next => stepVerdict r.span next (fun _ => .problem (missing r.span sy))))) ∧
      (∀ a b : Value, (rawBytes sx, a) ∈ supplied rows → (rawBytes sy, b) ∈ supplied rows →
        ValueCopyContent a → ValueCopyContent b →
        let returns := ValueCopyReturns a ∧ ValueCopyReturns b
        let verdict := comparisonVerdict e l r o limits.steps
        ((a = .Null ∧ Ranked b ∨ Ranked a ∧ b = .Null) →
          Answers p (some arg) (exactlyReturning returns ((verdict .null).stamp i.source.source_id))) ∧
        (a = .Null → b = .Null →
          Answers p (some arg) (exactlyReturning returns ((verdict (bothNull o)).stamp i.source.source_id))) ∧
        (Mismatch a b →
          Answers p (some arg) (faultAnswer returns (toStr "TYPE_MISMATCH") (label o) i.source.source_id e.span
            (verdict (.problem ⟨e.span, .Borrowed (toStr "TYPE_MISMATCH"), label o,
              toStr "ordering is defined only for matching ordered types", none, toStr ""⟩)))))

theorem bindings : Checks.bindings := by
  intro takeSlots share txt calls defaults maps memory T I it env ctx table input cur last rows
    p i e l r o j k x y sx sy feed stop distinct valid bound compiled root left right lx ry declaredX declaredY fitL fitR
  obtain ⟨arg, slots, prepared, read, same⟩ := build maps memory feed stop distinct valid
  have ok : matchesEnv env ⟨env, slots⟩ = .ok true := memory.same env.identity
  have ready : Admitted p (some arg) (some slots) := .present bound read ok
  obtain ⟨getX, emptyX⟩ := same declaredX
  obtain ⟨getY, emptyY⟩ := same declaredY
  refine ⟨arg, prepared, ?_⟩
  intro limits configured
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b first second reads leftContent rightContent
    exact OrderingEvaluation.host_pair takeSlots share txt calls defaults p i e l r o a b arg env
      ⟨env, slots⟩ j k x y sx sy bound read ok compiled root left right lx ry fitL fitR
      ((getX _).mpr first) ((getY _).mpr second) reads leftContent rightContent limits configured
  · intro absent
    have layout := lowering share e l r (token o) (label o) (.input j x) (.input k y)
      root left right (spelling o) trivial trivial
    have stored := Result.ok_injective (compiled.symm.trans layout)
    exact OrderingEvaluation.absent_left takeSlots txt defaults i ready ⟨l.span, .Static (toStr "evaluate")⟩
      (dest := 1#u32) (keyIndex := 0#u32)
      fitL (by rw [stored]; exact vector_index rfl) (by rw [stored]; exact vector_index rfl)
      (by rw [stored]; exact vector_index rfl) lx (emptyX.mpr absent) limits configured
  · intro first absent
    exact OrderingEvaluation.null_absent takeSlots share txt defaults p i e l r o arg slots
      j k x y sx sy compiled root ready left right lx ry fitL fitR ((getX _).mpr first) (emptyY.mpr absent) limits configured
  · intro a first absent content
    exact OrderingEvaluation.absent_right takeSlots txt defaults share i compiled root ready
      (by simp only [FitsHostSlot, left]; exact fitL)
      (.host j x sx (some (.Number a)) left lx ((getX _).mpr first)) fitR right ry (emptyY.mpr absent) content limits configured
  · intro a b first second leftContent rightContent
    exact OrderingEvaluation.null_or_invalid takeSlots share txt calls defaults p i e l r o
      (some arg) (some slots) a b compiled root ready
      (by simp only [FitsHostSlot, left]; exact fitL) (by simp only [FitsHostSlot, right]; exact fitR)
      (.host j x sx (some a) left lx ((getX _).mpr first))
      (.host k y sy (some b) right ry ((getY _).mpr second)) leftContent rightContent limits configured

end
end Feelite.OrderingInput

#print axioms Feelite.OrderingInput.extend
#print axioms Feelite.OrderingInput.slot_iff
#print axioms Feelite.OrderingInput.trace
#print axioms Feelite.OrderingInput.agreement
#print axioms Feelite.OrderingInput.build
#print axioms Feelite.OrderingInput.bindings
