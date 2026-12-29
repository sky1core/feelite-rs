import ExactOperatorCore
import LinkedArithmetic
import ArithmeticPrecision
import RestatementView
import DirectArithmetic
import DecimalClassificationProved

namespace Feelite.ArithmeticClassification

open Aeneas Aeneas.Std
open BoundarySpec BoundaryArithmeticProof LinkedArithmetic OperatorOperands
open DecimalStorage DecimalArithmetic

noncomputable section

theorem classify (domain : DecimalClassificationProved.Calls) : BoundaryCommon.Classifier :=
  DecimalClassificationProved.classifyNumber domain

open private arithmeticInput_eq from DecimalArithmetic

theorem arithmetic :
  ExactOperators.Calls → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ slots span label (op : Operation) (a b : Number),
    (RestatementView.WideReads ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b) →
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := feelite.eval.numeric.fixed_stored_operation slots span label op a b
    (Fits 76 q → RestatementView.ValidSlots slots → DecimalArithmetic.ArithmeticContent op a b →
      RestatementView.Run (DecimalArithmetic.ArithmeticReturns slots op a b) run
        (fun (out, next) => RestatementView.ValidSlots next ∧
          ∃ n, out = .Ok n ∧ HoldsCanonical n q Canonical)) ∧
    (¬ Fits 76 q → run =
      Aeneas.Std.bind (feelite.eval.numeric.range_overflow span label) (fun e => .ok (.Err e, slots))) := by
  intro calls library slots span label op a b reads q run
  have h := BoundaryArithmeticProof.holds calls.contracts calls.digits.search library slots span label op a b
  refine ⟨fun fit valid content => ?_, fun outside => ?_⟩
  · have selected := (h reads.symm).1 fit valid (fun d hd => content d ((arithmeticInput_eq op a b d).mp hd))
    refine ⟨?_, ?_⟩
    · intro pair computed
      obtain ⟨n, out, validNext, held⟩ := selected.1 pair computed
      exact ⟨validNext, n, out, held⟩
    · intro returns
      obtain ⟨n,next,computed,_⟩ := ((DecimalArithmetic.success_iff library calls.contracts calls.digits.search slots span label op a b).2 fit valid reads content).1 returns
      exact ⟨(.Ok n,next),computed⟩
  · unfold run
    rw [(h reads.symm).2 outside]
    simp only [failedWithSlots]

theorem calls_iff :
  ExactOperators.Calls → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ {d e : ℕ}, d ≤ 76 → e ≤ 76 →
    ∀ (op : Operation) (span : Span) (label : Str) (slots : feelite.number.WideSlots),
      let q := fun a b => combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
      let eligible := fun a b => Fits d (value (RestatementView.stored a)) ∧ Fits e (value (RestatementView.stored b))
      let success := fun a b => Successful (feelite.eval.numeric.fixed_stored_operation slots span label op a b) (q a b)
      ((∀ a b, eligible a b → success a b) → d + e ≤ 76) ∧
      (d + e ≤ 76 → RestatementView.ValidSlots slots → ∀ a b, eligible a b →
        (RestatementView.IsNarrow a ∨ RestatementView.WideReads) →
        (RestatementView.IsNarrow b ∨ RestatementView.WideReads) →
        ArithmeticContent op a b →
        (ArithmeticReturns slots op a b → success a b) ∧
        ∀ out next, feelite.eval.numeric.fixed_stored_operation slots span label op a b = .ok (out, next) →
          RestatementView.ValidSlots next) := by
  intro calls library d e hd he op span label slots q eligible success
  have ar := BoundaryArithmeticProof.holds calls.contracts calls.digits.search library
  refine ⟨?_, ?_⟩
  · intro all
    exact (ArithmeticPrecision.calls_iff_for ar hd he op slots span label).1 (fun a b ha hb => all a b ⟨ha,hb⟩)
  · intro space valid a b ha readsA readsB content
    have reads : RestatementView.WideReads ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b := by
      rcases readsA with na | wide
      · rcases readsB with nb | wide
        · exact Or.inr ⟨na,nb⟩
        · exact Or.inl wide
      · exact Or.inl wide
    have fit := (ArithmeticPrecision.all_iff hd he op).mpr space _ _ ha.1 ha.2
    have h := (arithmetic calls library slots span label op a b reads).1 fit valid content
    refine ⟨?_, ?_⟩
    · intro returns
      obtain ⟨⟨out,next⟩, raw⟩ := h.2 returns
      obtain ⟨_, n, rfl, hn⟩ := h.1 _ raw
      exact ⟨n,next,raw,hn⟩
    · intro out next raw
      exact (h.1 _ raw).1

private theorem binary_eq (state : PowerBudgetExtract.eval.state.Evaluation)
    (span : Span) (op : Operation) (a b : Number) :
    BinaryExtract.eval.operate_binary state span (token (arithmeticOp op)) (.Number a) (.Number b) =
      (do
        let (out, next) ← feelite.eval.numeric.fixed_stored_operation state.wide_slots span (label (arithmeticOp op)) op a b
        match out with
        | .Ok n => .ok (.Ok (.Number n), {state with wide_slots := next})
        | .Err e => .ok (.Err e, {state with wide_slots := next})) := by
  rw [BinaryArithmetic.numbers state span (arithmeticOp op) a b (by cases op <;> trivial)]
  cases op <;> simp only [arithmeticOp, feelite.eval.numeric.arithmetic, feelite.eval.numeric.Arithmetic.text, label, Std.bind_ok]
  all_goals
    congr 1
    funext pair
    rcases pair with ⟨out,next⟩
    cases out <;> rfl

theorem value_call :
  ExactOperators.Calls → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (_divide : Divide) (_join : Join) (state : PowerBudgetExtract.eval.state.Evaluation) span
    (op : Operation) (a b : Number),
    (RestatementView.WideReads ∨ RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b) →
    let symbol := label (arithmeticOp op)
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let slots := state.wide_slots
    let run := BinaryExtract.eval.operate_binary state span (token (arithmeticOp op)) (.Number a) (.Number b)
    (Fits 76 q → RestatementView.ValidSlots slots → DecimalArithmetic.ArithmeticContent op a b →
      RestatementView.Run (DecimalArithmetic.ArithmeticReturns slots op a b) run
        (fun (out, next) => RestatementView.ValidSlots next.wide_slots ∧
          {next with wide_slots := slots} = state ∧
          ∃ n, out = .Ok (.Number n) ∧ HoldsCanonical n q Canonical)) ∧
    (¬ Fits 76 q → run =
      Aeneas.Std.bind (feelite.eval.numeric.range_overflow span symbol) (fun e => .ok (.Err e, state))) := by
  intro calls library divide join state span op a b reads symbol q slots run
  have eq := binary_eq state span op a b
  have h := arithmetic calls library slots span symbol op a b reads
  unfold run
  rw [eq]
  refine ⟨fun fit valid content => ?_, fun outside => ?_⟩
  · have selected := h.1 fit valid content
    refine ⟨?_, ?_⟩
    · intro pair computed
      obtain ⟨⟨out,next⟩, raw, mapped⟩ := NumberStorageProof.bind_returned computed
      obtain ⟨validNext, n, hn, holds⟩ := selected.1 _ raw
      subst out
      have same := Result.ok_injective mapped
      subst pair
      exact ⟨validNext, rfl, n, rfl, holds⟩
    · intro returns
      obtain ⟨⟨out,next⟩, raw⟩ := selected.2 returns
      obtain ⟨_, n, hn, _⟩ := selected.1 _ raw
      subst out
      exact ⟨(.Ok (.Number n), {state with wide_slots := next}), by rw [raw, Std.bind_ok]; rfl⟩
  · rw [h.2 outside, Std.bind_assoc]
    simp only [Std.bind_ok]
    rfl

end
end Feelite.ArithmeticClassification

#print axioms Feelite.BoundaryCommon.built_of_classifier
#print axioms Feelite.BoundaryCommon.store_exact
#print axioms Feelite.BoundaryArithmeticProof.with_kernel_storage
#print axioms Feelite.ArithmeticPrecision.overflows_for
#print axioms Feelite.ArithmeticPrecision.calls_iff_for
#print axioms Feelite.ExactOperators.Calls.contracts
#print axioms Feelite.ArithmeticClassification.classify
#print axioms Feelite.ArithmeticClassification.arithmetic
#print axioms Feelite.ArithmeticClassification.calls_iff
#print axioms Feelite.ArithmeticClassification.value_call
