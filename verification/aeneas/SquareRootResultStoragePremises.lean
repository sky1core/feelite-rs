import SquareRootResultStorageSpec
import DivisionValueBridges

namespace Feelite.SquareRootResultStorage

open Aeneas Aeneas.Std
open SquareRootResultStorageSpec
open DivisionSpec (exactValue decimalValue toFixed)
open DivisionCorePremises (NormalizeObservation wordsValue rPositionModel mapOrModel normalizeInputValue)
open feelite_decnum
open feelite_decnum.fixed_exact.normalized (WideNormalization)

private noncomputable def normalizeModel : OwnedNormalizeFn := fun words used e neg => by
  classical
  let q := decimalValue (wordsValue (words.val.take used.val)) e.val
  let value := if neg then -q else q
  exact .ok (if h : ∃ x, exactValue x = value then .Ok (Classical.choose h) else .Err .Unrepresentable)

theorem satisfiable : Satisfiable := by
  classical
  refine ⟨⟨rPositionModel, mapOrModel, normalizeModel⟩, ?_⟩
  constructor
  · intro _ _ _ rest run
    exact ⟨rest, run⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · intro words used e neg _ _ _
    let q := decimalValue (wordsValue (words.val.take used.val)) e.val
    let value := if neg then -q else q
    let result : core.result.Result FixedExactDecimal fixed_exact.normalized.FixedExactError :=
      if h : ∃ x, exactValue x = value then .Ok (Classical.choose h) else .Err .Unrepresentable
    refine ⟨result, rfl, ?_⟩
    unfold result
    by_cases h : ∃ x, exactValue x = value
    · rw [dite_eq_left h]
      exact Classical.choose_spec h
    · rw [dite_eq_right h]
      exact h

theorem normalize_words_contract
    (valueOrUnrepresentable : ∀ (c : WideNormalization (alloc.vec.Vec U64)) e neg,
      (∀ last, (c.words.val.take c.used.val).getLast? = some last → last.val ≠ 0) →
      c.used.val ≤ c.words.val.length → Domain e.val →
      ∃ result, fixed_exact.normalized.normalize
          (WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization
            alloc.vec.VecU64.Insts.Feelite_decnumFixed_exactNormalizedNormalizationBuffer)
          c e neg = .ok result ∧
        NormalizeObservation (normalizeInputValue (wordsValue (c.words.val.take c.used.val)) e neg)
          result) :
    ∀ words used e neg,
      (∀ last, (words.val.take used.val).getLast? = some last → last.val ≠ 0) →
      used.val ≤ words.val.length → Domain e.val →
      let q := decimalValue (wordsValue (words.val.take used.val)) e.val
      let value := if neg then -q else q
      ∃ result, extracted.normalize words used e neg = .ok result ∧
        match result with
        | .Ok x => exactValue x = value
        | .Err .Unrepresentable => ¬ ∃ x, exactValue x = value := by
  intro words used e neg trimmed room domain
  obtain ⟨result, run, observation⟩ := valueOrUnrepresentable ⟨words, used⟩ e neg trimmed room domain
  have same : normalizeInputValue (wordsValue (words.val.take used.val)) e neg =
      (if neg then -(decimalValue (wordsValue (words.val.take used.val)) e.val)
        else decimalValue (wordsValue (words.val.take used.val)) e.val) := by
    cases neg <;> simp [normalizeInputValue, DivisionProof.decimalValue_eq]
  rw [same] at observation
  change ∃ result, fixed_exact.normalized.normalize_words words used e neg = .ok result ∧ _
  unfold fixed_exact.normalized.normalize_words
  rw [run, Std.bind_ok]
  cases result with
  | Ok x =>
    refine ⟨.Ok (toFixed x), ?_, observation.1⟩
    simp only [core.result.Result.map,
      P.Insts.CoreOpsFunctionFnOnceTupleExactDecimalFixedExactDecimal.call_once,
      Std.bind_tc_ok, DivisionEquiv.into_fixed_eq_toFixed]
  | Err err =>
    cases err
    exact ⟨.Err .Unrepresentable, rfl, observation⟩

end Feelite.SquareRootResultStorage
