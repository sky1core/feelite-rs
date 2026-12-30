import BoundaryCallerSpec
import BoundaryCallerPremises
import BoundaryFinalStatementTypes

namespace Feelite.BoundaryScaleProof

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec BoundaryCallerPremises

private noncomputable abbrev inRange :=
  feelite.eval.builtin_scalar.quantize_target.closure.Insts.CoreOpsFunctionFnOnceTupleShared1I64Bool

private noncomputable abbrev negate :=
  feelite.eval.builtin_scalar.quantize_target.closure_1.Insts.CoreOpsFunctionFnOnceTupleI64I64

private noncomputable abbrev reject :=
  feelite.eval.builtin_scalar.quantize_target.closure_2.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure

private theorem ok_of_spec {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem filtered_eq (std : ScaleContracts) (s : I64) :
    feelite.core.option.Option.filter inRange (some s) () =
      .ok (if -6111 ≤ s.val ∧ s.val ≤ 6176 then some s else none) := by
  have applied : feelite.core.option.Option.filter inRange (some s) () =
      filterModel inRange (some s) () := std.filterHolds _ _ _
  have contained := std.containsHolds feelite.eval.builtin_scalar.MIN_QUANTIZE_SCALE
    feelite.eval.builtin_scalar.MAX_QUANTIZE_SCALE s
  have low : feelite.eval.builtin_scalar.MIN_QUANTIZE_SCALE.val = -6111 := by
    unfold feelite.eval.builtin_scalar.MIN_QUANTIZE_SCALE
    rfl
  have high : feelite.eval.builtin_scalar.MAX_QUANTIZE_SCALE.val = 6176 := by
    unfold feelite.eval.builtin_scalar.MAX_QUANTIZE_SCALE
    rfl
  rw [applied]
  simp only [filterModel,
    feelite.eval.builtin_scalar.quantize_target.closure.Insts.CoreOpsFunctionFnOnceTupleShared1I64Bool.call_once,
    core.ops.range.RangeInclusive.new, bind_ok, contained, decide_eq_true_eq]
  rw [low, high]

private theorem none_filtered (std : ScaleContracts) :
    feelite.core.option.Option.filter inRange (none : Option I64) () = .ok none :=
  std.filterHolds _ _ _

private theorem rejected_eq (std : ScaleContracts) (span : Span) (operation : Str) :
    feelite.core.option.Option.ok_or_else reject (none : Option I64) (span, operation) =
      failed (feelite.eval.builtin_scalar.issue span operation (toStr "INVALID_ARGUMENT")
        (toStr "scale must be between -6111 and 6176")) :=
  (std.okOrElseHolds _ _ _).trans rfl

private theorem kept_eq (std : ScaleContracts) (span : Span) (operation : Str) (target : I64) :
    feelite.core.option.Option.ok_or_else reject (some target) (span, operation) =
      .ok (.Ok target) :=
  (std.okOrElseHolds _ _ _).trans rfl

theorem holds : BoundaryFinalStatementTypes.scale := by
  intro std span operation explicit scale
  dsimp only
  cases explicit with
  | false =>
    exact ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | true =>
    simp only [feelite.eval.builtin_scalar.quantize_target, ite_true]
    cases scale with
    | none =>
      rw [none_filtered std]
      simp only [bind_ok, core.option.Option.map]
      exact ⟨fun h => absurd h (by decide), fun _ s found => absurd found (by simp),
        fun _ _ => ⟨_, rejected_eq std span operation⟩⟩
    | some s =>
      rw [filtered_eq std s]
      by_cases range : -6111 ≤ s.val ∧ s.val ≤ 6176
      · have bounded : s ≠ IScalar.min .I64 := by
          intro least
          scalar_tac
        obtain ⟨target, negated, negation⟩ := ok_of_spec (IScalar.neg_step s bounded)
        have negated' : (-. s : Result I64) = .ok target := negated
        rw [ite_eq_left range]
        simp only [bind_ok, core.option.Option.map,
          feelite.eval.builtin_scalar.quantize_target.closure_1.Insts.CoreOpsFunctionFnOnceTupleI64I64.call_once,
          negated', bind_tc_ok]
        rw [kept_eq std]
        refine ⟨fun h => absurd h (by decide), fun _ s' found _ _ => ⟨target, rfl, ?_⟩,
          fun _ outside => ?_⟩
        · cases found
          exact negation
        · have := outside s rfl
          omega
      · rw [ite_eq_right range]
        simp only [bind_ok, core.option.Option.map]
        refine ⟨fun h => absurd h (by decide), fun _ s' found low high => ?_,
          fun _ _ => ⟨_, rejected_eq std span operation⟩⟩
        cases found
        exact absurd ⟨low, high⟩ range

theorem rejected (std : ScaleContracts) (span : Span) (op : Str) (scale : Option I64)
    (invalid : ∀ s, scale = some s → s.val < -6111 ∨ 6176 < s.val) :
    feelite.eval.builtin_scalar.quantize_target span op true scale =
      failed (feelite.eval.builtin_scalar.issue span op (toStr "INVALID_ARGUMENT")
        (toStr "scale must be between -6111 and 6176")) := by
  simp only [feelite.eval.builtin_scalar.quantize_target, ite_true]
  cases scale
  case' none => rw [none_filtered std]
  case' some s =>
    have outside := invalid s rfl
    have no : ¬ (-6111 ≤ s.val ∧ s.val ≤ 6176) := by omega
    rw [filtered_eq std s, ite_eq_right no]
  all_goals
    simp only [bind_ok, core.option.Option.map]
    exact rejected_eq std span op

end Feelite.BoundaryScaleProof
