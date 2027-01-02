import PowerBudgetInputs

namespace Feelite.PowerScaleInputs

open Aeneas Aeneas.Std Result PowerBudgetExtract
open PowerBudgetExtract.environment (Environment BindingError)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.feelite_decnum (DecimalScale)

private theorem bind_result {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Std.bind x k = .ok y) : ∃ v, x = .ok v ∧ k v = .ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp only [Std.bind_vis, vis_not_ok] at h
  | div => simp only [Std.bind_div, div_not_ok] at h

theorem default_value : DecimalScale.DEFAULT.val = 19 := by
  unfold DecimalScale.DEFAULT
  decide

theorem make_scale (raw : I32) (valid : 0 ≤ raw.val ∧ raw.val ≤ 38) :
    ∃ s, DecimalScale.new raw = .ok (some s) ∧ (s.val : ℤ) = raw.val := by
  unfold DecimalScale.new
  have lo : 0#i32 ≤ raw := valid.1
  have hi : raw ≤ 38#i32 := valid.2
  rw [ite_eq_left lo, ite_eq_left hi]
  refine ⟨IScalar.hcast .U8 raw, by simp only [lift, Std.bind_ok], ?_⟩
  rw [IScalar.hcast_val_eq]
  change (((raw.val % 2 ^ 8).toNat : ℕ) : ℤ) = _
  rw [Int.emod_eq_of_lt valid.1 (by omega)]
  exact Int.toNat_of_nonneg valid.1

theorem reject_scale (raw : I32) (invalid : ¬ (0 ≤ raw.val ∧ raw.val ≤ 38)) :
    DecimalScale.new raw = .ok none := by
  unfold DecimalScale.new
  split
  · split
    · exact False.elim (invalid ⟨by assumption, by assumption⟩)
    · rfl
  · rfl

theorem scale_value (s : DecimalScale) :
    ∃ n, DecimalScale.get s = .ok n ∧ n.val = (s.val : ℤ) := by
  refine ⟨UScalar.hcast .I32 s, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U8.lt_succ_max s
  change s.val < 256 at h
  change Int.bmod (s.val : ℤ) (2 ^ 32) = _
  rw [Int.bmod_eq_of_le] <;> omega

theorem configured {T I : Type}
    (inst : core.iter.traits.collect.IntoIterator T host_shapes.Declaration I)
    {decls : T} {mode : PowerBudgetExtract.environment.DivisionMode}
    {raw : I32} {env : Environment}
    (run : Environment.from_declarations_with_division inst decls mode raw = .ok (.Ok env)) :
    (env.automatic_rounding_scale.val : ℤ) = raw.val ∧ env.automatic_rounding_scale.val ≤ 38 := by
  unfold Environment.from_declarations_with_division at run
  obtain ⟨o, call, rest⟩ := bind_result run
  cases o with
  | none =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        Std.bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at rest
      cases Result.ok_injective rest
  | some scale =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        Std.bind_ok] at rest
      obtain ⟨built, _, builtRun⟩ := bind_result rest
      cases built with
      | Err _ =>
          simp only [Std.bind_ok, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at builtRun
          cases Result.ok_injective builtRun
      | Ok _ =>
          simp only [Std.bind_ok] at builtRun
          cases Result.ok_injective builtRun
          by_cases h : 0 ≤ raw.val ∧ raw.val ≤ 38
          · obtain ⟨s, made, same⟩ := make_scale raw h
            cases Option.some.inj (Result.ok_injective (call.symm.trans made))
            change (scale.val : ℤ) = raw.val ∧ scale.val ≤ 38
            exact ⟨same, by omega⟩
          · rw [reject_scale raw h] at call
            cases Result.ok_injective call

inductive Selected : DecimalScale → Prop where
  | standard : Selected DecimalScale.DEFAULT
  | explicit {T I : Type} (inst : core.iter.traits.collect.IntoIterator T host_shapes.Declaration I)
      {decls : T} {mode raw} {env : Environment}
      (run : Environment.from_declarations_with_division inst decls mode raw = .ok (.Ok env)) :
      Selected env.automatic_rounding_scale

theorem selected_bound {scale} (chosen : Selected scale) : scale.val ≤ 38 := by
  cases chosen with
  | standard => rw [default_value]; decide
  | explicit inst run => exact (configured inst run).2

theorem initialized
    {state : Evaluation} {input scale ctx limits}
    (chosen : Selected scale)
    (run : Evaluation.with_context input scale ctx state.wide_slots limits = .ok state) :
    state.automatic_scale.val ≤ 38 ∧ state.operations = limits.data_units := by
  obtain ⟨units, _, copied, _⟩ := PowerBudgetInputs.initialized run
  rw [copied]
  exact ⟨selected_bound chosen, units⟩

end Feelite.PowerScaleInputs

#print axioms Feelite.PowerScaleInputs.default_value
#print axioms Feelite.PowerScaleInputs.make_scale
#print axioms Feelite.PowerScaleInputs.reject_scale
#print axioms Feelite.PowerScaleInputs.scale_value
#print axioms Feelite.PowerScaleInputs.configured
#print axioms Feelite.PowerScaleInputs.selected_bound
#print axioms Feelite.PowerScaleInputs.initialized
