import BoundaryFinalStatementTypes
import BoundaryCallerSpec
import BoundaryCallerPremises
import BoundaryCommon
import CoreWorld.IntegerProjectionFixedI64
import CoreWorld.IntegerProjectionSpecEquivalence

namespace Feelite.BoundaryExponentProof

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec BoundaryCallerPremises BoundaryCommon
open PublicClassificationSpec (FixedExactDecimal valueOf)
open feelite.Feelite

theorem value_eq (x : FixedExactDecimal) : IntegerProjectionSpecIndependent.value x = valueOf x :=
  (IntegerProjectionSpecEquivalence.exactValue_eq_value x).symm

private theorem new_eq (std : ExponentContracts) (n : U32) :
    feelite.feelite_decnum.rounded_power.PowerExponent.new n =
      .ok (if 1 ≤ n.val ∧ n.val ≤ 999999999 then some n else none) := by
  have contained := std.containsHolds 1#u32 feelite.feelite_decnum.rounded_power.PowerExponent.MAX n
  have chosen : ∀ flag : Bool, feelite.core.bool.Bool.then_some flag n =
      thenSomeModel flag n := fun flag => std.thenSomeHolds flag n
  simp only [feelite.feelite_decnum.rounded_power.PowerExponent.new,
    core.ops.range.RangeInclusive.new, bind_ok, contained, chosen, thenSomeModel,
    decide_eq_true_eq]
  have one : (1#u32).val = 1 := rfl
  have top : feelite.feelite_decnum.rounded_power.PowerExponent.MAX.val = 999999999 := by
    unfold feelite.feelite_decnum.rounded_power.PowerExponent.MAX
    rfl
  rw [one, top]

private noncomputable def nonzero (v : I64) :
    Result (core.result.Result IntegerExponent PowerDomainError) := do
  let i ← feelite.core.num.I64.unsigned_abs v
  let r ← feelite.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i
  let o ← feelite.core.result.Result.ok r
  let o1 ←
    feelite.core.option.Option.and_then
      feelite.P.Insts.CoreOpsFunctionFnOnceTupleU32OptionPowerExponent o
      feelite.feelite_decnum.rounded_power.PowerExponent.new
  let r1 ← core.option.Option.ok_or o1 feelite.eval.numeric.PowerDomainError.InvalidExponent
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | .Continue val => .ok (.Ok (.Nonzero val (decide (v < 0#i64))))
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      feelite.eval.numeric.IntegerExponent
      (core.convert.FromSame feelite.eval.numeric.PowerDomainError) residual

private theorem nonzero_spec (std : ExponentContracts) (v : I64) :
    (1 ≤ v.val.natAbs ∧ v.val.natAbs ≤ 999999999 →
      ∃ m : U32, nonzero v = .ok (.Ok (.Nonzero m (decide (v < 0#i64)))) ∧
        m.val = v.val.natAbs) ∧
    (¬ (1 ≤ v.val.natAbs ∧ v.val.natAbs ≤ 999999999) →
      nonzero v = .ok (.Err .InvalidExponent)) := by
  obtain ⟨m, abs_run, abs_val⟩ := std.unsignedAbsHolds v
  have converted : ∀ r : core.result.Result U32 core.num.error.TryFromIntError,
      feelite.core.result.Result.ok r = okModel r := fun r => std.okHolds r
  have chained : ∀ o : Option U32,
      feelite.core.option.Option.and_then
          feelite.P.Insts.CoreOpsFunctionFnOnceTupleU32OptionPowerExponent o
          feelite.feelite_decnum.rounded_power.PowerExponent.new =
        andThenModel feelite.P.Insts.CoreOpsFunctionFnOnceTupleU32OptionPowerExponent o
          feelite.feelite_decnum.rounded_power.PowerExponent.new :=
    fun o => std.andThenHolds _ o _
  unfold nonzero
  simp only [abs_run, bind_ok]
  by_cases fits : m.val < 2 ^ 32
  · obtain ⟨n, narrow_run, n_val⟩ := (std.narrowHolds m).1 fits
    simp only [narrow_run, bind_ok, converted, okModel, chained, andThenModel,
      feelite.P.Insts.CoreOpsFunctionFnOnceTupleU32OptionPowerExponent.call_once, new_eq std n]
    by_cases range : 1 ≤ n.val ∧ n.val ≤ 999999999
    · rw [ite_eq_left range]
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      refine ⟨fun _ => ⟨n, rfl, by omega⟩, fun outside => absurd (by omega) outside⟩
    · rw [ite_eq_right range]
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨fun inside => absurd (by omega) range, fun _ => trivial⟩
  · obtain ⟨error, narrow_run⟩ := (std.narrowHolds m).2 (Nat.not_lt.mp fits)
    simp only [narrow_run, bind_ok, converted, okModel, chained, andThenModel,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine ⟨fun inside => ?_, fun _ => trivial⟩
    have : m.val ≤ 999999999 := by omega
    exact absurd (by omega) fits

theorem holds : BoundaryFinalStatementTypes.exponent := by
  intro integers std exponent reads
  let decimal := (RestatementView.stored exponent).1
  have operand := BoundaryFinalStatementTypes.operand_of_search
    integers.rPositionHolds exponent (fun notNarrow => reads.resolve_left notNarrow)
  have run := IntegerProjectionProofs.fixedI64_holds integers decimal
  have allowed := (IntegerProjectionSpecEquivalence.fixedI64_allowed_iff decimal _).1 rfl
  unfold ExponentAt
  rw [show value (RestatementView.stored exponent) = IntegerProjectionSpecIndependent.value decimal from (value_eq _).symm]
  obtain ⟨ref, refRun⟩ := BoundaryFinalStatementTypes.operand_returns integers.rPositionHolds decimal
  have kernel : feelite.feelite_decnum.fixed_index.fixed_i64 ref = .ok (IntegerProjectionSpec.requiredFixedI64 decimal) := by
    have refRun' : IntegerProjectionSpec.operand decimal = .ok ref := refRun
    simpa only [refRun', Std.bind_ok] using run
  have read : feelite.number.Number.exact_operand_ref exponent = .ok ref :=
    operand.trans refRun
  simp only [feelite.eval.numeric.integer_power_exponent, read, kernel, Std.bind_ok]
  generalize IntegerProjectionSpec.requiredFixedI64 decimal = required at allowed ⊢
  cases required with
  | Integer v =>
    dsimp (config := { failIfUnchanged := false }) only
    have integer : IntegerProjectionSpecIndependent.value decimal = (v.val : ℚ) := allowed
    have same : ∀ {k : ℤ}, IntegerProjectionSpecIndependent.value decimal = k → k = v.val :=
      fun found => Int.cast_injective (α := ℚ) (found.symm.trans integer)
    obtain ⟨inside, outside⟩ := nonzero_spec std v
    by_cases zero : v = 0#i64
    · subst zero
      refine ⟨fun _ => rfl, fun k found nonzero _ => absurd (same found) nonzero,
        fun k found large => ?_, fun none => absurd integer (none _)⟩
      rw [same found] at large
      exact absurd large (by decide)
    · have value_nonzero : v.val ≠ 0 := fun h => zero (by scalar_tac)
      have sign : decide (v < 0#i64) = decide (v.val < 0) := by
        rw [decide_eq_decide]
        scalar_tac
      refine ⟨fun zero' => ?_, fun k found _ bound => ?_, fun k found large => ?_,
        fun none => absurd integer (none _)⟩
      · have := same (k := 0) (by simpa using zero')
        exact absurd this.symm value_nonzero
      · have at_k := same found
        subst at_k
        rw [Int.abs_eq_natAbs] at bound
        obtain ⟨m, computed, magnitude⟩ := inside ⟨by omega, by omega⟩
        split
        · contradiction
        · exact ⟨m, sign ▸ computed, by rw [magnitude, Int.abs_eq_natAbs]⟩
      · have at_k := same found
        subst at_k
        rw [Int.abs_eq_natAbs] at large
        split
        · contradiction
        · exact outside (by omega)
  | Fractional =>
    have none : ∀ k : ℤ, IntegerProjectionSpecIndependent.value decimal ≠ k :=
      fun k found => allowed ⟨k, found⟩
    exact ⟨fun zero => absurd (by simpa using zero) (none 0),
      fun k found _ _ => absurd found (none k), fun k found _ => absurd found (none k),
      fun _ => rfl⟩
  | Range =>
    obtain ⟨_, outside⟩ := allowed
    have within : ∀ k : ℤ, IntegerProjectionSpecIndependent.value decimal = k → |k| ≤ 999999999 →
        False := by
      intro k found bound
      refine outside ?_
      rw [found]
      have low : (IntegerProjectionSpecIndependent.i64Min : ℤ) ≤ k := by
        have := abs_le.mp bound
        unfold IntegerProjectionSpecIndependent.i64Min
        omega
      have high : k ≤ (IntegerProjectionSpecIndependent.i64Max : ℤ) := by
        have := abs_le.mp bound
        unfold IntegerProjectionSpecIndependent.i64Max
        omega
      exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
    exact ⟨fun zero => (within 0 (by simpa using zero) (by decide)).elim,
      fun k found _ bound => (within k found bound).elim, fun _ _ _ => rfl, fun _ => rfl⟩

end Feelite.BoundaryExponentProof
