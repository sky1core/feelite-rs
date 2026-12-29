import DecimalModuloPadding

namespace Feelite.ModuloNormalize

open Aeneas Aeneas.Std
open DecimalModuloPremises
open feelite_decnum
open feelite_decnum.fixed_exact.normalized

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem normalize_in_range {C : Type} (inst : Normalization C) (magnitude : C → Nat)
    (toI64 : I128ToI64Contract feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from)
    (zero : ∀ c, inst.is_zero c = .ok (decide (magnitude c = 0)))
    (strip : ∀ c limit, 0 < magnitude c →
      ∃ (n : U128) (removed : U32) (increment : I128),
        inst.strip c limit = .ok (.Ok (.Narrow n, increment)) ∧
        increment.val = (removed.val : Int) ∧
        removed.val ≤ (DecimalModuloProof.scalarStripLimit limit).val ∧ magnitude c = n.val * 10 ^ removed.val) :
    NormalizePremise magnitude (fixed_exact.normalized.normalize inst) := by
  intro c e negative domain
  by_cases z : magnitude c = 0
  · refine ⟨.Ok (.Narrow ⟨0#u128, 0#i64, false⟩), ?_, ?_, trivial⟩
    · unfold fixed_exact.normalized.normalize
      try unfold _root_.feelite_decnum.fixed_exact.normalized.normalize
      simp only [zero, z, decide_true, Std.bind_ok, ite_true]
      all_goals with_unfolding_all rfl
    · cases negative <;> simp [NormalizationObservation, normalizationValue, z,
        DecimalModuloSpec.exactValue, narrow_value, DecimalModuloSpec.decimalValue]
  have nonzero : inst.is_zero c = .ok false := by simp [zero, z]
  let max := core.convert.num.FromI128I64.from core.num.I64.MAX
  have maxVal : max.val = 2 ^ 63 - 1 := core.convert.num.FromI128I64.from_val_eq _
  have below : ¬ max < e := by
    change ¬ max.val < e.val
    have := domain.2
    omega
  obtain ⟨delta, sub, deltaVal⟩ := DecimalModuloProof.checked
    (IScalar.sub_spec (x := max) (y := e)
      (by rw [IScalar.min_I128_eq, maxVal]; obtain ⟨_, _⟩ := domain; omega)
      (by rw [IScalar.max_I128_eq, maxVal]; obtain ⟨_, _⟩ := domain; omega))
  have limitVal : ((DecimalModuloProof.scalarStripLimit delta).val : Int) = max.val - e.val := by
    unfold DecimalModuloProof.scalarStripLimit
    rw [IScalar.hcast_val_eq]
    change ((((core.cmp.impls.OrdI128.min delta (UScalar.hcast .I128 core.num.U64.MAX)).val %
      (2 ^ 64)).toNat : Nat) : Int) = (max.val - e.val : Int)
    rw [core.cmp.impls.OrdI128.min_val, deltaVal,
      show (UScalar.hcast .I128 core.num.U64.MAX).val = 2 ^ 64 - 1 by decide,
      min_eq_left, Int.emod_eq_of_lt, Int.toNat_of_nonneg]
    all_goals obtain ⟨_, _⟩ := domain; omega
  obtain ⟨n, removed, increment, run, removedVal, bound, relation⟩ :=
    strip c delta (Nat.pos_of_ne_zero z)
  have nNonzero : n ≠ 0#u128 := by
    intro h
    apply z
    simp [relation, h, show (0#u128).val = 0 from rfl]
  obtain ⟨ex, add, exVal⟩ := DecimalModuloProof.checked
    (IScalar.add_spec (x := e) (y := increment)
      (by rw [IScalar.min_I128_eq, removedVal]; obtain ⟨_, _⟩ := domain; omega)
      (by rw [IScalar.max_I128_eq, removedVal]; obtain ⟨_, _⟩ := domain; omega))
  rw [removedVal] at exVal
  have fits : FitsI64 ex.val := by
    obtain ⟨_, _⟩ := domain
    constructor <;> omega
  obtain ⟨stored, cast, storedVal⟩ := (toI64 ex).1 fits
  change feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from ex = _ at cast
  refine ⟨.Ok (.Narrow ⟨n, stored, negative⟩), ?_, ?_, trivial⟩
  · unfold fixed_exact.normalized.normalize
    try unfold _root_.feelite_decnum.fixed_exact.normalized.normalize
    simp only [nonzero, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Std.lift]
    rw [show core.convert.num.FromI128I64.from core.num.I64.MAX = max from rfl, ite_eq_right below]
    simp only [sub, Std.bind_ok, run, core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair,
      add, core.result.Result.map_err]
    first
    | rw [cast]
    | have cast' :
          _root_.feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from ex =
            .ok (.Ok stored) := by with_unfolding_all exact cast
      rw [cast']
    simp only [Std.bind_ok]
    first
    | unfold StoredCoefficient.decimal
      try unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal
    | unfold _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal
    dsimp only
    split
    · contradiction
    · simp only [Std.bind_ok]
  · change DecimalModuloSpec.exactValue (DecimalModuloSpec.toFixed (.Narrow ⟨n, stored, negative⟩)) = _
    unfold DecimalModuloSpec.exactValue normalizationValue
    rw [narrow_value]
    change DecimalModuloSpec.decimalValue (if negative then -(n.val : Int) else n.val) stored.val =
      DecimalModuloSpec.decimalValue (if negative then -(magnitude c : Int) else magnitude c) e.val
    rw [storedVal, exVal, relation]
    exact (DecimalModuloProof.decimalValue_remove n.val removed.val e.val negative).symm

theorem normalize64Holds
    (widen : ∀ x, ∃ y, feelite_decnum.I128.Insts.CoreConvertFromU32.from x = .ok y ∧
      y.val = (x.val : Int))
    (toI64 : I128ToI64Contract feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from) :
    NormalizePremise (fun n : U64 => n.val)
      (fixed_exact.normalized.normalize U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization) := by
  apply normalize_in_range _ _ toI64
  · intro c
    with_unfolding_all change Result.ok (decide (c = 0#u64)) = _
    congr 1
    apply decide_eq_decide.mpr
    exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq (j := 0#u64) h⟩
  · intro c limit positive
    obtain ⟨⟨out, removed⟩, run, bound, relation, _⟩ := DecimalModuloProof.strip_u64_correct c (DecimalModuloProof.scalarStripLimit limit) positive
    obtain ⟨i, hi, iv⟩ := widen removed
    refine ⟨core.convert.num.FromU128U64.from out, removed, i, ?_, iv, bound, ?_⟩
    · change U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip c limit = _
      simp [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
        U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
        U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, run,
        Std.bind_ok, Std.uncurry_apply_pair, Std.lift,
        show IScalar.hcast .U64
          (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) =
            DecimalModuloProof.scalarStripLimit limit from rfl,
        feelite_decnum.I128.Insts.CoreConvertFromU64.from, hi]
    · simpa only [core.convert.num.FromU128U64.from_val_eq] using relation

theorem normalize128Holds
    (widen : ∀ x, ∃ y, feelite_decnum.I128.Insts.CoreConvertFromU32.from x = .ok y ∧
      y.val = (x.val : Int))
    (zeros : TrailingZerosContract feelite_decnum.core.num.U64.trailing_zeros)
    (toI64 : I128ToI64Contract feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from) :
    NormalizePremise (fun n : U128 => n.val)
      (fixed_exact.normalized.normalize U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization) := by
  apply normalize_in_range _ _ toI64
  · intro c
    with_unfolding_all change Result.ok (decide (c = 0#u128)) = _
    congr 1
    apply decide_eq_decide.mpr
    exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq (j := 0#u128) h⟩
  · intro c limit positive
    obtain ⟨⟨out, removed⟩, run, observation⟩ :=
      DecimalModuloProof.strip_u128_correct zeros c (DecimalModuloProof.scalarStripLimit limit) positive
    obtain ⟨i, hi, iv⟩ := widen removed
    refine ⟨out, removed, i, ?_, iv, observation.bound, observation.value⟩
    change U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip c limit = _
    simp [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
      U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
      U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, run,
      Std.bind_ok, Std.uncurry_apply_pair, Std.lift,
      show IScalar.hcast .U64
        (core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)) =
          DecimalModuloProof.scalarStripLimit limit from rfl,
      feelite_decnum.I128.Insts.CoreConvertFromU64.from, hi, core.convert.FromSame.from]

end Feelite.ModuloNormalize
