import DivisionEntry
import DivisionQuantum
import DivisionQuantumScalarWidth

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionQuantumScalarWidth
open feelite_decnum feelite_decnum.fixed_division

def directedKind (floor : Bool) : CompactDivisionKind :=
  if floor then .Floor else .Ceil

def directedAway (floor negative : Bool) : Bool :=
  if floor then negative else !negative

theorem directed_matches_required (floor negative : Bool) (x : ℚ) :
    directedMagnitude (directedAway floor negative) negative x =
      requiredValue (directedKind floor) (if negative then -x else x) := by
  cases floor <;> cases negative <;>
    simp [directedMagnitude, directedAway, directedKind, requiredValue,
      rat_floor_as_int, rat_ceil_as_int, Int.ceil_neg, Int.floor_neg]

theorem kernel_round_adapter {W : Type} (inst : wide.DivisionCoefficient W)
    (r : ScalarQuantumResult W) (mode : wide.QuantumRounding) (negative : Bool) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        wide.finish_rounded_quantum inst val mode negative
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          fixed_exact.normalized.ExactDecimal (core.convert.FromSame CompactDivisionError) residual) =
    (match r with
      | .Ok packet => wide.finish_rounded_quantum inst packet mode negative
      | .Err error => .ok (.Err error)) := by
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    Std.bind_ok, Std.bind_tc_eq, core.convert.FromSame.from]

theorem kernel_round_bind {W : Type} (inst : wide.DivisionCoefficient W)
    (computation : Result (ScalarQuantumResult W)) (mode : wide.QuantumRounding)
    (negative : Bool) :
    (do
      let r ← computation
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        wide.finish_rounded_quantum inst val mode negative
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          fixed_exact.normalized.ExactDecimal (core.convert.FromSame CompactDivisionError) residual) =
    (do
      let r ← computation
      match r with
      | .Ok packet => wide.finish_rounded_quantum inst packet mode negative
      | .Err error => .ok (.Err error)) :=
  congrArg (Std.bind computation) (funext fun r => kernel_round_adapter inst r mode negative)

noncomputable def roundedDispatch (a b : fixed_exact.normalized.ExactDecimalRef)
    (delta quantum : I128) (mode : wide.QuantumRounding) (negative : Bool) : Result RawDivisionResult := do
  let width ← selectWidth a b delta quantum
  match width with
  | .Word =>
    let n ← payload.read_u64 a.coefficient
    let d ← payload.read_u64 b.coefficient
    wide.rounded U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n d delta quantum mode negative
  | .DoubleWord =>
    let n ← payload.read_u128 a.coefficient
    let d ← payload.read_u128 b.coefficient
    wide.rounded U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n d delta quantum mode negative
  | .EightWords =>
    let n ← payload.read_uint256 a.coefficient
    let d ← payload.read_uint256 b.coefficient
    wide.rounded Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient n d delta quantum mode negative

theorem rounded_dispatch (c : Contracts) (a b : FixedExactDecimal)
    (ha : exactValue a ≠ 0) (hb : exactValue b ≠ 0)
    (delta quantum : I128) (mode : wide.QuantumRounding) (negative : Bool)
    (dl : -(2 ^ 64 - 1) ≤ delta.val) (dh : delta.val ≤ 2 ^ 64 - 1)
    (ql : -38 ≤ quantum.val) (qh : quantum.val ≤ 0)
    (target : ℚ) (rounds : RoundAt mode quantum.val negative
      (scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) delta.val false) target) :
    ∃ x y out, operand a = .ok x ∧ operand b = .ok y ∧
      x.is_zero = .ok false ∧ y.is_zero = .ok false ∧
      x.parts = .ok (x.coefficient, a.exponent, a.negative) ∧
      y.parts = .ok (y.coefficient, b.exponent, b.negative) ∧
      roundedDispatch x y delta quantum mode negative = .ok out ∧
      roundedAt (tickCapacity mode) quantum.val
        (if negative then -scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) delta.val false
         else scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) delta.val false) target out := by
  obtain ⟨x, ax, xRun, xExp, xNeg, xBits, xPositive, xLe, xVal, xLower, xUpper, xBitsLe⟩ :=
    operand_width c a ha
  obtain ⟨y, bys, yRun, yExp, yNeg, yBits, yPositive, yLe, yVal, yLower, yUpper, _⟩ :=
    operand_width c b hb
  have shiftBounds : I128.min ≤ delta.val - quantum.val ∧ delta.val - quantum.val ≤ I128.max := by
    rw [I128.min_eq, I128.max_eq]
    omega
  obtain ⟨width, chosen, admits⟩ :=
    select_width x y delta quantum ax bys xBits yBits (xVal.symm ▸ xUpper)
      (yVal.symm ▸ yUpper) xBitsLe shiftBounds
  have xZero : x.is_zero = .ok false := by
    unfold fixed_exact.normalized.ExactDecimalRef.is_zero core.slice.Slice.is_empty
    simp [Slice.length, Nat.ne_of_gt xPositive]
  have yZero : y.is_zero = .ok false := by
    unfold fixed_exact.normalized.ExactDecimalRef.is_zero core.slice.Slice.is_empty
    simp [Slice.length, Nat.ne_of_gt yPositive]
  have xPart : x.parts = .ok (x.coefficient, a.exponent, a.negative) := by
    rw [← xExp, ← xNeg]; rfl
  have yPart : y.parts = .ok (y.coefficient, b.exponent, b.negative) := by
    rw [← yExp, ← yNeg]; rfl
  have nPositive : 0 < coefficientValue a.coefficient :=
    Nat.pos_of_ne_zero ((exactValue_zero_iff a).not.mp ha)
  have dPositive : 0 < coefficientValue b.coefficient :=
    Nat.pos_of_ne_zero ((exactValue_zero_iff b).not.mp hb)
  have fits_n {cap : Nat} (fits : wordsValue x.coefficient.val *
      10 ^ (delta.val - quantum.val).toNat < cap) : wordsValue x.coefficient.val < cap :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans_lt fits
  refine ⟨x, y, ?_⟩
  have computation :
      ∃ out, roundedDispatch x y delta quantum mode negative = .ok out ∧
        roundedAt (tickCapacity mode) quantum.val
          (if negative then -scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) delta.val false
           else scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) delta.val false) target out := by
    simp only [roundedDispatch, chosen, Std.bind_ok]
    cases width with
    | Word =>
      obtain ⟨shift, nFit, dFit⟩ := admits
      have xLen : x.coefficient.val.length ≤ 1 := words_length_le (xVal.symm ▸ xLower) (fits_n nFit)
      have yLen : y.coefficient.val.length ≤ 1 := words_length_le (yVal.symm ▸ yLower) dFit
      obtain ⟨n, nr, nv⟩ := read_u64_correct x.coefficient xPositive xLen
      obtain ⟨d, dr, dv⟩ := read_u64_correct y.coefficient yPositive yLen
      have nx := nv.trans xVal
      have dy := dv.trans yVal
      have domain : InScalarQuantumDomain 64 n.val d.val delta.val quantum.val :=
        ⟨nx.symm ▸ nPositive, dy.symm ▸ dPositive, dl, dh, ql, qh, shift, nv.symm ▸ nFit, dv.symm ▸ dFit⟩
      obtain ⟨out, run, post⟩ := rounded_word_correct c n d delta quantum mode negative domain target
        (by rwa [nx, dy])
      exact ⟨out, by simp only [nr, dr, Std.bind_ok, run], by rwa [nx, dy] at post⟩
    | DoubleWord =>
      obtain ⟨shift, nFit, dFit⟩ := admits
      have xLen : x.coefficient.val.length ≤ 2 := words_length_le (xVal.symm ▸ xLower) (fits_n nFit)
      have yLen : y.coefficient.val.length ≤ 2 := words_length_le (yVal.symm ▸ yLower) dFit
      obtain ⟨n, nr, nv⟩ := read_u128_correct x.coefficient xPositive xLen
      obtain ⟨d, dr, dv⟩ := read_u128_correct y.coefficient yPositive yLen
      have nx := nv.trans xVal
      have dy := dv.trans yVal
      have domain : InScalarQuantumDomain 128 n.val d.val delta.val quantum.val :=
        ⟨nx.symm ▸ nPositive, dy.symm ▸ dPositive, dl, dh, ql, qh, shift, nv.symm ▸ nFit, dv.symm ▸ dFit⟩
      obtain ⟨out, run, post⟩ := rounded_double_word_correct c n d delta quantum mode negative domain target
        (by rwa [nx, dy])
      exact ⟨out, by simp only [nr, dr, Std.bind_ok, run], by rwa [nx, dy] at post⟩
    | EightWords =>
      obtain ⟨n, nr, nv⟩ := read_uint256_correct x.coefficient xLe
      obtain ⟨d, dr, dv⟩ := read_uint256_correct y.coefficient yLe
      have nx := nv.trans xVal
      have dy := dv.trans yVal
      have domain : InQuantumDomain n d delta.val quantum.val :=
        ⟨nx.symm ▸ nPositive, dy.symm ▸ dPositive, dl, dh, ql, qh⟩
      obtain ⟨out, run, post⟩ := quantum_quotient_correct c n d delta quantum domain mode negative target
        (by rwa [nx, dy])
      refine ⟨out, ?_, by rwa [nx, dy] at post⟩
      simp only [nr, dr, Std.bind_ok]
      obtain ⟨packet, packetRun, _⟩ := c.2.quantum n d delta quantum domain
      change wide.quantum_quotient Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
        n d delta quantum = .ok packet at packetRun
      simp only [wide.rounded, packetRun, Std.bind_ok]
      simp only [packetRun, Std.bind_tc_eq, Std.bind_ok] at run
      have bind := kernel_round_bind Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
        (wide.quantum_quotient Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
          n d delta quantum) mode negative
      simp only [packetRun, Std.bind_tc_eq, Std.bind_ok] at bind
      exact bind.trans (by cases packet <;> exact run)
  obtain ⟨out, run, post⟩ := computation
  exact ⟨out, xRun, yRun, xZero, yZero, xPart, yPart, run, post⟩

theorem unsigned_ratio_relation (a b : FixedExactDecimal) (delta : I128)
    (hd : delta.val = a.exponent.val - b.exponent.val) :
    exactValue a / exactValue b = (if a.negative != b.negative then
      -scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) delta.val false
      else scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) delta.val false) := by
  rw [hd, quotient_value]
  cases a.negative <;> cases b.negative <;>
    simp [scaledRatio, signedCoefficient, neg_mul]

def roundedQuotient (kind : CompactDivisionKind) (q : ℚ) (r : RawDivisionResult) : Prop :=
  (outsideRoundingRange kind q → r = .Err .Unrepresentable) ∧
  (¬ outsideRoundingRange kind q → RoundedResultFor (requiredValue kind q) r)

theorem within_zero (kind : CompactDivisionKind) : ¬ outsideRoundingRange kind 0 := by
  cases kind <;> simp only [outsideRoundingRange, requiredValue_zero, exceedsTicks, ne_eq,
    not_true_eq_false, false_and, not_false_eq_true]

theorem rounded_nonzero_allowed (a b : FixedExactDecimal) (kind : CompactDivisionKind)
    (inexactKind : kind = .Floor ∨ kind = .Ceil ∨ ∃ s, kind = .HalfEven s)
    (hb : exactValue b ≠ 0) (r : RawDivisionResult)
    (post : roundedQuotient kind (exactValue a / exactValue b) r) :
    checkedQuotient a b kind (resultView r) ∧
      (∀ stored, r = .Ok stored →
        NormalizationTrace (requiredValue kind (exactValue a / exactValue b)) r) := by
  refine ⟨⟨fun large => congrArg resultView (post.1 large), fun small => ?_⟩, fun stored ok => ?_⟩
  case refine_2 =>
    have small : ¬ outsideRoundingRange kind (exactValue a / exactValue b) := by
      intro large
      rw [post.1 large] at ok
      contradiction
    exact (post.2 small).2 stored ok
  have allowed := (post.2 small).1
  have hk : HasRequiredFiniteQuotient kind (exactValue a / exactValue b) := by
    rcases inexactKind with rfl | rfl | ⟨_, rfl⟩ <;> trivial
  cases r with
  | Ok stored => exact ⟨hb, hk, allowed⟩
  | Err err =>
    cases err with
    | Unrepresentable => exact ⟨hb, hk, allowed⟩
    | ZeroDivisor | NonTerminating => exact False.elim allowed

theorem divide_fixed_directed_nonzero (c : Contracts) (a b : FixedExactDecimal) (floor : Bool)
    (ha : exactValue a ≠ 0) (hb : exactValue b ≠ 0) :
    ∃ r, run a b (directedKind floor) = .ok r ∧
      roundedQuotient (directedKind floor) (exactValue a / exactValue b) r := by
  obtain ⟨d, hd, de, dl, dh⟩ := delta_checked a.exponent b.exponent
  let neg := a.negative != b.negative
  let away := directedAway floor neg
  let mode := directedMode away
  let target := requiredValue (directedKind floor) (exactValue a / exactValue b)
  let absValue := scaledRatio (coefficientValue a.coefficient) (coefficientValue b.coefficient) d.val false
  have ht : target = directedMagnitude away neg absValue := by
    change requiredValue (directedKind floor) (exactValue a / exactValue b) = _
    rw [directed_matches_required, unsigned_ratio_relation a b d de]
  have round : RoundAt mode (0#i128).val neg absValue target := by
    rw [ht]
    exact directed_roundAt away neg absValue
  obtain ⟨x, y, r, xRun, yRun, xZero, yZero, xPart, yPart, hrun, hpost⟩ :=
    rounded_dispatch c a b ha hb d 0#i128 mode neg dl dh (by decide) (by decide) target round
  have rel := unsigned_ratio_relation a b d de
  have width : tickCapacity mode = capacity := by
    unfold mode directedMode
    cases away <;> rfl
  rw [width, ← rel] at hpost
  refine ⟨r, ?_, ?post⟩
  case post => cases floor <;> exact hpost
  simp only [run, withOperands, xRun, yRun, Std.bind_ok, wide.divide_fixed,
    xZero, yZero, xPart, yPart, Bool.false_eq_true, ite_false, Std.lift]
  cases floor <;> simp only [directedKind, ite_true, Bool.false_eq_true, ite_false] <;>
    simp only [Std.uncurry_apply_pair] <;> cases sign : (a.negative != b.negative) <;>
    simp only [directedAway, directedMode, away, mode, neg, sign, hd,
      Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
      roundedDispatch, selectWidth, Std.bind_assoc, Std.bind_ok,
      U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read,
      U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read,
      Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.read] at hrun ⊢ <;>
    convert hrun using 1

end Feelite.DivisionProof
