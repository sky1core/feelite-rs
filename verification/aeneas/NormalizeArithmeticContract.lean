import NormalizeDivisionReference.NormalizeModel
import ExactArithmeticStd
import ExactDecimalArithmeticPremises

namespace Feelite.NormalizeArithmeticContract
open Aeneas Aeneas.Std

private def convertFixed (d : DivisionSpec.FixedExactDecimal) :
    feelite_decnum.fixed_exact.normalized.FixedExactDecimal :=
  ⟨d.coefficient, d.exponent, d.negative⟩

def convertProved : DivisionCorePremises.NormalizeResult → ExactDecimalArithmeticSpec.RawResult
  | .Ok (.Narrow d) => .Ok (.Narrow ⟨d.coefficient, d.exponent, d.negative⟩)
  | .Ok (.Wide d) => .Ok (.Wide (convertFixed d))
  | .Err .Unrepresentable => .Err .Unrepresentable

theorem decimalsSame (c e : Int) : DivisionSpec.decimalValue c e = ExactDecimalArithmeticSpec.decimalValue c e :=
  DivisionProof.decimalValue_eq c e

theorem wordsSame (words : List U64) :
    DivisionCorePremises.wordsValue words = ExactDecimalArithmeticCanonical.Words.wordsValue words := rfl

theorem capacitySame (v : ℚ) : DivisionSpec.FitsStorage v ↔ ExactDecimalArithmeticSpec.FitsStorage v := by
  constructor
  · rintro ⟨c, e, cap, ⟨low, high⟩, value⟩
    exact ⟨c, e, cap, low, high, by rwa [← decimalsSame]⟩
  · rintro ⟨c, e, cap, low, high, value⟩
    exact ⟨c, e, cap, ⟨low, high⟩, by rwa [decimalsSame]⟩

private theorem fixedCorrect (v : ℚ) (d : DivisionSpec.FixedExactDecimal)
    (value : DivisionSpec.exactValue d = v) (form : DivisionCorePremises.Canonical d) :
    ExactDecimalArithmeticPremises.Correct v (.Ok (convertFixed d)) := by
  refine ⟨?_, ⟨form.zero, ?_⟩⟩
  · unfold DivisionSpec.exactValue at value
    rw [decimalsSame] at value
    exact value
  · intro nonzero exponent divisor
    have natFactor : 10 ∣ DivisionSpec.coefficientValue d.coefficient := by
      change (10 : Nat) ∣ DivisionSpec.coefficientValue d.coefficient at divisor
      exact divisor
    exact form.reduced nonzero exponent natFactor

theorem resultCorrect (v : ℚ) (r : DivisionCorePremises.NormalizeResult)
    (h : DivisionCorePremises.NormalizeObservation v r) :
    ExactDecimalArithmeticPremises.Correct v (ExactDecimalArithmeticSpec.resultView (convertProved r)) := by
  cases r with
  | Ok d =>
    have correct := fixedCorrect v (DivisionSpec.toFixed d) h.1 h.2
    cases d <;> exact correct
  | Err error =>
    cases error
    exact ⟨fun fits => h ((DivisionProof.stored_iff_fits _).2 ((capacitySame _).2 fits)), trivial⟩

theorem resultWidth (r : DivisionCorePremises.NormalizeResult) (width : DivisionCorePremises.WidthCanonical r) :
    ExactDecimalArithmeticPremises.WidthCanonical (convertProved r) := by
  cases r with
  | Ok d => cases d <;> exact width
  | Err error => cases error; exact trivial

theorem normalization_fromReference {C D : Type}
    {f : ExactDecimalArithmeticPremises.NormalizeFn C} {g : DivisionCorePremises.NormalizeFn D}
    {magnitude : C → Nat} {refMagnitude : D → Nat} {input : C → Prop}
    (toReference : C → D)
    (reference : DivisionCorePremises.NormalizePremise refMagnitude g)
    (magnitude_eq : ∀ c, input c → refMagnitude (toReference c) = magnitude c)
    (sameRun : ∀ c e negative, input c →
      f c e negative = Std.bind (g (toReference c) e negative) (fun r => .ok (convertProved r))) :
    ExactDecimalArithmeticPremises.NormalizePremise f magnitude input := by
  have observed : ∀ c e negative, input c → -(2 ^ 64 : Int) ≤ e.val → e.val ≤ 2 ^ 64 →
      ∃ r, f c e negative = .ok r ∧
        ExactDecimalArithmeticPremises.Correct (ExactDecimalArithmeticPremises.normalizationValue magnitude c e negative) (ExactDecimalArithmeticSpec.resultView r) ∧
        ExactDecimalArithmeticPremises.WidthCanonical r := by
    intro c e negative hc lo hi
    have domain : DivisionCorePremises.InNormalizeDomain e := by
      unfold DivisionCorePremises.InNormalizeDomain
      omega
    obtain ⟨r, run, value⟩ := reference.valueOrUnrepresentable (toReference c) e negative domain
    have q : DivisionCorePremises.normalizeInputValue (refMagnitude (toReference c)) e negative =
        ExactDecimalArithmeticPremises.normalizationValue magnitude c e negative := by
      unfold DivisionCorePremises.normalizeInputValue ExactDecimalArithmeticPremises.normalizationValue ExactDecimalArithmeticPremises.signed
      rw [magnitude_eq c hc, decimalsSame]
    refine ⟨convertProved r, ?_, resultCorrect _ r (q ▸ value),
      resultWidth r (reference.widthCanonical _ _ _ _ domain run)⟩
    rw [sameRun c e negative hc, run, Std.bind_ok]
  constructor
  · intro c e neg hc lo hi
    obtain ⟨r, run, value, _⟩ := observed c e neg hc lo hi
    exact ⟨r, run, value⟩
  · intro c e neg r hc lo hi run
    obtain ⟨expected, eq, _, width⟩ := observed c e neg hc lo hi
    exact Result.ok_injective (eq.symm.trans run) ▸ width

open feelite_decnum.fixed_exact.normalized (Normalization StoredCoefficient)

local notation "RefNormalization" => NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.Normalization
local notation "RefStored" => NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.StoredCoefficient
local notation "RefError" => NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.FixedExactError
local notation "RefExact" => NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.ExactDecimal
local notation "refNormalize" => NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.normalize
local notation "ActError" => feelite_decnum.fixed_exact.normalized.FixedExactError

private def refStored : StoredCoefficient → RefStored
  | .Narrow n => .Narrow n
  | .Wide n => .Wide n

private def refResult {A B : Type} (f : A → B) :
    core.result.Result A ActError → core.result.Result B RefError
  | .Ok a => .Ok (f a)
  | .Err .Unrepresentable => .Err .Unrepresentable

def referenceInst {C : Type} (d : Normalization C) : RefNormalization C where
  is_zero := d.is_zero
  pad := fun c k => Std.bind (d.pad c k) (fun r => .ok (refResult refStored r))
  strip := fun c k => Std.bind (d.strip c k) (fun r => .ok (refResult (fun (v, n) => (refStored v, n)) r))

set_option linter.unusedTactic false in
private theorem mapDecimal (v : StoredCoefficient) (e : I64) (n : Bool) :
    Std.bind (NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal
      (refStored v) e n) (fun r => .ok (convertProved (.Ok r))) =
      Std.bind (StoredCoefficient.decimal v e n) (fun r => .ok (.Ok r)) := by
  delta NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal
    StoredCoefficient.decimal
  try delta _root_.feelite_decnum.fixed_exact.normalized.StoredCoefficient.decimal
  cases v with
  | Wide x =>
    simp only [refStored, Std.bind_ok, convertProved]
    rfl
  | Narrow x =>
    simp only [refStored]
    split <;> simp only [Std.bind_ok] <;> with_unfolding_all rfl

private theorem castU64Same :
    NormalizeDivisionReference.feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from =
      feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from := rfl

private theorem castI64Same :
    NormalizeDivisionReference.feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from =
      feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from := rfl

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 800000 in
theorem normalizeSame {C : Type} (d : Normalization C) (c : C) (exponent : I128) (negative : Bool) :
    Std.bind (refNormalize (referenceInst d) c exponent negative) (fun r => .ok (convertProved r)) =
      feelite_decnum.fixed_exact.normalized.normalize d c exponent negative := by
  delta NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.normalize
    feelite_decnum.fixed_exact.normalized.normalize
  try delta _root_.feelite_decnum.fixed_exact.normalized.normalize
  simp only [referenceInst, Std.bind_assoc, Std.bind_ok, Std.lift, castU64Same, castI64Same]
  congr 1
  funext zero
  cases zero
  · simp only [Bool.false_eq_true, ite_false]
    split
    · simp only [Std.bind_assoc]
      congr 1
      funext offset
      congr 1
      funext converted
      cases converted with
      | Err _ =>
        simp only [core.result.Result.map_err]
        try delta NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.normalize.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
        try delta feelite_decnum.fixed_exact.normalized.normalize.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
        try delta _root_.feelite_decnum.fixed_exact.normalized.normalize.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_eq, Std.bind_ok, convertProved]
      | Ok places =>
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          Std.bind_ok, Std.bind_assoc]
        congr 1
        funext pad
        cases pad with
        | Err err =>
          cases err
          simp [refResult, Std.bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Std.bind_tc_eq, convertProved]
        | Ok coefficient =>
          simp only [refResult, Std.bind_ok, Std.bind_assoc]
          first
          | with_unfolding_all exact mapDecimal coefficient core.num.I64.MAX negative
          | simpa only [Std.uncurry_apply_pair, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] using
              mapDecimal coefficient core.num.I64.MAX negative
    · simp only [Std.bind_assoc]
      congr 1
      funext distance
      congr 1
      funext strip
      cases strip with
      | Err err =>
        cases err
        simp only [refResult, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_eq, Std.bind_ok, convertProved]
      | Ok data =>
        obtain ⟨coefficient, removed⟩ := data
        simp only [refResult, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          Std.bind_assoc, Std.uncurry_apply_pair]
        congr 1
        funext corrected
        congr 1
        funext converted
        cases converted with
        | Err _ =>
          simp only [core.result.Result.map_err]
          try delta NormalizeDivisionReference.feelite_decnum.fixed_exact.normalized.normalize.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
          try delta feelite_decnum.fixed_exact.normalized.normalize.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
          try delta _root_.feelite_decnum.fixed_exact.normalized.normalize.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFixedExactError.call_once
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Std.bind_tc_eq, Std.bind_ok, convertProved]
        | Ok e =>
          simp only [core.result.Result.map_err, Std.bind_ok, Std.bind_assoc]
          with_unfolding_all exact mapDecimal coefficient _ _
  · simp only [ite_true, Std.bind_ok]
    with_unfolding_all rfl

theorem workspaceNormalization {C : Type}
    (inst : Normalization C) (magnitude : C → Nat) (input : C → Prop)
    (reference : DivisionCorePremises.NormalizePremise magnitude (refNormalize (referenceInst inst))) :
    ExactDecimalArithmeticPremises.NormalizePremise (feelite_decnum.fixed_exact.normalized.normalize inst) magnitude input :=
  normalization_fromReference id reference (fun _ _ => rfl)
    (fun c e negative _ => (normalizeSame inst c e negative).symm)

open feelite_decnum.fixed_exact.normalized (FixedExactError)

def storedMagnitude : StoredCoefficient → Nat
  | .Narrow n => n.val
  | .Wide n => ExactDecimalArithmeticSpec.coefficientValue n

def storedWidth : StoredCoefficient → Prop
  | .Narrow _ => True
  | .Wide n => 2 ^ 128 ≤ ExactDecimalArithmeticSpec.coefficientValue n

def StripObservation (magnitude : Nat) (limit : I128)
    (r : core.result.Result (StoredCoefficient × I128) FixedExactError) : Prop :=
  ∃ q k : Nat,
    magnitude = q * 10 ^ k ∧ (k : Int) ≤ max limit.val 0 ∧
    ((k : Int) < max limit.val 0 → q % 10 ≠ 0) ∧
    match r with
    | .Ok (v, removed) => storedMagnitude v = q ∧ removed.val = k ∧ storedWidth v
    | .Err .Unrepresentable => 2 ^ 256 ≤ q

private theorem refMagnitude (v : StoredCoefficient) :
    DecimalNormalization.storedMagnitude (refStored v) = storedMagnitude v := by cases v <;> rfl

private theorem refWidth (v : StoredCoefficient) :
    DecimalNormalization.storedWidth (refStored v) = storedWidth v := by cases v <;> rfl

theorem normalizationOfLeavesWithCasts {C : Type}
    (inst : Normalization C) (magnitude : C → Nat) (input : C → Prop)
    (signed : DecimalNormalization.NormalizeSignedCast)
    (unsigned : DecimalNormalization.NormalizeUnsignedCast)
    (zero : ∀ c, input c → inst.is_zero c = .ok (decide (magnitude c = 0)))
    (pad : ∀ c, input c → ∀ p, 0 < magnitude c →
      ∃ r, inst.pad c p = .ok r ∧
        match r with
        | .Ok v => storedMagnitude v = magnitude c * 10 ^ p.val ∧ storedWidth v
        | .Err .Unrepresentable => 2 ^ 256 ≤ magnitude c * 10 ^ p.val)
    (strip : ∀ c, input c → ∀ limit, 0 ≤ limit.val → 0 < magnitude c →
      ∃ r, inst.strip c limit = .ok r ∧ StripObservation (magnitude c) limit r) :
    ExactDecimalArithmeticPremises.NormalizePremise (feelite_decnum.fixed_exact.normalized.normalize inst) magnitude input := by
  have leaves (c : C) (hc : input c) :
      DecimalNormalization.NormalizationLeaves (referenceInst inst) c (magnitude c) := by
    constructor
    · exact zero c hc
    · intro p positive
      obtain ⟨r, run, spec⟩ := pad c hc p positive
      refine ⟨refResult refStored r, ?_, ?_⟩
      · change Std.bind (inst.pad c p) (fun a => .ok (refResult refStored a)) = _
        rw [run, Std.bind_ok]
      · cases r with
        | Ok v => simpa only [refResult, refMagnitude, refWidth] using spec
        | Err err => cases err; exact spec
    · intro limit nonneg positive
      obtain ⟨r, run, q, k, value, bound, stopped, spec⟩ := strip c hc limit nonneg positive
      rw [max_eq_left nonneg] at bound stopped
      refine ⟨refResult (fun (v, n) => (refStored v, n)) r, q, k, ?_, value, bound, stopped, ?_⟩
      · change Std.bind (inst.strip c limit) (fun a =>
          .ok (refResult (fun (v, n) => (refStored v, n)) a)) = _
        rw [run, Std.bind_ok]
      · cases r with
        | Ok d =>
          obtain ⟨v, n⟩ := d
          simpa only [refResult, refMagnitude, refWidth] using spec
        | Err err => cases err; exact spec
  have observed (c : C) (e : I128) (negative : Bool) (hc : input c)
      (low : -(2 ^ 64 : Int) ≤ e.val) (high : e.val ≤ 2 ^ 64) :
      ∃ r, feelite_decnum.fixed_exact.normalized.normalize inst c e negative = .ok r ∧
        ExactDecimalArithmeticPremises.Correct (ExactDecimalArithmeticPremises.normalizationValue magnitude c e negative) (ExactDecimalArithmeticSpec.resultView r) ∧
        ExactDecimalArithmeticPremises.WidthCanonical r := by
    have domain : DivisionCorePremises.InNormalizeDomain e := by unfold DivisionCorePremises.InNormalizeDomain; omega
    obtain ⟨r, run, value, width⟩ :=
      DecimalNormalization.normalize_observes signed unsigned (leaves c hc) e negative domain
    refine ⟨convertProved r, ?_, ?_⟩
    · rw [← normalizeSame, run, Std.bind_ok]
    · refine ⟨resultCorrect _ r ?_, resultWidth r width⟩
      simpa only [DivisionCorePremises.normalizeInputValue, ExactDecimalArithmeticPremises.normalizationValue,
          ExactDecimalArithmeticPremises.signed, decimalsSame] using value
  constructor
  · intro c e negative hc lo hi
    obtain ⟨r, run, value, _⟩ := observed c e negative hc lo hi
    exact ⟨r, run, value⟩
  · intro c e negative r hc lo hi run
    obtain ⟨expected, eq, _, width⟩ := observed c e negative hc lo hi
    exact Result.ok_injective (eq.symm.trans run) ▸ width

section ExtractedStandardBodies

theorem normalizationOfLeaves {C : Type}
    (inst : Normalization C) (magnitude : C → Nat) (input : C → Prop)
    (zero : ∀ c, input c → inst.is_zero c = .ok (decide (magnitude c = 0)))
    (pad : ∀ c, input c → ∀ p, 0 < magnitude c →
      ∃ r, inst.pad c p = .ok r ∧
        match r with
        | .Ok v => storedMagnitude v = magnitude c * 10 ^ p.val ∧ storedWidth v
        | .Err .Unrepresentable => 2 ^ 256 ≤ magnitude c * 10 ^ p.val)
    (strip : ∀ c, input c → ∀ limit, 0 ≤ limit.val → 0 < magnitude c →
      ∃ r, inst.strip c limit = .ok r ∧ StripObservation (magnitude c) limit r) :
    ExactDecimalArithmeticPremises.NormalizePremise (feelite_decnum.fixed_exact.normalized.normalize inst) magnitude input := by
  have signed : DecimalNormalization.NormalizeSignedCast := by
    intro e
    rw [castI64Same]
    obtain ⟨ok, refused⟩ := ExactArithmeticStd.toI64 e
    exact ⟨ok, fun h => ⟨(), refused h⟩⟩
  have unsigned : DecimalNormalization.NormalizeUnsignedCast := by
    intro e lo hi
    rw [castU64Same]
    exact (ExactArithmeticStd.toU64 e).1 ⟨lo, hi⟩
  exact normalizationOfLeavesWithCasts inst magnitude input signed unsigned zero pad strip

end ExtractedStandardBodies

#print axioms decimalsSame
#print axioms wordsSame
#print axioms capacitySame
#print axioms resultCorrect
#print axioms resultWidth
#print axioms normalization_fromReference
#print axioms normalizeSame
#print axioms workspaceNormalization
end Feelite.NormalizeArithmeticContract
