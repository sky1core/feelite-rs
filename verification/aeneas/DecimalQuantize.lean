import BoundaryRoundProof
import DecimalClassification
import Batteries.Tactic.OpenPrivate
import BoundarySpec
import NumberStorageSpec
import DecimalArithmetic
import NumberPadding
import CoreWorld.DecimalQuantizationPremises

namespace Feelite.DecimalQuantize

open RestatementView (Run ValidSlots WideReads IsNarrow stored SelectsNarrow StoreValue toFixed)
open feelite.number (WideSlots)

open Aeneas Aeneas.Std Result
open BoundarySpec DecimalStorage

open feelite.Feelite
open PublicClassificationSpec (valueOf)
open private quantize_operand from BoundaryRoundProof
open private requiredResult_roundsTo exactValue_eq_signedValue from CoreWorld.DecimalQuantizationSpecEquivalence

private theorem nearest {q x r l u : ℚ} (h : Nearest q x r)
    (hl : OnGrid q l) (hu : OnGrid q u) (lo : l ≤ x) (hi : x ≤ u) : l ≤ r ∧ r ≤ u := by
  have a := h.2 l hl
  have b := h.2 u hu
  rw [abs_of_nonneg (sub_nonneg.mpr lo)] at a
  rw [abs_of_nonpos (sub_nonpos.mpr hi)] at b
  constructor
  · linarith [le_abs_self (x - r)]
  · linarith [neg_le_abs (x - r)]

private theorem toward {q x r l u : ℚ} (h : RoundsTo .TowardZero q x r)
    (hl : OnGrid q l) (hu : OnGrid q u) (lo : l ≤ x) (hi : x ≤ u) : l ≤ r ∧ r ≤ u := by
  obtain ⟨_, ⟨a, b⟩, best⟩ := h
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left hx] at a
    rw [max_eq_right hx] at b
    refine ⟨?_, b.trans hi⟩
    rcases le_total l 0 with h | h
    · exact h.trans a
    · have m := best l hl ⟨(min_le_left _ _).trans h, lo.trans (le_max_right _ _)⟩
      rwa [abs_of_nonneg h, abs_of_nonneg a] at m
  · rw [min_eq_right hx] at a
    rw [max_eq_left hx] at b
    refine ⟨lo.trans a, ?_⟩
    rcases le_total 0 u with h | h
    · exact b.trans h
    · have m := best u hu ⟨(min_le_right _ _).trans hi, h.trans (le_max_left _ _)⟩
      rwa [abs_of_nonpos h, abs_of_nonpos b, neg_le_neg_iff] at m

private theorem away {q x r l u : ℚ} (h : RoundsTo .AwayFromZero q x r)
    (hl : OnGrid q l) (hu : OnGrid q u) (lo : l ≤ x) (hi : x ≤ u) : l ≤ r ∧ r ≤ u := by
  obtain ⟨_, ⟨a, b⟩, best⟩ := h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have m := best l hl ⟨(min_le_right _ _).trans lo, hx.le.trans (le_max_left _ _)⟩
    rw [abs_of_nonpos (lo.trans hx.le)] at m
    exact ⟨le_of_neg_le_neg ((neg_le_abs _).trans m),
      ((min_le_iff.mp a).resolve_left hx.not_ge).trans hi⟩
  · subst x
    have m := best 0 ⟨0, by simp⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    have eq : r = 0 := abs_nonpos_iff.mp (by simpa using m)
    exact eq.symm ▸ (show l ≤ 0 ∧ 0 ≤ u from ⟨lo, hi⟩)
  · have m := best u hu ⟨(min_le_left _ _).trans hx.le, hi.trans (le_max_right _ _)⟩
    rw [abs_of_nonneg (hx.le.trans hi)] at m
    exact ⟨lo.trans ((le_max_iff.mp b).resolve_left hx.not_ge), (le_abs_self _).trans m⟩

theorem bracket {mode : RoundingMode} {q x r l u : ℚ} (h : RoundsTo mode q x r)
    (hl : OnGrid q l) (hu : OnGrid q u) (lo : l ≤ x) (hi : x ≤ u) :
    OnGrid q r ∧ l ≤ r ∧ r ≤ u := by
  cases mode with
  | Floor => exact ⟨h.1, h.2.2 l hl lo, h.2.1.trans hi⟩
  | Ceil => exact ⟨h.1, lo.trans h.2.1, h.2.2 u hu hi⟩
  | TowardZero => exact ⟨h.1, toward h hl hu lo hi⟩
  | AwayFromZero => exact ⟨h.1, away h hl hu lo hi⟩
  | HalfUp | HalfDown | HalfEven => exact ⟨h.1.1, nearest h.1 hl hu lo hi⟩

private theorem aligned {e t : ℤ} (h : t ≤ e) (k : ℤ) :
    OnGrid (10 ^ t) ((k : ℚ) * 10 ^ e) := by
  refine ⟨k * 10 ^ (e - t).toNat, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, ← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr h), ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0),
    sub_add_cancel]

theorem no_change {mode : RoundingMode} {q x r : ℚ} (h : RoundsTo mode q x r)
    (grid : OnGrid q x) : r = x :=
  let both := (bracket h grid grid le_rfl le_rfl).2
  le_antisymm both.2 both.1

private theorem symmetric {mode : RoundingMode} {q x r hi : ℚ} (h : RoundsTo mode q x r)
    (right : OnGrid q hi) (bound : |x| ≤ hi) : OnGrid q r ∧ |r| ≤ hi := by
  have left : OnGrid q (-hi) := by
    obtain ⟨k, rfl⟩ := right
    exact ⟨-k, by simp⟩
  obtain ⟨grid, lo, up⟩ := bracket h left right (abs_le.mp bound).1 (abs_le.mp bound).2
  exact ⟨grid, abs_le.mpr ⟨lo, up⟩⟩

theorem nonpositive {mode : RoundingMode} {x r : ℚ} {t : ℤ}
    (h : RoundsTo mode (10 ^ t) x r) (hx : Fits 76 x) (ht : t ≤ 0) : Fits 76 r := by
  obtain ⟨c, s, hc, hs, eq⟩ := hx
  subst x
  rcases le_or_gt t (-(s : ℤ)) with le | gt
  · rw [no_change h (aligned le c)]
    exact ⟨c, s, hc, hs, rfl⟩
  have bound : |(c : ℚ) * 10 ^ (-(s : ℤ))| ≤ 10 ^ (75 : ℕ) * 10 ^ t := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) _)]
    have mag : |(c : ℚ)| ≤ 10 ^ 76 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hc.le
    refine (mul_le_mul_of_nonneg_right mag (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 10) _)).trans ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0),
      ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨⟨k, out⟩, mag⟩ :=
    symmetric h ⟨10 ^ 75, by rw [Int.cast_pow, Int.cast_ofNat]⟩ bound
  rw [out, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) t)] at mag
  have small := (mul_le_mul_iff_left₀ (zpow_pos (by norm_num : (0 : ℚ) < 10) t)).mp mag
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at small
  have hk : k.natAbs ≤ 10 ^ 75 := by exact_mod_cast small
  refine ⟨k, (-t).toNat, hk.trans_lt (by decide), by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -t), neg_neg]
  exact out

private theorem integer_fit {t : ℤ} {r : ℚ} (ht : 0 ≤ t) (hr : OnGrid (10 ^ t) r)
    (small : |r| < 10 ^ 76) : Fits 76 r := by
  obtain ⟨k, eq⟩ := hr
  have out : r = ((k * 10 ^ t.toNat : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg ht, eq]
  refine ⟨k * 10 ^ t.toNat, 0, ?_, by decide, by simpa using out⟩
  rw [out, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at small
  exact_mod_cast small

theorem storage_iff {mode : RoundingMode} {x r : ℚ} {t : ℤ}
    (h : RoundsTo mode (10 ^ t) x r) (hx : Fits 76 x) :
    Fits 76 r ↔ |r| < 10 ^ 76 := by
  refine ⟨magnitude_lt, fun small => ?_⟩
  rcases le_total t 0 with ht | ht
  · exact nonpositive h hx ht
  · apply integer_fit ht _ small
    cases mode <;> first | exact h.1 | exact h.1.1

theorem small_input {d : ℕ} (digits : d ≤ 75) {mode : RoundingMode} {x r : ℚ} {t : ℤ}
    (h : RoundsTo mode (10 ^ t) x r) (hx : Fits d x) (ht : t < 76) : Fits 76 r := by
  rcases le_total t 0 with nonpos | pos
  · exact nonpositive h (hx.widen (by omega)) nonpos
  have hi : OnGrid (10 ^ t) ((10 : ℚ) ^ 75) := by
    simpa using (aligned (e := 75) (t := t) (by omega) 1)
  have bound := (magnitude_lt hx).le.trans (pow_le_pow_right₀ (by norm_num) digits)
  obtain ⟨grid, hr⟩ := symmetric h hi bound
  exact integer_fit pos grid (hr.trans_lt (by norm_num))

theorem public_input {mode : RoundingMode} {x r : ℚ} {t : ℤ}
    (h : RoundsTo mode (10 ^ t) x r) (hx : Fits 38 x) (ht : t < 76) : Fits 76 r :=
  small_input (by decide) h hx ht

theorem coarse {mode : RoundingMode} {x r : ℚ} {t : ℤ}
    (h : RoundsTo mode (10 ^ t) x r) (ht : 76 ≤ t) :
    Fits 76 r ↔ r = 0 := by
  have grid : OnGrid (10 ^ t) r := by
    cases mode <;> first | exact h.1 | exact h.1.1
  obtain ⟨k, rfl⟩ := grid
  constructor
  · intro fit
    have zero : k = 0 := by
      by_contra nz
      exact ht.not_gt (exponent_lt nz fit)
    simp [zero]
  · intro eq
    rw [eq]
    exact zero _

noncomputable def roundKernel (input : Number) (target : I64) (mode : RoundingMode) := do
  let operand ← feelite.number.Number.exact_operand_ref input
  feelite.feelite_decnum.quantize.quantize_fixed operand target mode

def roundSuccess (slots : WideSlots) (span : Span) (operation : Str)
    (mode : RoundingMode) (input : Number) (target : I64) (q : ℚ) : Prop :=
  (∀ d, roundKernel input target mode = .ok d → ¬ SelectsNarrow (toFixed d) → StoreValue) →
  Run (∀ d, roundKernel input target mode = .ok d → NumberStorageSpec.StorageReturnsAt slots d)
    (feelite.eval.builtin_scalar.round slots span operation mode input target)
    (fun (out, next) => ∃ n, out = .Ok n ∧ Holds (stored n) q ∧ ValidSlots next)

private def required (input : Number) (target : I64) (mode : RoundingMode) : ℚ :=
  let d := (stored input).1
  DecimalQuantizationSpec.requiredResult (DecimalQuantizationSpec.coefficientValue d.coefficient) d.exponent.val target.val mode d.negative

private theorem required_rounds (input : Number) (target : I64) (mode : RoundingMode) :
    RoundsTo mode (10 ^ target.val) (value (stored input)) (required input target mode) := by
  let d := (stored input).1
  have observed := requiredResult_roundsTo (DecimalQuantizationSpec.coefficientValue d.coefficient)
    d.exponent.val target.val mode d.negative
  change RoundsTo mode _ (valueOf d) _
  rw [← BoundaryRoundProof.signed_eq, ← exactValue_eq_signedValue]
  exact BoundaryRoundProof.roundsTo_of observed

private theorem kernel_rounds (quantize : DecimalQuantizationPremises.Contracts) (slots : WideSlots)
    (span : Span) (operation : Str) (mode : RoundingMode) (input : Number) (target : I64)
    (reads : IsNarrow input ∨ WideReads) :
    ∃ d, roundKernel input target mode = .ok d ∧
      valueOf (toFixed d) = required input target mode ∧
      feelite.eval.builtin_scalar.round slots span operation mode input target =
        feelite.eval.numeric.store_exact slots span operation d := by
  let fields := (stored input).1
  obtain ⟨ref, read, width, zero, magnitude, exponent, negative⟩ :=
    quantize_operand quantize input reads
  obtain ⟨d, run, value⟩ := DecimalQuantizationProof.quantize_ref_correct quantize ref target mode width zero
  refine ⟨d, by simp only [roundKernel, read, bind_tc_eq, Std.bind_ok, run], ?_, ?_⟩
  · rw [magnitude, exponent, negative] at value
    have fieldsEq : DecimalQuantizationSpec.toFixed d = toFixed d := by cases d <;> rfl
    rw [fieldsEq, exactValue_eq_signedValue, BoundaryRoundProof.signed_eq] at value
    exact value
  · simp only [feelite.eval.builtin_scalar.round, read, run, Std.bind_ok]

private theorem public_iff (input : Number) :
    DecimalArithmetic.Public input ↔ Fits 38 (value (stored input)) := by
  rw [value, BoundaryCommon.valueOf_eq]
  exact DecimalClassification.public_iff _ _ _

private theorem storage_return (slots : WideSlots)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
    (fit : Fits 76 (RestatementView.value (toFixed d))) :
    NumberStorageSpec.StorageReturnsAt slots d → NumberStorageSpec.ReturnsAt slots (toFixed d) := by
  intro returns
  rcases returns with narrow | wide
  · exact Or.inl narrow
  let f := toFixed d
  have selectContracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (Fits 76 (DecimalStoredNumber.rational f)) :=
    ⟨contracts.classification, fun _ => contracts.exponent trivial, contracts.branch, contracts.fromResidual⟩
  have rationalFit : Fits 76 (DecimalStoredNumber.rational f) := by
    rw [show DecimalStoredNumber.rational f = RestatementView.value f from by
      unfold DecimalStoredNumber.rational RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
      cases f.negative <;> simp]
    exact fit
  obtain ⟨c, _, classified, selected, _⟩ := DecimalStoredNumber.storage_selected f selectContracts
  obtain ⟨choice, computed, fields, selection⟩ := selected rationalFit
  cases choice with
  | Narrow narrow =>
    obtain ⟨selected, run, _, _, narrowWidth⟩ := NumberStorageProof.selected
      (contracts.exponent trivial) f c
    exact Or.inl (narrowWidth.mpr ⟨narrow, Result.ok_injective (run.symm.trans selection)⟩)
  | Wide w =>
    have wFields : w = ⟨f, c⟩ := by
      cases w with
      | mk numeric classification =>
        change (numeric, classification) = (f, c) at fields
        exact congrArg (fun v : RestatementView.StoredValue => (⟨v.1, v.2⟩ : feelite.number.WideNumber)) fields
    have chosen := (DecimalStoredNumber.stored_exact_eq d contracts.classification).trans computed
    exact Or.inr ⟨c, classified, wFields ▸ wide w chosen⟩

private theorem stored_round (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) (slots : WideSlots)
    (span : Span) (operation : Str) (mode : RoundingMode) (input : Number) (target : I64)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (run : roundKernel input target mode = .ok d)
    (same : feelite.eval.builtin_scalar.round slots span operation mode input target =
      feelite.eval.numeric.store_exact slots span operation d)
    (fit : Fits 76 (valueOf (toFixed d))) (valid : ValidSlots slots) :
    roundSuccess slots span operation mode input target (valueOf (toFixed d)) := by
  intro content
  have fitValue : Fits 76 (RestatementView.value (toFixed d)) := by
    rw [BoundaryFinalStatementTypes.storage_value_eq]
    exact fit
  have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (RestatementView.value (toFixed d))) :=
    ⟨storage.classification, fun _ => storage.exponent trivial, storage.branch, storage.fromResidual⟩
  obtain ⟨observe, returns⟩ := (BoundaryCommon.store_exact option slots span operation d library).1
    fitValue valid (content d run)
  refine ⟨?_, ?_⟩
  · rintro ⟨out, next⟩ calculated
    rw [same] at calculated
    obtain ⟨n, result, classification, encoded, validNext, _, classified⟩ := observe _ calculated
    have fields : stored n = (toFixed d, classification) := by
      change n = RestatementView.encode (toFixed d, classification) at encoded
      rw [encoded, NumberStorageProof.encoded_fields (storage.exponent trivial)]
    exact ⟨n, result, ⟨congrArg value fields, fields.symm ▸ classified⟩, validNext⟩
  · intro h
    rw [same]
    exact returns (storage_return slots d storage fitValue (h d run))

private theorem rejected_round
    (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False) (slots : WideSlots)
    (span : Span) (operation : Str) (mode : RoundingMode) (input : Number) (target : I64)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (same : feelite.eval.builtin_scalar.round slots span operation mode input target =
      feelite.eval.numeric.store_exact slots span operation d)
    (outside : ¬ Fits 76 (valueOf (toFixed d))) :
    feelite.eval.builtin_scalar.round slots span operation mode input target =
      (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots)) := by
  have bad : ¬ Fits 76 (RestatementView.value (toFixed d)) := by
    rwa [BoundaryFinalStatementTypes.storage_value_eq]
  have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (RestatementView.value (toFixed d))) :=
    ⟨storage.classification, fun fit => (bad fit).elim, storage.branch, storage.fromResidual⟩
  rw [same, (BoundaryCommon.store_exact option slots span operation d library).2 bad]
  simp only [failed, Std.bind_assoc, Std.bind_ok]
  rfl

theorem round :
    ∀ (_quantize : feelite.Feelite.DecimalQuantizationPremises.Contracts)
      (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
      (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
      (slots : WideSlots) (span : Span) (operation : Str)
      (mode : RoundingMode) (input : Number) (target : I64)
      (_lo : -6176 ≤ target.val) (_hi : target.val ≤ 6111) (_inputFits : Fits 76 (value (stored input))),
    let run := feelite.eval.builtin_scalar.round slots span operation mode input target
    ∃ q, RoundsTo mode ((10 : ℚ) ^ target.val) (value (stored input)) q ∧
      (Fits 76 q → (IsNarrow input ∨ WideReads) → ValidSlots slots →
        roundSuccess slots span operation mode input target q) ∧
      (¬ Fits 76 q → (IsNarrow input ∨ WideReads) → run = (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots))) ∧
      (Fits 76 q ↔ |q| < 10 ^ 76) ∧
      (target.val ≤ 0 → Fits 76 q) ∧
      (DecimalArithmetic.Public input → target.val < 76 → Fits 76 q) ∧
      (76 ≤ target.val → (Fits 76 q ↔ q = 0)) := by
  intro quantize option storage slots span operation mode input target _ _ inputFits
  have rounded := required_rounds input target mode
  refine ⟨required input target mode, rounded, ?_, ?_, storage_iff rounded inputFits,
    nonpositive rounded inputFits, fun pub => public_input rounded ((public_iff input).mp pub),
    coarse rounded⟩
  · intro fit reads valid
    obtain ⟨d, run, value, same⟩ := kernel_rounds quantize slots span operation mode input target reads
    rw [← value] at fit ⊢
    exact stored_round option storage slots span operation mode input target d run same fit valid
  · intro bad reads
    obtain ⟨d, _, value, same⟩ := kernel_rounds quantize slots span operation mode input target reads
    have reject : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False :=
      ⟨storage.classification, False.elim, storage.branch, storage.fromResidual⟩
    exact rejected_round option reject slots span operation mode input target d same (fun fit => bad (value ▸ fit))

private theorem coarse_ceil {x r : ℚ} {t : ℤ} (lo : 76 ≤ t) (fit : Fits 76 x)
    (positive : 0 < x) (h : RoundsTo .Ceil (10 ^ t) x r) : r = 10 ^ t := by
  have gridPositive := positive.trans_le h.2.1
  have nonnegative : x ≤ (10 : ℚ) ^ t := by
    refine (le_abs_self _).trans ((magnitude_lt fit).le.trans ?_)
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine le_antisymm (h.2.2 _ ⟨1, by simp⟩ nonnegative) ?_
  obtain ⟨k, eq⟩ := h.1
  rw [eq] at gridPositive ⊢
  have kp : 0 < (k : ℚ) :=
    pos_of_mul_pos_left gridPositive (zpow_pos (by norm_num : (0 : ℚ) < 10) t).le
  have kp' : (0 : ℤ) < k := by exact_mod_cast kp
  exact le_mul_of_one_le_left (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 10) _)
    (by exact_mod_cast (show 1 ≤ k by omega))

theorem ceiling_overflow :
    ∀ (_quantize : feelite.Feelite.DecimalQuantizationPremises.Contracts)
      (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
      (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
      (slots : WideSlots) (span : Span) (operation : Str)
      (input : Number) (target : I64) (_lo : 76 ≤ target.val) (_hi : target.val ≤ 6111)
      (_inputFits : Fits 76 (value (stored input))) (_pos : 0 < value (stored input)),
    RoundsTo .Ceil (10 ^ target.val) (value (stored input)) (10 ^ target.val) ∧
      ¬ Fits 76 ((10 : ℚ) ^ target.val) ∧
      ((IsNarrow input ∨ WideReads) →
        feelite.eval.builtin_scalar.round slots span operation .Ceil input target =
          (do let out ← failed (feelite.eval.numeric.range_overflow span operation); pure (out, slots))) := by
  intro quantize option storage slots span operation input target lo _ fits positive
  have rounded := required_rounds input target .Ceil
  have same := coarse_ceil lo fits positive rounded
  have result := same ▸ rounded
  have bad : ¬ Fits 76 ((10 : ℚ) ^ target.val) := by
    intro fit
    exact (zpow_pos (by norm_num : (0 : ℚ) < 10) target.val).ne' ((coarse result lo).mp fit)
  refine ⟨result, bad, ?_⟩
  intro reads
  obtain ⟨d, _, value, run⟩ := kernel_rounds quantize slots span operation .Ceil input target reads
  exact rejected_round option storage slots span operation .Ceil input target d run
    (fun fit => bad ((value.trans same) ▸ fit))

theorem ceiling_one :
    ∀ (_quantize : feelite.Feelite.DecimalQuantizationPremises.Contracts)
      (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
      (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
      (slots : WideSlots) (span : Span),
    ∃ a : Number, Holds (stored a) 1 ∧ DecimalArithmetic.Public a ∧
      RoundsTo .Ceil (10 ^ 76) (value (stored a)) (10 ^ 76) ∧ ¬ Fits 76 ((10 : ℚ) ^ 76) ∧
      IsNarrow a ∧
      feelite.eval.builtin_scalar.round slots span (toStr "ceiling") .Ceil a 76#i64 =
        (do let out ← failed (feelite.eval.numeric.range_overflow span (toStr "ceiling")); pure (out, slots)) := by
  intro quantize option storage slots span
  let input : Number := .Narrow ⟨.Positive, 0#i32, Array.make 2#usize [1#u64, 0#u64]⟩
  have inputValue : value (stored input) = 1 := by
    rw [value, BoundaryCommon.valueOf_eq]
    change (((1 : Int) : ℚ) * (10 : ℚ) ^ (0 : Int)) = 1
    norm_num
  have classified : Classified (stored input) := by
    change PublicClassificationSpec.allowedResult 1 0 (.Ok ())
    decide +kernel
  have one (d : ℕ) (hd : 1 ≤ d) : Fits d 1 :=
    ⟨1, 0, by simpa using (one_lt_pow₀ (by decide : (1 : ℕ) < 10) (by omega : d ≠ 0)),
      Nat.zero_le _, by simp⟩
  obtain ⟨h, outside, call⟩ := ceiling_overflow quantize option storage slots span (toStr "ceiling")
    input 76#i64 (by decide) (by decide) (by rw [inputValue]; exact one _ (by decide)) (by rw [inputValue]; norm_num)
  change ¬ Fits 76 ((10 : ℚ) ^ (76 : ℤ)) at outside
  change RoundsTo .Ceil (10 ^ (76 : ℤ)) (value (stored input)) (10 ^ (76 : ℤ)) at h
  rw [show (76 : ℤ) = ((76 : ℕ) : ℤ) from rfl, zpow_natCast] at h outside
  refine ⟨input, ⟨inputValue, classified⟩, (public_iff _).mpr ?_, h, outside, trivial,
    call (Or.inl trivial)⟩
  rw [inputValue]
  exact one _ (by decide)

end Feelite.DecimalQuantize

#print axioms Feelite.DecimalQuantize.bracket
#print axioms Feelite.DecimalQuantize.no_change
#print axioms Feelite.DecimalQuantize.nonpositive
#print axioms Feelite.DecimalQuantize.storage_iff
#print axioms Feelite.DecimalQuantize.public_input
#print axioms Feelite.DecimalQuantize.coarse
#print axioms Feelite.DecimalQuantize.round
#print axioms Feelite.DecimalQuantize.ceiling_overflow
#print axioms Feelite.DecimalQuantize.ceiling_one
