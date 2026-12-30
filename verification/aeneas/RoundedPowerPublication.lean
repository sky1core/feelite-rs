import RoundedPowerZeroThreshold
import PublicClassificationSpecEquivalence

namespace Feelite.RoundedPowerDriver

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (StoredValue stored ValidSlots)
open feelite.number (WideSlots)
open PublicClassificationSpecIndependent (Allowed Publishable IsNormalForm MagnitudeInRange
  SignificantExceeds IntegerPartExceeds FractionalExceeds)

theorem classified_allowed_value (v : StoredValue) (classified : Classified v) :
  Allowed (value v) v.2 := by
  have signed : value v = PublicClassificationSpecIndependent.signedValue v.1 := by
    rw [value, BoundaryCommon.valueOf_eq, PublicClassificationSpecIndependent.coefficientValue_eq]
    unfold PublicClassificationSpecIndependent.signedValue PublicClassificationSpecIndependent.exactValue PublicClassificationSpecIndependent.valueOf
    cases v.1.negative <;> simp
  rw [signed]
  exact (_root_.allowedResult_iff_signedValue v.1 v.2).mp classified

theorem round_grid_fractional_bound {s : ℕ} {q r : ℚ}
    (hs : s ≤ 38) (rounds : Rounded s q r) : ¬ FractionalExceeds r := by
  rintro ⟨m, t, ⟨notDiv, eqForm⟩, hfrac⟩
  obtain ⟨n, _, eqGrid⟩ := rounds
  change (38 : ℤ) < -t at hfrac
  let k : ℕ := (-t - (s : ℤ) - 1).toNat
  have exponent_zero : t + (s : ℤ) + ((k+1 : ℕ) : ℤ) = 0 := by
    dsimp [k]
    omega
  have ts : (10 : ℚ)^t * (10 : ℚ)^s * (10 : ℚ)^(k+1) = 1 := by
    calc
      _ = (10 : ℚ)^(t + (s : ℤ) + ((k+1 : ℕ) : ℤ)) := by
        rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0),
          zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
      _ = 1 := by rw [exponent_zero, zpow_zero]
  have nEq : (n : ℚ) * (10 : ℚ)^(k+1) = (m : ℚ) := by
    calc
      _ = r * (10 : ℚ)^s * (10 : ℚ)^(k+1) := by
        rw [eqGrid, div_mul_cancel₀ _ (by positivity)]
      _ = (m : ℚ) * ((10 : ℚ)^t * (10 : ℚ)^s * (10 : ℚ)^(k+1)) := by
        rw [eqForm]
        ring
      _ = (m : ℚ) := by rw [ts, mul_one]
  have eqZ : n * (10 : ℤ)^(k+1) = m := by exact_mod_cast nEq
  apply notDiv
  refine ⟨n * (10 : ℤ)^k, ?_⟩
  rw [← eqZ, pow_succ]
  ring

private theorem significant_zero : ¬ SignificantExceeds 0 := by
  rintro ⟨m, t, ⟨notDiv, eq⟩, _⟩
  have powNZ : (10 : ℚ)^t ≠ 0 := by positivity
  have mQ : (m : ℚ) = 0 := (mul_eq_zero.mp eq.symm).resolve_right powNZ
  have mz : m = 0 := by exact_mod_cast mQ
  exact notDiv (by simp [mz])

theorem rounded_publication_of_allowed {s : ℕ} {q : ℚ} {v : StoredValue}
    (hs : s ≤ 38) (rounds : Rounded s q (value v)) (within : ¬ Overflows s q)
    (allowed : Allowed (value v) v.2) :
  (value v = 0 ∨ MagnitudeInRange (value v)) ∧
    ¬ IntegerPartExceeds (value v) ∧ ¬ FractionalExceeds (value v) ∧
    (v.2 = .Ok () ↔ ¬ SignificantExceeds (value v)) := by
  have noFrac := round_grid_fractional_bound hs rounds
  have mag : value v = 0 ∨ MagnitudeInRange (value v) := by
    by_cases z : value v = 0
    · exact Or.inl z
    · right
      have ⟨lower, upper⟩ := rounded_nonzero_range rounds within z
      have powLe : (10 : ℚ)^s ≤ (10 : ℚ)^38 := pow_le_pow_right₀ (by norm_num) hs
      have quantumLe := one_div_le_one_div_of_le (by positivity : 0 < (10 : ℚ)^s) powLe
      have low := quantumLe.trans lower
      unfold MagnitudeInRange
      simpa only [zpow_neg, zpow_ofNat, ← one_div] using And.intro low upper
  have noInteger : ¬ IntegerPartExceeds (value v) := by
    rw [PublicClassificationSpecIndependent.integerPartExceeds_iff]
    rcases mag with z | ⟨_, upper⟩
    · rw [z, abs_zero]; norm_num
    · exact not_le.mpr upper
  have condition : Publishable (value v) ↔ ¬ SignificantExceeds (value v) := by
    constructor
    · intro canPublish
      rcases canPublish with z | ⟨_, sig, _, _⟩
      · simpa [z] using significant_zero
      · exact sig
    · intro sig
      rcases mag with z | ok
      · exact Or.inl z
      · exact Or.inr ⟨ok, sig, noInteger, noFrac⟩
  refine ⟨mag, noInteger, noFrac, ?_⟩
  constructor
  · intro ok
    rw [ok] at allowed
    exact condition.mp allowed
  · intro sig
    have canPublish := condition.mpr sig
    cases hc : v.2 with
    | Ok u => cases u; rfl
    | Err e =>
      rw [hc] at allowed
      cases e
      · exact False.elim (allowed canPublish)
      · exact False.elim (allowed.1 canPublish)
      · exact False.elim (allowed.1 canPublish)

theorem operate_number_publication (target : PowerOperation.OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (run : PowerOperation.operate slots stops span base exponent scale remaining =
      .ok ((.value (some n), left), out)) :
  ValidSlots out ∧ (∃ v, RestatementView.stored n = v ∧ ((value v = 0 ∨ MagnitudeInRange (value v)) ∧
    ¬ IntegerPartExceeds (value v) ∧ ¬ FractionalExceeds (value v) ∧
    (v.2 = .Ok () ↔ ¬ SignificantExceeds (value v)))) := by
  obtain ⟨validOut, v, rn, _, _, _, _, _, _, _, _, _, _, _, _, rounds, within, classified⟩ :=
    PowerOperation.operate_returned_number target hs hr validSlots run
  exact ⟨validOut, v, rn, rounded_publication_of_allowed hs rounds within (classified_allowed_value v classified)⟩

private def exampleBase : ℚ := 1 + 1/(10:ℚ)^19
private def exampleSquare : ℚ := exampleBase ^ (2 : ℤ)

theorem power_publication_precision_witness :
    0 < exampleSquare ∧ Rounded 38 exampleSquare exampleSquare ∧ ¬ Overflows 38 exampleSquare ∧
    MagnitudeInRange exampleSquare ∧ ¬ IntegerPartExceeds exampleSquare ∧
    ¬ FractionalExceeds exampleSquare ∧ SignificantExceeds exampleSquare := by
  let m : ℤ := 10^38 + 2*10^19 + 1
  have eq : exampleSquare = (m : ℚ) / 10^38 := by norm_num [exampleSquare, exampleBase, m]
  have rounds : Rounded 38 exampleSquare exampleSquare := by
    refine ⟨m, Or.inl ?_, eq⟩
    norm_num [exampleSquare, exampleBase, m]
  have upper : |exampleSquare| < (10 : ℚ)^38 := by norm_num [exampleSquare, exampleBase]
  have nonoverflow : ¬ Overflows 38 exampleSquare := by
    rw [operation_overflow_iff_of_rounded rounds]
    exact fun h => (not_le.mpr upper) (h.elim id id)
  refine ⟨by norm_num [exampleSquare, exampleBase], rounds, nonoverflow, ?_, ?_,
    round_grid_fractional_bound (by decide) rounds, ?_⟩
  · norm_num [MagnitudeInRange, exampleSquare, exampleBase]
  · rw [PublicClassificationSpecIndependent.integerPartExceeds_iff]; norm_num [exampleSquare, exampleBase]
  · have normal : IsNormalForm exampleSquare m (-38) :=
      ⟨by decide +kernel, by norm_num [exampleSquare, exampleBase, m]⟩
    apply (PublicClassificationSpecIndependent.significantExceeds_iff normal).2
    decide +kernel

theorem operate_precision_witness_if_numeric (target : PowerOperation.OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {b e n : Number}
    {scale : DecimalScale} {remaining left : Usize}
    {bView : StoredValue} (read_b : RestatementView.stored b = bView)
    {eView : StoredValue} (read_e : RestatementView.stored e = eView)
    (hs : scale.val = 38) (hr : remaining.val ≤ 2 ^ 20)
    (base : value bView = exampleBase) (exponent : value eView = 2)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (run : PowerOperation.operate slots stops span (some b) (some e) scale remaining =
      .ok ((.value (some n), left), out)) :
  ValidSlots out ∧ (∃ v, RestatementView.stored n = v ∧ (value v = exampleSquare ∧ SignificantExceeds (value v) ∧ v.2 ≠ .Ok ())) := by
  obtain ⟨validOut, v, rn, b', e', bv, ev, k, hb, he, rb, re, hk, _, _, rounds, _, _⟩ :=
    PowerOperation.operate_returned_number target hs.le hr validSlots run
  cases Option.some.inj hb
  cases Option.some.inj he
  cases rb.symm.trans read_b
  cases re.symm.trans read_e
  have k2 : k = 2 := by exact_mod_cast hk.symm.trans exponent
  rw [base, k2, hs] at rounds
  have same := rounded_unique rounds power_publication_precision_witness.2.1
  have exceeds := power_publication_precision_witness.2.2.2.2.2.2
  refine ⟨validOut, v, rn, same, by simpa only [same] using exceeds, ?_⟩
  intro ok
  obtain ⟨_, w, rw, _, _, _, publication⟩ := operate_number_publication target hs.le hr validSlots run
  cases rw.symm.trans rn
  exact (publication.mp ok) (by simpa only [same] using exceeds)

#print axioms classified_allowed_value
#print axioms round_grid_fractional_bound
#print axioms rounded_publication_of_allowed
#print axioms operate_number_publication
#print axioms power_publication_precision_witness
#print axioms operate_precision_witness_if_numeric

end Feelite.RoundedPowerDriver
