import RoundedPowerBracket

/-!
A mathematical model, written by hand, of one stage of
`rounded_power::rounded_integer_power` over the endpoints of `RoundedPowerBracket`, and the
report that the exact power requires of a stage. `RoundedPowerExtractedProof` relates `stage`
to the extracted function under contracts for the functions that the extraction leaves
without a body. The images of the endpoints stand for `Bound::quantize` and
`reciprocal_endpoint`, and `agree` for `convert_bracket` and `rounded_bracket`.

`stage_required` says nothing about a request for more precision. `stage_complete` excludes
that request only at a precision that holds every digit of the exact power coefficient.
-/

namespace Feelite.RoundedPowerStage

open Feelite.RoundedPowerArithmetic Feelite.RoundedPowerSpec Feelite.RoundedPowerBracket

inductive Report where
  | value (units : ℤ)
  | overflow
  | needsMorePrecision

/-- What a stage may report for the positive exact power `q` at scale `s`: the half-even
rounding of `q` in units of `10^-s` when the operation does not overflow, overflow when it does,
or a request for more precision. -/
def Required (s : ℕ) (q : ℚ) : Report → Prop
  | .value units => ¬ Overflows s q ∧ units = roundedUnits s q
  | .overflow => Overflows s q
  | .needsMorePrecision => True

def report : Option ℤ → Report
  | some units => .value units
  | none => .overflow

/-- The report of two endpoint images: their common image, or a request for more precision. -/
def agree (lower upper : Option ℤ) : Report :=
  if lower = upper then report lower else .needsMorePrecision

/-- A stage at precision `p`: the endpoints of the `n`-th power, a magnitude check of the lower
endpoint for a direct power, and the agreement of the two images at scale `s`. A reciprocal
swaps the order of the endpoints. -/
def stage (p s : ℕ) (b : Endpoint) (n : ℕ) (inverse : Bool) : Report :=
  if inverse = true then
    agree (image s (bracket p b n).upper.value⁻¹) (image s (bracket p b n).lower.value⁻¹)
  else if (10 : ℚ) ^ 38 ≤ (bracket p b n).lower.value then .overflow
  else agree (image s (bracket p b n).lower.value) (image s (bracket p b n).upper.value)

/-- The exact power that a stage is asked for. -/
def exact (b : Endpoint) (n : ℕ) (inverse : Bool) : ℚ :=
  if inverse = true then (b.value ^ n)⁻¹ else b.value ^ n

theorem report_required (s : ℕ) {q : ℚ} (hq : 0 < q) : Required s q (report (image s q)) := by
  cases h : image s q with
  | none => exact (image_none_iff s hq).mp h
  | some units =>
    refine ⟨fun over => ?_, ?_⟩
    · rw [(image_none_iff s hq).mpr over] at h
      cases h
    · unfold image at h
      split_ifs at h
      exact (Option.some.inj h).symm

theorem agree_required (s : ℕ) {lo q hi : ℚ} (hq : 0 < q) (hlo : lo ≤ q) (hhi : q ≤ hi) :
    Required s q (agree (image s lo) (image s hi)) := by
  unfold agree
  split_ifs with h
  · rw [← image_between s hlo hhi h]
    exact report_required s hq
  · trivial

theorem agree_same (x : Option ℤ) : agree x x ≠ .needsMorePrecision := by
  unfold agree
  rw [ite_eq_left rfl]
  cases x <;> simp [report]

/-- A stage reports only what the exact power requires. -/
theorem stage_required (p s : ℕ) (b : Endpoint) (n : ℕ) (inverse : Bool) (hp : 0 < p)
    (hb : 0 < b.coefficient) (hn : 0 < n) :
    Required s (exact b n inverse) (stage p s b n inverse) := by
  obtain ⟨⟨lpos, upos, hlo, hhi⟩, _⟩ := bracket_spec hp b n hb hn
  have lv : 0 < (bracket p b n).lower.value := endpointValue_pos lpos _
  have qpos : 0 < b.value ^ n := lt_of_lt_of_le lv hlo
  unfold stage exact
  by_cases inv : inverse = true
  · rw [ite_eq_left inv, ite_eq_left inv]
    exact agree_required s (inv_pos.mpr qpos) (inv_anti₀ qpos hhi) (inv_anti₀ lv hlo)
  · rw [ite_eq_right inv, ite_eq_right inv]
    split_ifs with big
    · exact Or.inl (by rw [abs_of_pos qpos]; exact le_trans big hlo)
    · exact agree_required s qpos hlo hhi

/-- A precision that holds every digit of the exact power coefficient gives a final report. -/
theorem stage_complete (p s : ℕ) (b : Endpoint) (n : ℕ) (inverse : Bool)
    (hb : 0 < b.coefficient) (hn : 0 < n) (hw : width b.coefficient * n ≤ p) :
    stage p s b n inverse ≠ .needsMorePrecision := by
  have hp : 0 < p := by
    have : 0 < width b.coefficient * n := Nat.mul_pos (Nat.succ_pos _) hn
    omega
  obtain ⟨_, hex⟩ := bracket_spec hp b n hb hn
  obtain ⟨hl, hu⟩ := hex (fun k hk => width_pow_le _ _ _ hb hp
    (le_trans (Nat.mul_le_mul_left _ hk) hw))
  unfold stage
  rw [hl, hu]
  split_ifs
  · exact agree_same _
  · intro h
    cases h
  · exact agree_same _

end Feelite.RoundedPowerStage
