import DecimalStorage
import SumGroupsSeparate
import SumSpanRejectionSmall
import SumDecimalAlignmentInto
import SumAcrossBandsProof
import DivisionNormalize
import Batteries.Tactic.OpenPrivate

namespace Feelite.DecimalSum

open Aeneas.Std
open DecimalStorage (Fits)
open SumGroupsSpec
open DivisionSpec (exactValue)
open feelite_decnum.wide (Wide)
open private output_origin from SumGroupsSeparate
open private term_bound total_bound from SumSpanRejectionSmall
open private last_nonzero_iff from SumDecimalAlignmentInto
open DivisionCorePremises (wordsValue radix)

theorem machine_fits {q : ℚ} (h : Fits 76 q) : DivisionSpec.FitsStorage q := by
  obtain ⟨c, e, hc, lo, hi, eq⟩ := DecimalStorage.capacity h
  exact ⟨c, e, hc, ⟨lo, hi⟩, by rw [DivisionProof.decimalValue_eq, eq]⟩

private theorem reduced_bounds_at {d : ℕ} (cap : (d : ℤ) ≤ I64.max)
    (z : Decimal) (reduced : Reduced z)
    (fits : Fits d (exactValue z)) : -(d : ℤ) ≤ z.exponent.val ∧ z.exponent.val < (d : ℤ) := by
  have coeffAbs : (coeff z).natAbs = magnitude z := by
    cases hz : z.negative <;> simp [coeff, hz]
  have ne : coeff z ≠ 0 := by
    intro h
    exact reduced.1 (by rw [← coeffAbs, h]; rfl)
  change Fits d (DivisionSpec.decimalValue (coeff z) z.exponent.val) at fits
  rw [DivisionProof.decimalValue_eq] at fits
  have hi := DecimalStorage.exponent_lt ne fits
  have ten : ¬ (10 : ℤ) ∣ coeff z := by
    intro dvd
    have h := Int.natAbs_dvd_natAbs.mpr dvd
    rw [coeffAbs] at h
    exact reduced.2 (hi.trans_le cap) (Nat.mod_eq_zero_of_dvd h)
  exact ⟨((DecimalStorage.normalized ten d).mp fits).2.1, hi⟩

private theorem reduced_bounds (z : Decimal) (reduced : Reduced z)
    (fits : Fits 76 (exactValue z)) : -76 ≤ z.exponent.val ∧ z.exponent.val < 76 :=
  reduced_bounds_at (by rw [I64.max_eq]; decide) z reduced fits

private theorem converted_fits {d : ℕ} {xs ys : Group} (converted : Converted xs ys)
    (valid : ∀ x ∈ xs, Fits d (exactValue x)) :
    ∀ y ∈ ys, Fits d (exactValue y) := by
  induction converted with
  | nil => simp
  | @cons x y xs ys logical _ ih =>
    rw [List.forall_mem_cons] at valid ⊢
    exact ⟨logical.exact.symm ▸ valid.1, ih valid.2⟩

theorem span {xs ys zs : Group} {gs : List Group} {os : List Wide}
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (converted : Converted xs ys) (arranged : Arranged ys zs)
    (reduced : ∀ z ∈ zs, Reduced z) (partition : Partition zs gs) (outputs : Outputs gs os) :
    SumAcrossBandsSpec.Span 151 (kept os) := by
  have bounds : ∀ a ∈ kept os, -76 ≤ a.exponent.val ∧ a.exponent.val < 76 := by
    intro a ha
    obtain ⟨member, nonempty⟩ := List.mem_filter.mp ha
    obtain ⟨g, hg, origin⟩ := output_origin outputs member
    obtain ⟨z, hz, eq⟩ := origin (by intro empty; simp [empty] at nonempty)
    have inZs : z ∈ zs := partition.1 ▸ List.mem_flatten.mpr ⟨g, hg, hz⟩
    have inYs := (List.mem_filter.mp (arranged.1.mem_iff.mp inZs)).1
    rw [eq]
    exact reduced_bounds z (reduced z inZs) (converted_fits converted valid z inYs)
  intro a ha b hb
  have lo := (bounds a ha).1
  have hi := (bounds b hb).2
  omega

private theorem width {g : Group} {a : Wide} (produced : Produced g a)
    (nonempty : a.words.val ≠ []) (size : g.length ≤ 2 ^ 20)
    (bounded : ∀ x ∈ g, x.exponent.val + 98 ≤ a.exponent.val + 151) :
    a.words.val.length ≤ 8 := by
  let t := a.exponent.val
  have value : |SumBandFoldSpec.total g| = (wordsValue a.words.val : ℚ) * 10 ^ t := by
    rw [← produced.2.1.2.1, SignedSumAccumulatorSpec.value, DivisionProof.decimalValue_eq, abs_mul,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) _)]
    cases a.negative <;> simp [SignedSumAccumulatorSpec.signed, t]
  have pos : 0 < (10 : ℚ) ^ t := zpow_pos (by norm_num) _
  have scale : (10 : ℚ) ^ (t + 151 - 98) = 10 ^ (53 : ℕ) * (10 : ℚ) ^ t := by
    rw [show t + 151 - 98 = 53 + t by omega, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
    norm_num
  have limit : (2 : ℚ) ^ 20 * 2 ^ 256 * 10 ^ 53 < (radix : ℚ) ^ 8 := by
    exact_mod_cast (by decide : (2 : ℕ) ^ 20 * 2 ^ 256 * 10 ^ 53 < radix ^ 8)
  have small : (wordsValue a.words.val : ℚ) < (radix : ℚ) ^ 8 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    rw [← value]
    have count : (g.length : ℚ) ≤ 2 ^ 20 := by exact_mod_cast size
    have bound := total_bound g _ (fun x hx => term_bound x (t + 151) (bounded x hx))
    rw [scale] at bound
    refine lt_of_le_of_lt (bound.trans (mul_le_mul_of_nonneg_right count (by positivity))) ?_
    simp only [← mul_assoc]
    exact mul_lt_mul_of_pos_right limit pos
  have lt : wordsValue a.words.val < radix ^ 8 := by exact_mod_cast small
  have full := (last_nonzero_iff _ nonempty).mp produced.2.1.1.1
  by_contra! large
  exact lt.not_ge ((Nat.pow_le_pow_right (by decide : 0 < radix) (by omega : 8 ≤
    a.words.val.length - 1)).trans full)

theorem lower_width {gs : List Group} {os : List Wide} (outputs : Outputs gs os)
    (apart : gs.Pairwise Apart) (size : gs.flatten.length ≤ 2 ^ 20) :
    (kept os).Pairwise (fun a b => b.exponent.val ≤ a.exponent.val + 151 →
      a.words.val.length ≤ 8) := by
  unfold kept
  apply List.pairwise_filter.mpr
  induction outputs with
  | nil => exact List.Pairwise.nil
  | @cons g a gs os produced rest ih =>
    obtain ⟨before, after⟩ := List.pairwise_cons.mp apart
    rw [List.flatten_cons, List.length_append] at size
    refine List.pairwise_cons.mpr ⟨?_, ih after (by omega)⟩
    intro b member ha hb gap
    obtain ⟨h, hh, origin⟩ := output_origin rest member
    obtain ⟨y, hy, eq⟩ := origin (by intro empty; simp [empty] at hb)
    refine width produced (by intro empty; simp [empty] at ha) (by omega) ?_
    intro x hx
    rw [eq] at gap
    exact (before h hh x hx y hy).trans gap

section

open SumBandFoldSpec (total)
open feelite_decnum
open feelite_decnum.fixed_exact.normalized (separated_exact_sum_cannot_fit)

theorem grouped (contracts : SumGroupsSpec.Contracts)
    (xs : Group) (length : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) :
    (∃ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os) ∧
    ∀ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os →
      SumSpanRejectionSpec.PairCall zs (total xs) ∧ SumSpanRejectionSpec.WideCall (kept os) (total xs) ∧
        SumAcrossBandsSpec.ResultFor xs.length 151 (kept os) (total xs) := by
  obtain ⟨ready, all⟩ := SumAcrossBands.statement contracts xs length
  refine ⟨ready, ?_⟩
  rintro ys zs gs os ⟨converted, arranged, partition, outputs⟩
  obtain ⟨pair, groups⟩ := all ys zs converted arranged
  obtain ⟨_, wideCall, merge, _⟩ := groups gs os partition outputs
  obtain ⟨_, _, reduced⟩ := SumGroups.terms_correct xs ys zs converted arranged
  have covered := span valid converted arranged reduced partition outputs
  have room : SumAcrossBandsSpec.Room xs.length 151 := by
    unfold SumAcrossBandsSpec.Room SumAcrossBandsSpec.width SumBandFoldSpec.cap SumDecimalAlignmentSpec.count
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]
      omega
    · rw [h, U64.max_eq]
      omega
  exact ⟨pair, wideCall, merge 151 covered room⟩

theorem bands (contracts : SumGroupsSpec.Contracts)
    {xs ys zs : Group} {gs : List Group} {os : List wide.Wide}
    (length : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (ready : SumSpanRejectionSpec.Ready xs ys zs gs os) :
    (kept os).length ≤ 2 ∧
    ∀ a b rest, kept os = a :: b :: rest → rest = [] ∧
      ∃ k m p hit, SumSpanRejectionSpec.Gap a.exponent b.exponent k ∧ SumSpanRejectionSpec.Lower a m p ∧
        a.words.val.length ≤ 8 ∧ 98 ≤ k.val ∧ k.val ≤ 151 ∧
        separated_exact_sum_cannot_fit k m p = .ok hit ∧
        (hit = true ↔ 20 * a.words.val.length + 77 ≤ k.val) ∧
        (a.words.val.length = 1 → hit = true) ∧
        (hit = true → a.words.val.length ≤ 3 ∧ ¬ Fits 76 (total xs)) := by
  obtain ⟨converted, arranged, partition, outputs⟩ := ready
  obtain ⟨count, _, reduced⟩ := SumGroups.terms_correct xs ys zs converted arranged
  have covered := span valid converted arranged reduced partition outputs
  have widths := lower_width outputs partition.2.2 (by rw [partition.1]; exact count.trans length)
  have separate := SumGroups.separate gs os outputs partition.2.2
  obtain ⟨_, calls, _⟩ := ((SumAcrossBands.statement contracts xs length).2 ys zs converted arranged).2
    gs os partition outputs
  have two : (kept os).length ≤ 2 := by
    generalize kept os = live at separate covered ⊢
    rcases live with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
    · simp
    · simp
    · simp
    obtain ⟨ab, tailSep⟩ := List.pairwise_cons.mp separate
    have first := ab b List.mem_cons_self
    have next := (List.pairwise_cons.mp tailSep).1 c List.mem_cons_self
    have limit := covered a List.mem_cons_self c (by simp)
    omega
  refine ⟨two, ?_⟩
  intro a b rest eq
  obtain ⟨k, m, p, hit, _, _, gap, low, call, criterion, refuse⟩ := calls a b rest eq
  rw [eq] at separate covered two widths
  have minGap := (List.pairwise_cons.mp separate).1 b List.mem_cons_self
  have maxGap := covered a List.mem_cons_self b (by simp)
  have short := (List.pairwise_cons.mp widths).1 b List.mem_cons_self maxGap
  have exactGap := gap.exact
  simp only [List.length_cons] at two
  refine ⟨List.length_eq_zero_iff.mp (by omega), k, m, p, hit, gap, low, short, by omega, by omega,
    call, criterion, fun one => criterion.mpr (by omega), ?_⟩
  intro rejected
  have enough := criterion.mp rejected
  exact ⟨by omega, mt machine_fits (refuse rejected)⟩

end

end Feelite.DecimalSum
