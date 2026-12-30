import DecimalSumSpan
import MeanKernelProof
import SumStorageContract

namespace Feelite.DecimalSum

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open SumAcrossBandsSpec (Run)
open SumBandFoldSpec (total zero)
open SumGroupsSpec (Group kept)
open DivisionSpec (FixedExactDecimal exactValue FitsStorage toFixed)
open DivisionCorePremises (NormalizeResult)
open StoredResultSpec (Stored)
open DivisionNormalizeCanonical (Canonical)
open feelite_decnum
open fixed_exact.normalized (separated_exact_sum_cannot_fit separated_fixed_sum_cannot_fit)

def Required (q : ℚ) : NormalizeResult → Prop
  | .Ok v => Fits 76 q ∧ exactValue (toFixed v) = q ∧ Canonical (toFixed v)
  | .Err .Unrepresentable => ¬ Fits 76 q

theorem stored_iff (q : ℚ) (r : NormalizeResult) (stored : Stored q r) :
    Required q r ↔ (FitsStorage q → Fits 76 q) := by
  cases r with
  | Ok v =>
    have can : FitsStorage q := (DivisionProof.stored_iff_fits _).mp ⟨toFixed v, stored.1⟩
    exact ⟨fun h _ => h.1, fun agrees => ⟨agrees can, stored⟩⟩
  | Err err =>
    cases err
    exact ⟨fun _ possible => False.elim (stored possible), fun _ => mt machine_fits stored⟩

theorem machine_ok (q : ℚ) (r : NormalizeResult)
    (fits : FitsStorage q) (stored : Stored q r) :
    ∃ v, r = .Ok v ∧ exactValue (toFixed v) = q ∧ Canonical (toFixed v) := by
  cases r with
  | Ok v => exact ⟨v, rfl, stored⟩
  | Err err =>
    cases err
    exact False.elim (stored fits)

theorem stored_ok (q : ℚ) (r : NormalizeResult) (fits : Fits 76 q) (stored : Stored q r) :
    ∃ v, r = .Ok v ∧ exactValue (toFixed v) = q ∧ Canonical (toFixed v) :=
  machine_ok q r (machine_fits fits) stored

def Success (q : ℚ) (zs : Group) (live : List wide.Wide) : Prop :=
  (∀ x y, zs = [x, y] → ∃ k, SumSpanRejectionSpec.Gap x.exponent y.exponent k ∧
    separated_fixed_sum_cannot_fit k = .ok false) ∧
  (∀ a b rest, live = a :: b :: rest → ∃ k m p,
    SumSpanRejectionSpec.Gap a.exponent b.exponent k ∧ SumSpanRejectionSpec.Lower a m p ∧
    separated_exact_sum_cannot_fit k m p = .ok false) ∧
  (∃ last, Run (live.headD zero) live.tail last) ∧
  ∀ last, Run (live.headD zero) live.tail last →
    ∃ v, wide.mean.store_sum last = .ok (.Ok v) ∧ exactValue v = q ∧ Canonical v

def SumTarget : Prop :=
  SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch →
    ∀ xs : Group, xs ≠ [] → xs.length ≤ 2 ^ 20 →
      (∀ x ∈ xs, Fits 76 (exactValue x)) → Fits 76 (total xs) →
      (∃ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os) ∧
      ∀ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os → Success (total xs) zs (kept os)

def Paths (q : ℚ) (zs : Group) (live : List wide.Wide) : Prop :=
  SumSpanRejectionSpec.PairCall zs q ∧ SumSpanRejectionSpec.WideCall live q ∧
  (∃ last, Run (live.headD zero) live.tail last) ∧
  ∀ last, Run (live.headD zero) live.tail last →
    ∃ r, wide.mean.store_sum last = .ok r ∧
      let raw : NormalizeResult := match r with
        | .Ok d => .Ok (.Wide d)
        | .Err e => .Err e
      Stored q raw ∧ (Required q raw ↔ (FitsStorage q → Fits 76 q))

theorem paths (contracts : SumGroupsSpec.Contracts) (premises : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch)
    (xs : Group) (length : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) :
    (∃ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os) ∧
    ∀ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os → Paths (total xs) zs (kept os) := by
  obtain ⟨ready, all⟩ := grouped contracts xs length valid
  refine ⟨ready, ?_⟩
  intro ys zs gs os prepared
  obtain ⟨pair, wideCall, _, existsRun, final⟩ := all ys zs gs os prepared
  refine ⟨pair, wideCall, existsRun, ?_⟩
  intro last run
  obtain ⟨state, _, value, _⟩ := final last run
  obtain ⟨r, finish, stored⟩ :=
    MeanKernel.finish_run premises view last.words last.exponent last.negative state.1
  rw [← value]
  exact ⟨r, (SumStorage.forwards last.words last.exponent last.negative).trans finish,
    stored, stored_iff _ _ stored⟩

theorem machine_success (q : ℚ) (zs : Group) (live : List wide.Wide)
    (p : Paths q zs live) (fits : FitsStorage q) : Success q zs live := by
  obtain ⟨pair, wideCall, existsRun, final⟩ := p
  refine ⟨?_, ?_, existsRun, ?_⟩
  · intro x y eq
    obtain ⟨k, hit, gap, call, _, refuse⟩ := pair x y eq
    cases hit
    · exact ⟨k, gap, call⟩
    · exact False.elim (refuse rfl fits)
  · intro a b rest eq
    obtain ⟨k, m, p, hit, _, _, gap, lower, call, _, refuse⟩ := wideCall a b rest eq
    cases hit
    · exact ⟨k, m, p, gap, lower, call⟩
    · exact False.elim (refuse rfl fits)
  · intro last run
    obtain ⟨r, finish, stored, _⟩ := final last run
    cases r with
    | Ok v => exact ⟨v, finish, stored⟩
    | Err e =>
      cases e
      exact False.elim (stored fits)

theorem sum : SumTarget := by
  intro contracts premises view xs _ length valid fits
  obtain ⟨ready, all⟩ := paths contracts premises view xs length valid
  exact ⟨ready, fun ys zs gs os prepared =>
    machine_success _ _ _ (all ys zs gs os prepared) (machine_fits fits)⟩

theorem same_result (q : ℚ) (zs zs' : Group) (live live' : List wide.Wide)
    (left : Success q zs live) (right : Success q zs' live')
    (a b : wide.Wide) (l : Run (live.headD zero) live.tail a)
    (r : Run (live'.headD zero) live'.tail b) :
    ∃ v, wide.mean.store_sum a = .ok (.Ok v) ∧ wide.mean.store_sum b = .ok (.Ok v) ∧
      exactValue v = q ∧ Canonical v := by
  obtain ⟨v, lv, qv, cv⟩ := left.2.2.2 a l
  obtain ⟨u, ru, qu, cu⟩ := right.2.2.2 b r
  have eq := DivisionNormalizeCanonical.canonical_unique cv cu (qv.trans qu.symm)
  exact ⟨v, lv, eq.symm ▸ ru, qv, cv⟩

theorem permuted (xs ys : Group) (perm : xs.Perm ys)
    (zs zs' : Group) (live live' : List wide.Wide)
    (left : Success (total xs) zs live) (right : Success (total ys) zs' live')
    (a b : wide.Wide) (l : Run (live.headD zero) live.tail a)
    (r : Run (live'.headD zero) live'.tail b) :
    wide.mean.store_sum a = wide.mean.store_sum b := by
  have eq : total xs = total ys := (perm.map exactValue).sum_eq
  rw [← eq] at right
  obtain ⟨_, lhs, rhs, _⟩ := same_result _ _ _ _ _ left right _ _ l r
  exact lhs.trans rhs.symm

#print axioms paths
#print axioms bands
#print axioms sum
#print axioms same_result
#print axioms permuted

end Feelite.DecimalSum
