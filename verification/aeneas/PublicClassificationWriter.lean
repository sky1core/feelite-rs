import PublicClassificationPremises
import Batteries.Tactic.OpenPrivate

namespace Feelite.PublicClassificationWriter

open Aeneas.Std PublicClassificationPremises PublicClassificationSpec

def lowDigits (word : Nat) : Nat → List Nat
  | 0 => []
  | width + 1 => word % 10 :: lowDigits (word / 10) width

def topDigits (top : Nat) : List Nat :=
  top % 10 :: if top / 10 = 0 then [] else topDigits (top / 10)
termination_by top
decreasing_by omega

def writerDigits (top : Nat) : List Nat → List Nat
  | [] => topDigits top
  | word :: rest => lowDigits word 19 ++ writerDigits top rest

inductive Split : Nat → List Nat → Nat → Prop where
  | done (top : Nat) : Split top [] top
  | step {n word q top rest} (large : 10^19 ≤ n)
      (division : n = q * 10^19 + word) (remainder : word < 10^19)
      (tail : Split q rest top) : Split n (word :: rest) top

private theorem low_eq (width word q : Nat) (hw : word < 10^width) (hq : 0 < q) :
    Nat.digits 10 (word + 10^width * q) = lowDigits word width ++ Nat.digits 10 q := by
  induction width generalizing word with
  | zero =>
    have : word = 0 := by simpa using hw
    simp [this, lowDigits]
  | succ k ih =>
    rw [pow_succ'] at hw ⊢
    have smaller : word / 10 < 10^k := by omega
    have step : word + 10 * 10^k * q = word % 10 + 10 * (word / 10 + 10^k * q) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.mod_add_div]
    rw [step, Nat.digits_add 10 (by decide) _ _ (by omega)
      (Or.inr (by have := Nat.mul_pos (by positivity : 0 < 10^k) hq; omega)),
      ih _ smaller, lowDigits, List.cons_append]

private theorem top_eq (top : Nat) (ht : 0 < top) :
    topDigits top = Nat.digits 10 top := by
  rw [topDigits, Nat.digits_def' (by decide) ht]
  split
  · rename_i h
    rw [h, Nat.digits_zero]
  · rw [top_eq _ (by omega)]
termination_by top
decreasing_by omega

theorem split_digits {n top : Nat} {blocks : List Nat} (h : Split n blocks top) :
    writerDigits top blocks = if n = 0 then [0] else Nat.digits 10 n := by
  induction h with
  | done top =>
    rw [writerDigits]
    split
    · subst top; rw [topDigits]; rfl
    · exact top_eq top (by omega)
  | @step n word q top rest large div rem _ ih =>
    have pos : 0 < q := by omega
    rw [Nat.add_comm, Nat.mul_comm] at div
    rw [writerDigits, ih, ite_eq_right (Nat.ne_of_gt pos), ite_eq_right (by omega),
      div, low_eq _ _ _ rem pos]

def WriterResult (f : CoefficientDigitsFn) : Prop :=
  ∀ coefficient buffer, ∃ first updated blocks top,
    f coefficient buffer = .ok (first, updated) ∧
    Split (coefficientValue coefficient) blocks top ∧
    first.val + (writerDigits top blocks).length = 78 ∧
    updated.val.take first.val = buffer.val.take first.val ∧
    (updated.val.drop first.val).map (fun b => b.val) =
      (writerDigits top blocks).reverse.map (fun d => 48 + d)

private theorem ascii_eq {n top : Nat} {blocks : List Nat} (h : Split n blocks top) :
    (asciiDigits n).map (fun b => b.val) =
      (writerDigits top blocks).reverse.map (fun d => 48 + d) := by
  rw [split_digits h]
  unfold asciiDigits
  split
  · rfl
  · simp only [List.map_pmap, U8.ofNatCore_val_eq, List.pmap_eq_map]

theorem writer_digits {f : CoefficientDigitsFn} (hw : WriterResult f) :
    CoefficientDigitsPremise f := by
  intro c b
  obtain ⟨i, u, blocks, top, hf, hs, hi, hp, hb⟩ := hw c b
  have ha := ascii_eq hs
  have heq : u.val.drop i.val = asciiDigits (coefficientValue c) :=
    List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) (hb.trans ha.symm)
  have hlen := congrArg List.length ha
  simp only [List.length_map, List.length_reverse] at hlen
  refine ⟨i, u, hf, by omega, ?_⟩
  rw [← heq, ← hp, List.take_append_drop]

private theorem split_exists (n : Nat) : ∃ blocks top, Split n blocks top ∧ top < 10^19 := by
  by_cases h : n < 10^19
  · exact ⟨[], n, .done n, h⟩
  · obtain ⟨bs, t, hs, ht⟩ := split_exists (n / 10^19)
    exact ⟨n % 10^19 :: bs, t,
      .step (by omega) (by omega) (by omega) hs, ht⟩
termination_by n
decreasing_by omega

theorem writer_iff (f : CoefficientDigitsFn) :
    WriterResult f ↔ CoefficientDigitsPremise f := by
  refine ⟨writer_digits, ?_⟩
  intro hf c b
  obtain ⟨i, u, h, hi, hu⟩ := hf c b
  obtain ⟨bs, top, hs, _⟩ := split_exists (coefficientValue c)
  have hd := ascii_eq hs
  have lengths := congrArg List.length hd
  simp only [List.length_map, List.length_reverse] at lengths
  have total := congrArg List.length hu
  simp only [u.property, b.property, List.length_append, List.length_take] at total
  change 78 = min i.val 78 + (asciiDigits (coefficientValue c)).length at total
  have hprefix : (b.val.take i.val).length = i.val := by
    rw [List.length_take, b.property]
    change min i.val 78 = i.val
    omega
  refine ⟨i, u, bs, top, h, hs, by omega, ?_, ?_⟩
  · rw [hu]
    simpa only [hprefix] using
      List.take_left (l₁ := b.val.take i.val) (l₂ := asciiDigits (coefficientValue c))
  · rw [hu]
    simpa only [hprefix] using
      congrArg (List.map (fun b : U8 => b.val))
        (List.drop_left (l₁ := b.val.take i.val) (l₂ := asciiDigits (coefficientValue c))) |>.trans hd

theorem unique {f g : CoefficientDigitsFn}
    (a : CoefficientDigitsPremise f) (b : CoefficientDigitsPremise g) : f = g := by
  funext c buf
  obtain ⟨i, u, hf, hi, hu⟩ := a c buf
  obtain ⟨j, v, hg, hj, hv⟩ := b c buf
  have first : i = j := UScalar.eq_of_val_eq (hi.trans hj.symm)
  subst j
  have updated : u = v := (Aeneas.Std.Array.eq_iff u v).mpr (hu.trans hv.symm)
  subst v
  exact hf.trans hg.symm

theorem contract_iff {f g : CoefficientDigitsFn} (model : WriterResult g) :
    CoefficientDigitsPremise f ↔ f = g :=
  ⟨fun h => unique h (writer_digits model), fun same =>
    same.symm ▸ writer_digits model⟩

open private coefficientDigitsModel coefficientDigitsModel_satisfies from PublicClassificationPremises

theorem writerPremisesJointlySatisfiable :
    ∃ f : CoefficientDigitsFn, WriterResult f :=
  ⟨coefficientDigitsModel, (writer_iff _).mpr coefficientDigitsModel_satisfies⟩

#print axioms split_digits
#print axioms writer_digits
#print axioms writerPremisesJointlySatisfiable
end Feelite.PublicClassificationWriter
