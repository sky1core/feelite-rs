import TranscendentalIntervalKernelSpec
import TranscendentalIntervalKernelWidth
import LogSeriesBoundsGrid
import DivisionWordProofs

/-!
The extracted `exp_reduced` computes the natural-number model `expReduced` of
`TranscendentalIntervalKernelMath`, given the word-level statements of `TranscendentalIntervalKernelSpec`.
-/

namespace Feelite.TranscendentalIntervalKernelExp

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked)
open TranscendentalIntervalKernelMath
open TranscendentalIntervalKernelWidth
open TranscendentalIntervalKernelSpec
open feelite_decnum
open feelite_decnum.fixed_exp_log

/-- Conclusions of the word-level statements used by the Taylor loop. -/
structure SeriesOps : Prop where
  add : ∀ a b : W7, V a + V b < cap → ∃ r, grid_add a b = .ok r ∧ V r = V a + V b
  mulWord : ∀ (a : W7) (n : U64), V a * n.val < cap →
    ∃ r, mul_word a n = .ok r ∧ V r = V a * n.val
  plus : ∀ a b : Interval, V a.lo + V b.lo < cap → V a.hi + V b.hi < cap →
    ∃ r, a.plus b = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.plus (toNI a) (toNI b)
  dividedByWord : ∀ (a : Interval) (d : U64), 0 < d.val → V a.hi + 1 < cap →
    ∃ r, a.divided_by_word d = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.divWord (toNI a) d.val
  times : ∀ a b : Interval,
    (TranscendentalIntervalKernelMath.times (toNI a) (toNI b)).lo < cap →
    (TranscendentalIntervalKernelMath.times (toNI a) (toNI b)).hi < cap →
    ∃ r, a.times b = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.times (toNI a) (toNI b)

theorem cap_big : 1000 * U < cap := by
  unfold U cap radix
  decide +kernel

theorem V_grid : V GRID = U := by
  unfold V U
  decide +kernel

theorem times_bounds {t x : NI} (ht : t.lo ≤ t.hi) (ht5 : t.hi ≤ 5 * U) (hx : x.lo ≤ x.hi)
    (hx3 : x.hi ≤ 3 * U) :
    (TranscendentalIntervalKernelMath.times t x).lo ≤ 15 * U ∧ (TranscendentalIntervalKernelMath.times t x).hi ≤ 15 * U + 1 := by
  have h1 : t.hi * x.hi / U ≤ 15 * U := Nat.div_le_of_le_mul (by nlinarith)
  have h2 := up_le (t.hi * x.hi) U
  have h3 : t.lo * x.lo / U ≤ t.hi * x.hi / U := Nat.div_le_div_right (Nat.mul_le_mul ht hx)
  constructor
  · show t.lo * x.lo / U ≤ _
    omega
  · show up (t.hi * x.hi) U ≤ _
    omega

/-- One loop iteration on the extracted intervals. -/
theorem series_step (w : SeriesOps) (x term sum : Interval) (n : ℕ) (j : U64)
    (hx : V x.lo ≤ V x.hi) (hx3 : V x.hi ≤ 3 * U) (hj : j.val = n + 1) (hn : n ≤ 128)
    (hterm : toNI term = (run (toNI x) n).1) (hsum : toNI sum = (run (toNI x) n).2) :
    ∃ i term1 sum1, term.times x = .ok i ∧ i.divided_by_word j = .ok term1 ∧
      sum.plus term1 = .ok sum1 ∧
      toNI term1 = (run (toNI x) (n + 1)).1 ∧ toNI sum1 = (run (toNI x) (n + 1)).2 := by
  have hxo : (toNI x).lo ≤ (toNI x).hi := hx
  have hx3' : (toNI x).hi ≤ 3 * U := hx3
  have hcap := cap_big
  have hU := U_pos
  have hto := (run_ordered hxo n).1
  have ht5 := term_hi_le_five hx3' n
  have hb := times_bounds hto ht5 hxo hx3'
  rw [← hterm] at hb
  obtain ⟨i, hi, hiv⟩ := w.times term x (by omega) (by omega)
  have hihi : V i.hi ≤ 15 * U + 1 := by
    have : (toNI i).hi ≤ 15 * U + 1 := by rw [hiv]; exact hb.2
    exact this
  obtain ⟨term1, ht1, ht1v⟩ := w.dividedByWord i j (by omega) (by omega)
  have e1 : toNI term1 = (run (toNI x) (n + 1)).1 := by
    rw [ht1v, hiv, hterm, hj]; rfl
  have ht1o := (run_ordered hxo (n + 1)).1
  have ht15 := term_hi_le_five hx3' (n + 1)
  have hso := (run_ordered hxo n).2
  have hs5 := sum_hi_le hx3' n
  have a1 : V term1.hi ≤ 5 * U := by
    have : (toNI term1).hi ≤ 5 * U := by rw [e1]; exact ht15
    exact this
  have a2 : V term1.lo ≤ V term1.hi := by
    have : (toNI term1).lo ≤ (toNI term1).hi := by rw [e1]; exact ht1o
    exact this
  have a3 : V sum.hi ≤ (n + 1) * (5 * U) := by
    have : (toNI sum).hi ≤ (n + 1) * (5 * U) := by rw [hsum]; exact hs5
    exact this
  have a4 : V sum.lo ≤ V sum.hi := by
    have : (toNI sum).lo ≤ (toNI sum).hi := by rw [hsum]; exact hso
    exact this
  have a5 : (n + 1) * (5 * U) ≤ 129 * (5 * U) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨sum1, hs1, hs1v⟩ := w.plus sum term1 (by omega) (by omega)
  refine ⟨i, term1, sum1, hi, ht1, hs1, e1, ?_⟩
  rw [hs1v, hsum, e1]; rfl

abbrev State := core.ops.range.RangeInclusive U64 × Interval × Interval

theorem series_loop (w : SeriesOps) (x one : Interval)
    (hx : V x.lo ≤ V x.hi) (hx3 : V x.hi ≤ 3 * U) (hone : toNI one = ⟨U, U⟩)
    (it : core.ops.range.RangeInclusive U64) (hs : it.start.val = 1)
    (he : it.«end».val = 128) (hex : it.exhausted = false) :
    ∃ term sum, exp_reduced_loop it x one one = .ok (term, sum) ∧
      toNI term = (run (toNI x) 128).1 ∧ toNI sum = (run (toNI x) 128).2 := by
  let inv (st : State) : Prop :=
    ∃ n, toNI st.2.1 = (run (toNI x) n).1 ∧ toNI st.2.2 = (run (toNI x) n).2 ∧
      st.1.«end».val = 128 ∧
      ((st.1.exhausted = false ∧ st.1.start.val = n + 1 ∧ n < 128) ∨
        (st.1.exhausted = true ∧ n = 128 ∧ st.1.start.val = 128))
  let post (r : Interval × Interval) : Prop :=
    toNI r.1 = (run (toNI x) 128).1 ∧ toNI r.2 = (run (toNI x) 128).2
  have main : exp_reduced_loop it x one one ⦃ post ⦄ := by
    unfold exp_reduced_loop
    apply loop.spec_decr_nat
      (fun st : State => (129 - st.1.start.val) + (if st.1.exhausted then 0 else 1)) inv post
    · rintro ⟨it, term, sum⟩ ⟨n, hterm, hsum, hend, hcase⟩
      unfold exp_reduced_loop.body
      apply WP.spec_bind
        (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U64_spec it)
      rintro ⟨o, it'⟩ hnext
      simp only [WP.uncurry'] at hnext
      simp only at hterm hsum hend hcase
      rcases hcase with ⟨hexh, hstart, hn⟩ | ⟨hexh, hn, hstart⟩
      · have hne : ¬ (it.exhausted = true ∨ it.«end».val < it.start.val) := by
          rw [hexh, hend, hstart]; simp; omega
        simp only [hne, ↓reduceIte] at hnext
        by_cases hlt : it.start.val < it.«end».val
        · simp only [hlt, ↓reduceIte] at hnext
          obtain ⟨ho, hst', hend', hex'⟩ := hnext
          obtain ⟨i, term1, sum1, hi, ht1, hs1, e1, e2⟩ :=
            series_step w x term sum n it.start hx hx3 hstart (by omega) hterm hsum
          subst ho
          show (do
            let i ← term.times x
            let term1 ← i.divided_by_word it.start
            let sum1 ← sum.plus term1
            Result.ok (ControlFlow.cont (it', term1, sum1))) ⦃ _ ⦄
          rw [hi, Std.bind_ok, ht1, Std.bind_ok, hs1, Std.bind_ok, WP.spec_ok]
          have hst2 : it'.start.val = n + 1 + 1 := by omega
          have hn2 : n + 1 < 128 := by omega
          refine ⟨⟨n + 1, e1, e2, by rw [hend', hend], Or.inl ⟨hex', hst2, hn2⟩⟩, ?_⟩
          show (129 - it'.start.val + if it'.exhausted = true then 0 else 1) <
            (129 - it.start.val + if it.exhausted = true then 0 else 1)
          rw [hex', hexh]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [hlt, ↓reduceIte] at hnext
          obtain ⟨ho, hst', hend', hex'⟩ := hnext
          obtain ⟨i, term1, sum1, hi, ht1, hs1, e1, e2⟩ :=
            series_step w x term sum n it.start hx hx3 hstart (by omega) hterm hsum
          subst ho
          show (do
            let i ← term.times x
            let term1 ← i.divided_by_word it.start
            let sum1 ← sum.plus term1
            Result.ok (ControlFlow.cont (it', term1, sum1))) ⦃ _ ⦄
          rw [hi, Std.bind_ok, ht1, Std.bind_ok, hs1, Std.bind_ok, WP.spec_ok]
          have hn' : n + 1 = 128 := by omega
          refine ⟨⟨n + 1, e1, e2, by rw [hend', hend],
            Or.inr ⟨hex', hn', by rw [hst', hstart, hn']⟩⟩, ?_⟩
          show (129 - it'.start.val + if it'.exhausted = true then 0 else 1) <
            (129 - it.start.val + if it.exhausted = true then 0 else 1)
          rw [hex', hexh, hst']
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      · have hyes : it.exhausted = true ∨ it.«end».val < it.start.val := Or.inl hexh
        simp only [hyes, ↓reduceIte] at hnext
        obtain ⟨ho, _⟩ := hnext
        subst ho
        show (Result.ok (ControlFlow.done (term, sum))) ⦃ _ ⦄
        rw [WP.spec_ok]
        subst hn
        exact ⟨hterm, hsum⟩
    · refine ⟨0, ?_, ?_, he, Or.inl ⟨hex, by omega, by omega⟩⟩
      · exact hone
      · exact hone
  obtain ⟨⟨term, sum⟩, hrun, hpost⟩ := checked main
  exact ⟨term, sum, hrun, hpost.1, hpost.2⟩

theorem terms_val : (UScalar.cast .U64 EXP_TERMS).val = 128 := by
  rw [UScalar.cast_val_eq]
  simp [EXP_TERMS]

/-- The extracted `exp_reduced` equals the natural-number model. -/
theorem exp_reduced_correct (w : SeriesOps) (x : Interval)
    (hx : V x.lo ≤ V x.hi) (hx3 : V x.hi ≤ 3 * U) :
    ∃ r, exp_reduced x = .ok r ∧ toNI r = expReduced (toNI x) 128 := by
  have hcap := cap_big
  have hU := U_pos
  have hxo : (toNI x).lo ≤ (toNI x).hi := hx
  have hx3' : (toNI x).hi ≤ 3 * U := hx3
  let one : Interval := { lo := GRID, hi := GRID }
  have hone : toNI one = ⟨U, U⟩ := by
    show (⟨V GRID, V GRID⟩ : NI) = ⟨U, U⟩
    rw [V_grid]
  obtain ⟨term, sum, hloop, hterm, hsum⟩ :=
    series_loop w x one hx hx3 hone ⟨1#u64, UScalar.cast .U64 EXP_TERMS, false⟩ rfl terms_val rfl
  obtain ⟨j, hj, hjv⟩ := checked (U64.add_spec (x := UScalar.cast .U64 EXP_TERMS) (y := 1#u64)
    (by rw [terms_val]; scalar_tac))
  have hj' : j.val = 128 + 1 := by rw [hjv, terms_val]; rfl
  -- the tail term is term 129 of the model
  have hxo' := hxo
  have hto := (run_ordered hxo 128).1
  have ht5 := term_hi_le_five hx3' 128
  have hb := times_bounds hto ht5 hxo hx3'
  rw [← hterm] at hb
  obtain ⟨i, hi, hiv⟩ := w.times term x (by omega) (by omega)
  have hihi : V i.hi ≤ 15 * U + 1 := by
    have : (toNI i).hi ≤ 15 * U + 1 := by rw [hiv]; exact hb.2
    exact this
  obtain ⟨next, hnext, hnextv⟩ := w.dividedByWord i j (by omega) (by omega)
  have enext : toNI next = (run (toNI x) 129).1 := by
    rw [hnextv, hiv, hterm, hj']; rfl
  have hn9 : V next.hi ≤ 9 := by
    have : (toNI next).hi ≤ 9 := by rw [enext]; exact tail_hi_le hx3'
    exact this
  obtain ⟨a, ha, hav⟩ := w.mulWord next.hi 2#u64 (by
    have : (2#u64).val = 2 := rfl
    rw [this]; omega)
  have hs5 : V sum.hi ≤ 129 * (5 * U) := by
    have : (toNI sum).hi ≤ (128 + 1) * (5 * U) := by rw [hsum]; exact sum_hi_le hx3' 128
    exact this
  have hav' : V a = V next.hi * 2 := hav
  obtain ⟨a1, ha1, ha1v⟩ := w.add sum.hi a (by omega)
  refine ⟨{ sum with hi := a1 }, ?_, ?_⟩
  · unfold exp_reduced
    simp only [Interval.exact, Std.bind_ok, lift, core.ops.range.RangeInclusive.new]
    rw [hloop]
    simp only [Std.bind_ok, hj]
    show (do
      let p ← term.times x
      let q ← p.divided_by_word j
      let r ← mul_word q.hi 2#u64
      let t ← grid_add sum.hi r
      Result.ok ({ lo := sum.lo, hi := t } : Interval)) = _
    simp only [hi, hnext, ha, ha1, bind_tc_ok]
  · show (⟨V sum.lo, V a1⟩ : NI) = _
    have e : expReduced (toNI x) 128 =
        ⟨(run (toNI x) 128).2.lo, (run (toNI x) 128).2.hi + 2 * (run (toNI x) 129).1.hi⟩ := rfl
    rw [e, ha1v, hav', ← hsum, ← enext]
    show (⟨V sum.lo, V sum.hi + V next.hi * 2⟩ : NI) = ⟨V sum.lo, V sum.hi + 2 * V next.hi⟩
    rw [Nat.mul_comm]

#print axioms exp_reduced_correct

end Feelite.TranscendentalIntervalKernelExp
