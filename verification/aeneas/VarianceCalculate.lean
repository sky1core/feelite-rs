import VarianceFinish

namespace Feelite.VarianceCalculate

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionCorePremises (radix wordsValue)
open SumDecimalAlignmentSpec (Clean Words)
open SampleVarianceMomentSpec (Basis Profile nonzero aligned folded samples slot difference outputExp variance)
open DivisionProof (checked)
open VarianceWords VarianceFold VarianceFinish
open feelite_decnum
open RootCall.feelite_decnum.wide.mean.limb_workspace
open RootCall.eval.builtin_aggregate.variance (Plan Slot VarianceNumerator)

open private bounded from VarianceFold

abbrev Decimals := alloc.vec.Vec FixedExactDecimal
abbrev Traverse := Decimals → Result Iter
noncomputable abbrev each : Traverse :=
  RootCall.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global

def Iteration (f : Traverse) : Prop :=
  ∀ xs, ∃ it, f xs = .ok it ∧ it.slice.val.drop it.i = xs.val

private theorem split (s : Words) (width : Usize) (w k : ℕ)
    (hw : width.val = w) (len : s.val.length = w + k) :
    ∃ x y back, core.slice.Slice.split_at_mut s width = .ok ((x, y), back) ∧
      x.val.length = w ∧ y.val.length = k ∧
      ∀ a b : Words, a.val.length = w → b.val.length = k →
        (back (a, b)).val = a.val ++ b.val ∧ (back (a, b)).val.length = s.val.length := by
  obtain ⟨⟨⟨x, y⟩, back⟩, call, hx, hy, _, _, join⟩ := checked
    (core.slice.Slice.split_at_mut.spec s width (by change _ ≤ s.val.length; omega))
  change x.val.length = width.val at hx
  change y.val.length = s.val.length - width.val at hy
  refine ⟨x, y, back, call, by omega, by omega, ?_⟩
  intro a b ha hb
  exact join a b (ha.trans hw.symm) (by change b.val.length = s.val.length - _; omega)

private theorem exponent (b : I64) :
    ∃ e, RootCall.eval.builtin_aggregate.variance.Basis.squared_exponent b = .ok e ∧
      e.val = 2 * b.val := by
  obtain ⟨e, run, eq⟩ := checked (I128.mul_spec (x := core.convert.num.FromI128I64.from b)
    (y := 2#i128) (by rw [core.convert.num.FromI128I64.from_val_eq]; scalar_tac)
    (by rw [core.convert.num.FromI128I64.from_val_eq]; scalar_tac))
  rw [core.convert.num.FromI128I64.from_val_eq, mul_comm] at eq
  exact ⟨e, by simpa only [RootCall.eval.builtin_aggregate.variance.Basis.squared_exponent,
    Std.lift, Std.bind_ok] using run, eq⟩

private theorem dimensions (x : U128) (small : x.val ≤ 12) :
    ∃ twice width n : Usize,
      (2#usize * UScalar.cast .Usize x : Result Usize) = .ok twice ∧
      (twice + 3#usize : Result Usize) = .ok width ∧
      (6#usize * width : Result Usize) = .ok n ∧ width.val = slot x.val ∧ n.val = 6 * slot x.val := by
  have cap : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]
    · rw [h, U64.max_eq]; decide
  have cast : (UScalar.cast .Usize x).val = x.val := by
    have ok := UScalar.cast_inBounds_spec .Usize x (by scalar_tac)
    simpa only [Std.lift, WP.spec_ok] using ok
  obtain ⟨twice, mul, ht⟩ := checked
    (Usize.mul_spec (x := 2#usize) (y := UScalar.cast .Usize x) (by scalar_tac))
  obtain ⟨width, add, hw⟩ := checked (Usize.add_spec (x := twice) (y := 3#usize) (by scalar_tac))
  obtain ⟨n, total, hn⟩ := checked (Usize.mul_spec (x := 6#usize) (y := width) (by scalar_tac))
  refine ⟨twice, width, n, mul, add, total, ?_, ?_⟩ <;>
    simp only [hn, hw, ht, cast, slot] <;> rfl

private theorem truncate (a : SampleRatioLeaves.Arithmetic)
    (xs rest : Words) (back : Words × Words → Words) (joined : (back (xs, rest)).val = xs.val ++ rest.val)
    (u : Usize) {n : ℕ} (clean : Clean xs.val u.val n) :
    ∃ v, feelite_decnum.alloc.vec.Vec.truncate alloc.alloc.Global
        (⟨back (xs, rest)⟩ : alloc.vec.Vec U64) u = .ok v ∧
      wordsValue v.slice.val = n ∧ v.slice.val.length = u.val := by
  obtain ⟨v, run, eq⟩ := a.shared.buffer.truncate (⟨back (xs, rest)⟩ : alloc.vec.Vec U64) u
  change v.slice.val = (back (xs, rest)).val.take u.val at eq
  rw [joined, List.take_append_of_le_length clean.1] at eq
  exact ⟨v, run, by rw [eq, clean.2.1], by rw [eq, List.length_take_of_le clean.1]⟩

theorem moments {xs : List FixedExactDecimal} {w : ℕ} {b : I64}
    (p : Profile xs b w) :
    SampleVarianceMomentSpec.Exact xs b (folded (samples xs b)) := by
  obtain ⟨sum, squares⟩ := SampleVarianceMoment.fold_correct xs b (by
    intro x mem
    obtain ⟨_, row, _⟩ := p.1 x mem
    exact row.value)
  exact SampleVarianceMoment.exact_moments SampleVarianceMoment.pair_identity xs b _ sum squares

theorem calculate (a : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each)
    {xs : List FixedExactDecimal} (p : Plan)
    (values : p.values.val = nonzero xs) (count : p.samples.val = xs.length)
    (profile : Profile xs p.base p.aligned_words.val) (small : p.aligned_words.val ≤ 12) :
    let st := folded (samples xs p.base)
    let total := (difference xs.length st).toNat
    ∃ v, Plan.calculate p = .ok (v, p.denominator) ∧ wordsValue v.words.slice.val = total ∧
      v.exponent.val = outputExp total p.base ∧ v.words.slice.val.length ≤ slot p.aligned_words.val := by
  have len : xs.length < radix := by
    rw [← count]
    exact U64.lt_succ_max p.samples
  let w := p.aligned_words.val
  let st := folded (samples xs p.base)
  let total := (difference xs.length st).toNat
  obtain ⟨twice, width, n, mul, inc, times, hwidth, htotal⟩ := dimensions p.aligned_words small
  obtain ⟨buf, create, _, lenBuf⟩ := checked
    (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 n rfl)
  have six : buf.slice.val.length = 6 * slot w := lenBuf.trans htotal
  obtain ⟨dest, tail, join, first, destLen, tlen, restore⟩ :=
    split buf.slice width (slot w) (5 * slot w) hwidth (by omega)
  obtain ⟨row, t1, back1, firstRow, rowLen, len1, restore1⟩ :=
    split tail width (slot w) (4 * slot w) hwidth (by omega)
  obtain ⟨square, t2, back2, firstSq, sqLen, len2, restore2⟩ :=
    split t1 width (slot w) (3 * slot w) hwidth (by omega)
  obtain ⟨sum, t3, back3, firstSum, sumLen, len3, restore3⟩ :=
    split t2 width (slot w) (2 * slot w) hwidth (by omega)
  obtain ⟨squares, alt, back4, firstSqs, squaresLen, altLen, restore4⟩ :=
    split t3 width (slot w) (slot w) hwidth (by omega)
  obtain ⟨it, start, items⟩ := iter p.values
  obtain ⟨r, s, t, u, v, z, ⟨tmp, tSum, tSquares⟩, loopRun, state, lengths⟩ :=
    VarianceFold.calculate a mac combine len profile it (items.trans values)
      (fun x y z => (x, y, z)) (fun _ _ _ h => h)
      row square alt sum squares rowLen sqLen altLen sumLen squaresLen
  have fit : SampleVarianceMomentSpec.Bounds p.samples.val w st := by
    rw [count]
    exact bounded len profile (todo := []) (done := nonzero xs) (List.append_nil _).symm
  have order : st.1 ^ 2 ≤ p.samples.val * st.2 := by
    rw [count]; exact (moments profile).ordered
  obtain ⟨vs, ts, left, newRow, right, newSq, big, little, used, result,
      vRun, mulL, tRun, mulR, bigRun, smallRun, sub, newLen, nsLen, resLen, clean⟩ :=
    numerator a mac combine p.samples fit order state dest destLen
  rw [count] at clean
  have h4 := (restore4 tSquares tmp lengths.2.2 lengths.1).2.trans len3
  have h3 := (restore3 tSum _ lengths.2.1 h4).2.trans len2
  have h2 := (restore2 newSq _ nsLen h3).2.trans len1
  have h1 := (restore1 newRow _ newLen h2).2.trans tlen
  obtain ⟨out, trunc, resultEq, finalLen⟩ :=
    truncate a result _ join (restore result _ resLen h1).1 used clean
  have room := clean.1.trans_eq resLen
  obtain ⟨e, doubled, twiceExp⟩ := exponent p.base
  unfold Read at vRun tRun bigRun smallRun
  unfold each at start
  unfold countWord at mulL
  simp only [Plan.calculate, Std.lift, Std.bind_ok, mul, inc, times, create, alloc.vec.Vec.deref_mut,
    first, Std.uncurry_apply_pair, firstRow, firstSq, firstSum, firstSqs, start, loopRun,
    Slot.words, vRun, mulL, tRun, mulR, bigRun, smallRun, sub, trunc]
  by_cases zero : used = 0#usize
  · have z : total = 0 := clean.2.2.1.mp (by rw [zero]; rfl)
    rw [ite_eq_left zero]
    refine ⟨_, rfl, resultEq, ?_, finalLen.trans_le room⟩
    change (0#i128).val = outputExp total p.base
    rw [outputExp, ite_eq_left z]
    rfl
  · have nz : total ≠ 0 := fun eq => zero ((UScalar.eq_equiv ..).mpr (clean.2.2.1.mpr eq))
    rw [ite_eq_right zero, doubled, Std.bind_ok]
    refine ⟨_, rfl, resultEq, ?_, finalLen.trans_le room⟩
    change e.val = outputExp total p.base
    rw [outputExp, ite_eq_right nz, twiceExp]

end Feelite.VarianceCalculate
