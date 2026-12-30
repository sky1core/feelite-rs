import VarianceWords

namespace Feelite.VarianceFold

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (radix wordsValue)
open SignedSumAccumulatorSpec (Normal signed)
open SumDecimalAlignmentSpec (Clean Words)
open DivisionSpec (FixedExactDecimal)
open SampleVarianceMomentSpec (Row slot Profile nonzero aligned folded samples Bounds)
open VarianceWords
open feelite_decnum
open wide.mean.limb_workspace (SignedWords)
open RootCall.feelite_decnum.wide.mean.limb_workspace
open RootCall.eval.builtin_aggregate.variance (Plan Slot)
open RootCall.eval.builtin_aggregate.variance.Basis (sample_shift)

abbrev Triple := Words × Words × Words
abbrev Restore := Words → Words → Words → Triple
abbrev Iter := core.slice.iter.Iter FixedExactDecimal

def Restored (w : ℕ) (t : Triple) : Prop :=
  t.1.val.length = slot w ∧ t.2.1.val.length = slot w ∧ t.2.2.val.length = slot w

def Preserves (w : ℕ) (back : Restore) : Prop :=
  ∀ a b c, Restored w (a, b, c) → Restored w (back a b c)

structure Holds (w : ℕ) (st : ℤ × ℤ) (row square sum : Words) (i : Usize)
    (squares : Words) (j : Usize) : Prop where
  rowLen : row.val.length = slot w
  squareLen : square.val.length = slot w
  sumLen : sum.val.length = slot w
  squaresLen : squares.val.length = slot w
  sumValue : Clean sum.val i.val st.1.natAbs
  squaresValue : Clean squares.val j.val st.2.natAbs

private theorem shift {x : FixedExactDecimal} {b : I64} {w : ℕ} (p : Row b x w) :
    ∃ d : U64, sample_shift b x.exponent = .ok d ∧ d.val = SampleVarianceMomentSpec.shift b x := by
  obtain ⟨g, d, run, _, eq, same⟩ := p.gap
  have h := IScalar.hcast_inBounds_spec .U64 g (by
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq, eq]
    have top := U64.lt_succ_max d
    omega)
  have val : ((IScalar.hcast .U64 g).val : ℤ) = g.val := by
    simpa only [Std.lift, WP.spec_ok] using h
  exact ⟨_, by rw [sample_shift, run, Std.bind_ok], by omega⟩

private theorem ord (a : SampleRatioLeaves.Arithmetic) : SignedSumAccumulatorSpec.Comparison := by
  refine ⟨?_, a.orderingEq⟩
  intro x y hx hy len
  rw [SignedSumAccumulator.lexical _ _ len]
  exact a.iterCmp x y hx hy len

private theorem adjust (x : FixedExactDecimal) (s : Words) (used : Usize)
    (h : (if x.negative then -(wordsValue s.val : ℤ) else wordsValue s.val : ℤ) = aligned b x)
    (zero : used.val = 0 ↔ (aligned b x).natAbs = 0) :
    signed s.val (if used != 0#usize then x.negative else false) = aligned b x := by
  by_cases e : used = 0#usize
  · have z : aligned b x = 0 := Int.natAbs_eq_zero.mp (zero.mp (by rw [e]; rfl))
    cases hn : x.negative <;> simp [hn, e, z, signed] at h ⊢ <;> omega
  · rw [ite_eq_left (bne_iff_ne.mpr e)]
    exact h

private theorem bounded {b : I64} {w : ℕ} {xs done todo : List FixedExactDecimal}
    (len : xs.length ≤ 2 ^ 20) (p : Profile xs b w) (eq : nonzero xs = done ++ todo) :
    Bounds xs.length w (folded (done.map (aligned b))) := by
  apply SampleVarianceMoment.bounds
  · have le : (nonzero xs).length ≤ xs.length := List.length_filter_le _ _
    rw [eq, List.length_append] at le
    rw [List.length_map]
    omega
  · exact len.trans_lt (by decide)
  · intro y hy
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, row, small⟩ := p.1 x (by rw [eq]; exact List.mem_append_left _ mem)
    exact row.bound.trans_le (Nat.pow_le_pow_right (by decide) small)

private theorem step (a : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (it next : Iter) (back : Restore)
    {b : I64} {k n w : ℕ} {st : ℤ × ℤ} {x : FixedExactDecimal}
    (item : core.slice.iter.IteratorSliceIter.next it = .ok (some x, next))
    (p : Row b x k) (le : k ≤ w) (bounded : Bounds n w st)
    (row square spare sum : Words) (i : Usize) (squares : Words) (j : Usize) (neg : Bool)
    (h : Holds w st row square sum i squares j) (room : spare.val.length = slot w)
    (value : signed (sum.val.take i.val) neg = st.1) :
    ∃ r s t u v z sign, Plan.calculate_loop.body b it back row square spare sum i squares j neg =
      .ok (.cont (next, fun a b c => back b c a, r, s, squares, t, u, v, z, sign)) ∧
      Holds w (st.1 + aligned b x, st.2 + aligned b x ^ 2) r s t u v z ∧
      signed (t.val.take u.val) sign = st.1 + aligned b x := by
  obtain ⟨d, hd, shiftEq⟩ := shift p
  obtain ⟨u, r, scaleRun, rlen, clean, actual⟩ := p.run d row shiftEq (by
    rw [h.rowLen, shiftEq]
    exact p.room.trans (by unfold slot; omega))
  have used := size clean p.bound
  obtain ⟨m, mRun, mval⟩ := readPrefix r u clean.1
  have mlen : m.val.length = u.val := mval ▸ List.length_take_of_le clean.1
  have mclean : Normal m.val := mval ▸ clean.2.2.2
  have mvalue : wordsValue m.val = (aligned b x).natAbs := by rw [mval, clean.2.1]
  have hsign : signed m.val (if u != 0#usize then x.negative else false) = aligned b x :=
    adjust x m u (by rw [mval]; exact actual) clean.2.2.1
  obtain ⟨u2, s, sqRun, slen, sqClean⟩ := multiply a mac m m square (by
    rw [h.squareLen]; unfold slot; omega)
  rw [mvalue, ← pow_two] at sqClean
  have productBound : (aligned b x).natAbs ^ 2 < radix ^ (2 * w) := by
    rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_lt_pow_left (p.bound.trans_le (Nat.pow_le_pow_right (by decide) le)) (by decide)
  have squareUsed := size sqClean productBound
  obtain ⟨q, qRun, qval⟩ := readPrefix sum i h.sumValue.1
  have qlen : q.val.length = i.val := qval ▸ List.length_take_of_le h.sumValue.1
  have qclean : Normal q.val := qval ▸ h.sumValue.2.2.2
  have sumUsed := size h.sumValue bounded.sum
  obtain ⟨u', sign, t, addRun, tlen, tclean, tval⟩ :=
    VarianceWords.add combine (ord a) ⟨q, neg⟩
      ⟨m, if u != 0#usize then x.negative else false⟩ spare qclean mclean
      (by change q.val.length < _; unfold slot at room; omega)
      (by change m.val.length < _; unfold slot at room; omega)
  dsimp only at tval tclean
  rw [hsign, qval, value] at tval tclean
  obtain ⟨sq, sqOld, sqVal⟩ := readPrefix squares j h.squaresValue.1
  obtain ⟨addend, sqNew, addendVal⟩ := readPrefix s u2 sqClean.1
  have sqLen : sq.val.length = j.val := sqVal ▸ List.length_take_of_le h.squaresValue.1
  have addendLen : addend.val.length = u2.val := addendVal ▸ List.length_take_of_le sqClean.1
  have prevUsed := size h.squaresValue bounded.sumSquares.2
  obtain ⟨z, v, accRun, vlen, vclean⟩ := add_magnitude combine sq addend sum
    (by rw [h.sumLen]; unfold slot; omega) (by rw [h.sumLen]; unfold slot; omega)
  rw [sqVal, h.squaresValue.2.1, addendVal, sqClean.2.1] at vclean
  have squaresEq : (st.2 + aligned b x ^ 2).natAbs =
      st.2.natAbs + (aligned b x).natAbs ^ 2 := by
    have pos := bounded.sumSquares.1
    have nonneg : 0 ≤ aligned b x ^ 2 := sq_nonneg _
    rw [← Int.natAbs_pow]
    omega
  have choose : (if u != 0#usize then ok x.negative else ok false) =
      ok (if u != 0#usize then x.negative else false) := by split <;> rfl
  refine ⟨r, s, t, u', v, z, sign, ?_, ?_, tval⟩
  · simp only [Plan.calculate_loop.body, item, Std.bind_ok, Std.uncurry_apply_pair, hd,
      Std.lift, scaleRun, mRun, choose, sqRun, Slot.words, qRun, addRun, sqOld, sqNew, accRun]
  · exact ⟨rlen.trans h.rowLen, slen.trans h.squareLen, tlen.trans room, vlen.trans h.sumLen,
      tclean, by dsimp only; rw [squaresEq]; exact vclean⟩

private theorem run (a : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (combine : Combine combine_ordered) {xs : List FixedExactDecimal} {w : ℕ} {b : I64}
    (len : xs.length ≤ 2 ^ 20) (p : Profile xs b w)
    (todo prior : List FixedExactDecimal) (eq : nonzero xs = prior ++ todo)
    (it : Iter) (rest : it.slice.val.drop it.i = todo) (back : Restore) (pres : Preserves w back)
    (row square spare sum : Words) (i : Usize) (squares : Words) (j : Usize) (neg : Bool)
    (h : Holds w (folded (prior.map (aligned b))) row square sum i squares j)
    (room : spare.val.length = slot w)
    (value : signed (sum.val.take i.val) neg = (folded (prior.map (aligned b))).1) :
    ∃ r s t u v z tail,
      Plan.calculate_loop it back b row square spare sum i squares j neg =
        .ok (r, s, t, u, v, z, tail) ∧
      Holds w (folded (samples xs b)) r s t u v z ∧ Restored w tail := by
  induction todo generalizing prior it back row square spare sum i squares j neg with
  | nil =>
    have ended := List.drop_eq_nil_iff.mp rest
    have item : core.slice.iter.IteratorSliceIter.next it = .ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_right (by simpa only [Slice.len_val] using Nat.not_lt.mpr ended)]
    refine ⟨row, square, sum, i, squares, j, back spare sum squares, ?_, ?_,
      pres spare sum squares ⟨room, h.sumLen, h.squaresLen⟩⟩
    · rw [Plan.calculate_loop, loop.eq_1]
      simp only [Plan.calculate_loop.body, item, Std.bind_ok, Std.uncurry_apply_pair]
    · simpa only [samples, eq, List.append_nil] using h
  | cons x todo ih =>
    have inBounds : it.i < it.slice.val.length := by
      by_contra! h
      rw [List.drop_eq_nil_iff.mpr h] at rest
      contradiction
    rw [List.drop_eq_getElem_cons inBounds, List.cons.injEq] at rest
    let next : Iter := {it with i := it.i + 1}
    have item : core.slice.iter.IteratorSliceIter.next it = .ok (some x, next) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (by simpa only [Slice.len_val] using inBounds)]
      rw [← rest.1]
      rfl
    obtain ⟨k, rowProof, small⟩ := p.1 x (by rw [eq]; simp)
    obtain ⟨r, s, t, u, v, z, sign, call, holds, actual⟩ :=
      step a mac combine it next back item rowProof small (bounded len p eq)
        row square spare sum i squares j neg h room value
    have nextEq : nonzero xs = (prior ++ [x]) ++ todo := by
      rw [eq, List.append_assoc, List.singleton_append]
    have rotate : Preserves w (fun a b c => back b c a) := by
      intro x y z lengths
      exact pres y z x ⟨lengths.2.1, lengths.2.2, lengths.1⟩
    have state : folded ((prior ++ [x]).map (aligned b)) =
        ((folded (prior.map (aligned b))).1 + aligned b x,
         (folded (prior.map (aligned b))).2 + aligned b x ^ 2) := by
      simp only [folded, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have nextRun := ih (prior ++ [x]) nextEq next rest.2 _ rotate r s squares t u v z sign
      (by rw [state]; exact holds) h.squaresLen (by rw [state]; exact actual)
    rw [Plan.calculate_loop, loop.eq_1]
    simp only [call, Std.bind_ok]
    exact nextRun

theorem calculate (a : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (combine : Combine combine_ordered) {xs : List FixedExactDecimal} {w : ℕ} {b : I64}
    (len : xs.length ≤ 2 ^ 20) (p : Profile xs b w)
    (it : Iter) (rest : it.slice.val.drop it.i = nonzero xs)
    (back : Restore) (pres : Preserves w back)
    (row square spare sum squares : Words)
    (rlen : row.val.length = slot w) (slen : square.val.length = slot w)
    (altLen : spare.val.length = slot w) (ulen : sum.val.length = slot w)
    (vlen : squares.val.length = slot w) :
    ∃ r s t u v z tail,
      Plan.calculate_loop it back b row square spare sum 0#usize squares 0#usize false =
        .ok (r, s, t, u, v, z, tail) ∧
      Holds w (folded (samples xs b)) r s t u v z ∧ Restored w tail :=
  run a mac combine len p (nonzero xs) [] rfl it rest back pres
    row square spare sum 0#usize squares 0#usize false
    ⟨rlen, slen, ulen, vlen, clean_empty _, clean_empty _⟩ altLen (by
      change signed (sum.val.take 0) false = 0
      simp [signed, DivisionProof.words_nil])

end Feelite.VarianceFold
